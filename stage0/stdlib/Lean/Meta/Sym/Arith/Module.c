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
lean_object* l_Lean_Meta_Sym_Simp_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_RArray_toExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Sym_Arith_getArithState___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_getDecLevel_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_canon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Int_mkType;
extern lean_object* l_Lean_Nat_mkType;
extern lean_object* l_Lean_Meta_Sym_Arith_arithExt;
lean_object* l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
lean_object* l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed(lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_mkCongrArg___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_mkCongr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "failed to find instance"};
static const lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classifyModule_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn(lean_object* v_e_1_, lean_object* v_a_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_){
_start:
{
lean_object* v___x_9_; 
v___x_9_ = l_Lean_Meta_Sym_canon(v_e_1_, v_a_2_, v_a_3_, v_a_4_, v_a_5_, v_a_6_, v_a_7_);
if (lean_ptr_tag(v___x_9_) == 0)
{
lean_object* v_a_10_; lean_object* v___x_11_; 
v_a_10_ = lean_ctor_get(v___x_9_, 0);
lean_inc(v_a_10_);
lean_dec_ref_known(v___x_9_, 1);
v___x_11_ = l_Lean_Meta_Sym_shareCommon(v_a_10_, v_a_2_, v_a_3_, v_a_4_, v_a_5_, v_a_6_, v_a_7_);
return v___x_11_;
}
else
{
return v___x_9_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed(lean_object* v_e_12_, lean_object* v_a_13_, lean_object* v_a_14_, lean_object* v_a_15_, lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn(v_e_12_, v_a_13_, v_a_14_, v_a_15_, v_a_16_, v_a_17_, v_a_18_);
lean_dec(v_a_18_);
lean_dec_ref(v_a_17_);
lean_dec(v_a_16_);
lean_dec_ref(v_a_15_);
lean_dec(v_a_14_);
lean_dec_ref(v_a_13_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___lam__0(lean_object* v_e_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_){
_start:
{
lean_object* v___x_29_; 
v___x_29_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_e_21_, v___y_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___lam__0___boxed(lean_object* v_e_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_){
_start:
{
lean_object* v_res_38_; 
v_res_38_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___lam__0(v_e_30_, v___y_31_, v___y_32_, v___y_33_, v___y_34_, v___y_35_, v___y_36_);
lean_dec(v___y_36_);
lean_dec_ref(v___y_35_);
lean_dec(v___y_34_);
lean_dec_ref(v___y_33_);
lean_dec(v___y_32_);
lean_dec_ref(v___y_31_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___lam__0(lean_object* v_a_45_, lean_object* v___x_46_, lean_object* v_s_47_){
_start:
{
lean_object* v_exp_48_; lean_object* v_rings_49_; lean_object* v_semirings_50_; lean_object* v_ncRings_51_; lean_object* v_ncSemirings_52_; lean_object* v_typeClassify_53_; lean_object* v_orders_54_; lean_object* v_typeOrderClassify_55_; lean_object* v_modules_56_; lean_object* v_typeModuleClassify_57_; lean_object* v___x_59_; uint8_t v_isShared_60_; uint8_t v_isSharedCheck_84_; 
v_exp_48_ = lean_ctor_get(v_s_47_, 0);
v_rings_49_ = lean_ctor_get(v_s_47_, 1);
v_semirings_50_ = lean_ctor_get(v_s_47_, 2);
v_ncRings_51_ = lean_ctor_get(v_s_47_, 3);
v_ncSemirings_52_ = lean_ctor_get(v_s_47_, 4);
v_typeClassify_53_ = lean_ctor_get(v_s_47_, 5);
v_orders_54_ = lean_ctor_get(v_s_47_, 6);
v_typeOrderClassify_55_ = lean_ctor_get(v_s_47_, 7);
v_modules_56_ = lean_ctor_get(v_s_47_, 8);
v_typeModuleClassify_57_ = lean_ctor_get(v_s_47_, 9);
v_isSharedCheck_84_ = !lean_is_exclusive(v_s_47_);
if (v_isSharedCheck_84_ == 0)
{
v___x_59_ = v_s_47_;
v_isShared_60_ = v_isSharedCheck_84_;
goto v_resetjp_58_;
}
else
{
lean_inc(v_typeModuleClassify_57_);
lean_inc(v_modules_56_);
lean_inc(v_typeOrderClassify_55_);
lean_inc(v_orders_54_);
lean_inc(v_typeClassify_53_);
lean_inc(v_ncSemirings_52_);
lean_inc(v_ncRings_51_);
lean_inc(v_semirings_50_);
lean_inc(v_rings_49_);
lean_inc(v_exp_48_);
lean_dec(v_s_47_);
v___x_59_ = lean_box(0);
v_isShared_60_ = v_isSharedCheck_84_;
goto v_resetjp_58_;
}
v_resetjp_58_:
{
lean_object* v_type_61_; lean_object* v_u_62_; uint8_t v_integers_63_; lean_object* v_inst_64_; lean_object* v_addFn_65_; lean_object* v_natSMulFn_66_; lean_object* v_zeroNum_67_; lean_object* v_zeroFn_68_; lean_object* v_subFn_x3f_69_; lean_object* v_negFn_x3f_70_; lean_object* v_intSMulFn_x3f_71_; lean_object* v___x_73_; uint8_t v_isShared_74_; uint8_t v_isSharedCheck_82_; 
v_type_61_ = lean_ctor_get(v_a_45_, 1);
v_u_62_ = lean_ctor_get(v_a_45_, 2);
v_integers_63_ = lean_ctor_get_uint8(v_a_45_, sizeof(void*)*11);
v_inst_64_ = lean_ctor_get(v_a_45_, 3);
v_addFn_65_ = lean_ctor_get(v_a_45_, 4);
v_natSMulFn_66_ = lean_ctor_get(v_a_45_, 5);
v_zeroNum_67_ = lean_ctor_get(v_a_45_, 6);
v_zeroFn_68_ = lean_ctor_get(v_a_45_, 7);
v_subFn_x3f_69_ = lean_ctor_get(v_a_45_, 8);
v_negFn_x3f_70_ = lean_ctor_get(v_a_45_, 9);
v_intSMulFn_x3f_71_ = lean_ctor_get(v_a_45_, 10);
v_isSharedCheck_82_ = !lean_is_exclusive(v_a_45_);
if (v_isSharedCheck_82_ == 0)
{
lean_object* v_unused_83_; 
v_unused_83_ = lean_ctor_get(v_a_45_, 0);
lean_dec(v_unused_83_);
v___x_73_ = v_a_45_;
v_isShared_74_ = v_isSharedCheck_82_;
goto v_resetjp_72_;
}
else
{
lean_inc(v_intSMulFn_x3f_71_);
lean_inc(v_negFn_x3f_70_);
lean_inc(v_subFn_x3f_69_);
lean_inc(v_zeroFn_68_);
lean_inc(v_zeroNum_67_);
lean_inc(v_natSMulFn_66_);
lean_inc(v_addFn_65_);
lean_inc(v_inst_64_);
lean_inc(v_u_62_);
lean_inc(v_type_61_);
lean_dec(v_a_45_);
v___x_73_ = lean_box(0);
v_isShared_74_ = v_isSharedCheck_82_;
goto v_resetjp_72_;
}
v_resetjp_72_:
{
lean_object* v___x_76_; 
if (v_isShared_74_ == 0)
{
lean_ctor_set(v___x_73_, 0, v___x_46_);
v___x_76_ = v___x_73_;
goto v_reusejp_75_;
}
else
{
lean_object* v_reuseFailAlloc_81_; 
v_reuseFailAlloc_81_ = lean_alloc_ctor(0, 11, 1);
lean_ctor_set(v_reuseFailAlloc_81_, 0, v___x_46_);
lean_ctor_set(v_reuseFailAlloc_81_, 1, v_type_61_);
lean_ctor_set(v_reuseFailAlloc_81_, 2, v_u_62_);
lean_ctor_set(v_reuseFailAlloc_81_, 3, v_inst_64_);
lean_ctor_set(v_reuseFailAlloc_81_, 4, v_addFn_65_);
lean_ctor_set(v_reuseFailAlloc_81_, 5, v_natSMulFn_66_);
lean_ctor_set(v_reuseFailAlloc_81_, 6, v_zeroNum_67_);
lean_ctor_set(v_reuseFailAlloc_81_, 7, v_zeroFn_68_);
lean_ctor_set(v_reuseFailAlloc_81_, 8, v_subFn_x3f_69_);
lean_ctor_set(v_reuseFailAlloc_81_, 9, v_negFn_x3f_70_);
lean_ctor_set(v_reuseFailAlloc_81_, 10, v_intSMulFn_x3f_71_);
lean_ctor_set_uint8(v_reuseFailAlloc_81_, sizeof(void*)*11, v_integers_63_);
v___x_76_ = v_reuseFailAlloc_81_;
goto v_reusejp_75_;
}
v_reusejp_75_:
{
lean_object* v___x_77_; lean_object* v___x_79_; 
v___x_77_ = lean_array_push(v_modules_56_, v___x_76_);
if (v_isShared_60_ == 0)
{
lean_ctor_set(v___x_59_, 8, v___x_77_);
v___x_79_ = v___x_59_;
goto v_reusejp_78_;
}
else
{
lean_object* v_reuseFailAlloc_80_; 
v_reuseFailAlloc_80_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_80_, 0, v_exp_48_);
lean_ctor_set(v_reuseFailAlloc_80_, 1, v_rings_49_);
lean_ctor_set(v_reuseFailAlloc_80_, 2, v_semirings_50_);
lean_ctor_set(v_reuseFailAlloc_80_, 3, v_ncRings_51_);
lean_ctor_set(v_reuseFailAlloc_80_, 4, v_ncSemirings_52_);
lean_ctor_set(v_reuseFailAlloc_80_, 5, v_typeClassify_53_);
lean_ctor_set(v_reuseFailAlloc_80_, 6, v_orders_54_);
lean_ctor_set(v_reuseFailAlloc_80_, 7, v_typeOrderClassify_55_);
lean_ctor_set(v_reuseFailAlloc_80_, 8, v___x_77_);
lean_ctor_set(v_reuseFailAlloc_80_, 9, v_typeModuleClassify_57_);
v___x_79_ = v_reuseFailAlloc_80_;
goto v_reusejp_78_;
}
v_reusejp_78_:
{
return v___x_79_;
}
}
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2(void){
_start:
{
lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_88_ = lean_unsigned_to_nat(0u);
v___x_89_ = l_Lean_Level_ofNat(v___x_88_);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1(lean_object* v_u_97_, lean_object* v_type_98_, lean_object* v_scalar_99_, lean_object* v_expectedSMulInst_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_){
_start:
{
lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v_inst_x27_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v_inst_119_; lean_object* v___y_120_; lean_object* v___y_121_; lean_object* v___y_122_; lean_object* v___y_123_; lean_object* v___y_124_; lean_object* v___y_125_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; 
v___x_108_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__1));
v___x_109_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2);
v___x_110_ = lean_box(0);
lean_inc(v_u_97_);
v___x_111_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_111_, 0, v_u_97_);
lean_ctor_set(v___x_111_, 1, v___x_110_);
lean_inc_ref(v___x_111_);
v___x_112_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_112_, 0, v___x_109_);
lean_ctor_set(v___x_112_, 1, v___x_111_);
v___x_113_ = l_Lean_mkConst(v___x_108_, v___x_112_);
lean_inc_ref_n(v_type_98_, 3);
lean_inc_ref_n(v_scalar_99_, 2);
v_inst_x27_114_ = l_Lean_mkApp3(v___x_113_, v_scalar_99_, v_type_98_, v_expectedSMulInst_100_);
v___x_115_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__4));
v___x_116_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_116_, 0, v_u_97_);
lean_ctor_set(v___x_116_, 1, v___x_111_);
v___x_117_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_117_, 0, v___x_109_);
lean_ctor_set(v___x_117_, 1, v___x_116_);
lean_inc_ref(v___x_117_);
v___x_130_ = l_Lean_mkConst(v___x_115_, v___x_117_);
v___x_131_ = l_Lean_mkApp3(v___x_130_, v_scalar_99_, v_type_98_, v_type_98_);
v___x_132_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_131_, v___y_102_, v___y_103_, v___y_104_, v___y_105_, v___y_106_);
if (lean_ptr_tag(v___x_132_) == 0)
{
lean_object* v_a_133_; 
v_a_133_ = lean_ctor_get(v___x_132_, 0);
lean_inc(v_a_133_);
lean_dec_ref_known(v___x_132_, 1);
if (!lean_is_scalar(v_a_133_))
{
lean_object* v_val_134_; lean_object* v___x_135_; lean_object* v___x_136_; 
v_val_134_ = lean_ctor_get(v_a_133_, 0);
lean_inc_n(v_val_134_, 2);
lean_dec_ref_known(v_a_133_, 1);
v___x_135_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6));
v___x_136_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_135_, v_val_134_, v_inst_x27_114_, v___y_103_, v___y_104_, v___y_105_, v___y_106_);
if (lean_ptr_tag(v___x_136_) == 0)
{
lean_dec_ref_known(v___x_136_, 1);
v_inst_119_ = v_val_134_;
v___y_120_ = v___y_101_;
v___y_121_ = v___y_102_;
v___y_122_ = v___y_103_;
v___y_123_ = v___y_104_;
v___y_124_ = v___y_105_;
v___y_125_ = v___y_106_;
goto v___jp_118_;
}
else
{
lean_object* v_a_137_; lean_object* v___x_139_; uint8_t v_isShared_140_; uint8_t v_isSharedCheck_144_; 
lean_dec(v_val_134_);
lean_dec_ref_known(v___x_117_, 2);
lean_dec_ref(v_scalar_99_);
lean_dec_ref(v_type_98_);
v_a_137_ = lean_ctor_get(v___x_136_, 0);
v_isSharedCheck_144_ = !lean_is_exclusive(v___x_136_);
if (v_isSharedCheck_144_ == 0)
{
v___x_139_ = v___x_136_;
v_isShared_140_ = v_isSharedCheck_144_;
goto v_resetjp_138_;
}
else
{
lean_inc(v_a_137_);
lean_dec(v___x_136_);
v___x_139_ = lean_box(0);
v_isShared_140_ = v_isSharedCheck_144_;
goto v_resetjp_138_;
}
v_resetjp_138_:
{
lean_object* v___x_142_; 
if (v_isShared_140_ == 0)
{
v___x_142_ = v___x_139_;
goto v_reusejp_141_;
}
else
{
lean_object* v_reuseFailAlloc_143_; 
v_reuseFailAlloc_143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_143_, 0, v_a_137_);
v___x_142_ = v_reuseFailAlloc_143_;
goto v_reusejp_141_;
}
v_reusejp_141_:
{
return v___x_142_;
}
}
}
}
else
{
v_inst_119_ = v_inst_x27_114_;
v___y_120_ = v___y_101_;
v___y_121_ = v___y_102_;
v___y_122_ = v___y_103_;
v___y_123_ = v___y_104_;
v___y_124_ = v___y_105_;
v___y_125_ = v___y_106_;
goto v___jp_118_;
}
}
else
{
lean_object* v_a_145_; lean_object* v___x_147_; uint8_t v_isShared_148_; uint8_t v_isSharedCheck_152_; 
lean_dec_ref_known(v___x_117_, 2);
lean_dec_ref(v_inst_x27_114_);
lean_dec_ref(v_scalar_99_);
lean_dec_ref(v_type_98_);
v_a_145_ = lean_ctor_get(v___x_132_, 0);
v_isSharedCheck_152_ = !lean_is_exclusive(v___x_132_);
if (v_isSharedCheck_152_ == 0)
{
v___x_147_ = v___x_132_;
v_isShared_148_ = v_isSharedCheck_152_;
goto v_resetjp_146_;
}
else
{
lean_inc(v_a_145_);
lean_dec(v___x_132_);
v___x_147_ = lean_box(0);
v_isShared_148_ = v_isSharedCheck_152_;
goto v_resetjp_146_;
}
v_resetjp_146_:
{
lean_object* v___x_150_; 
if (v_isShared_148_ == 0)
{
v___x_150_ = v___x_147_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v_a_145_);
v___x_150_ = v_reuseFailAlloc_151_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
return v___x_150_;
}
}
}
v___jp_118_:
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_126_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6));
v___x_127_ = l_Lean_mkConst(v___x_126_, v___x_117_);
lean_inc_ref(v_type_98_);
v___x_128_ = l_Lean_mkApp4(v___x_127_, v_scalar_99_, v_type_98_, v_type_98_, v_inst_119_);
v___x_129_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn(v___x_128_, v___y_120_, v___y_121_, v___y_122_, v___y_123_, v___y_124_, v___y_125_);
return v___x_129_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___boxed(lean_object* v_u_153_, lean_object* v_type_154_, lean_object* v_scalar_155_, lean_object* v_expectedSMulInst_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_){
_start:
{
lean_object* v_res_164_; 
v_res_164_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1(v_u_153_, v_type_154_, v_scalar_155_, v_expectedSMulInst_156_, v___y_157_, v___y_158_, v___y_159_, v___y_160_, v___y_161_, v___y_162_);
lean_dec(v___y_162_);
lean_dec_ref(v___y_161_);
lean_dec(v___y_160_);
lean_dec_ref(v___y_159_);
lean_dec(v___y_158_);
lean_dec_ref(v___y_157_);
return v_res_164_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object* v_msgData_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_){
_start:
{
lean_object* v___x_171_; lean_object* v_env_172_; uint8_t v___x_173_; lean_object* v_env_174_; lean_object* v___x_175_; lean_object* v_toCold_176_; lean_object* v_mctx_177_; lean_object* v_lctx_178_; lean_object* v_options_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; 
v___x_171_ = lean_st_ref_get(v___y_169_);
v_env_172_ = lean_ctor_get(v___x_171_, 0);
lean_inc_ref(v_env_172_);
lean_dec(v___x_171_);
v___x_173_ = 0;
v_env_174_ = l_Lean_Environment_setRecordingDeps(v_env_172_, v___x_173_);
v___x_175_ = lean_st_ref_get(v___y_167_);
v_toCold_176_ = lean_ctor_get(v___y_168_, 0);
v_mctx_177_ = lean_ctor_get(v___x_175_, 0);
lean_inc_ref(v_mctx_177_);
lean_dec(v___x_175_);
v_lctx_178_ = lean_ctor_get(v___y_166_, 2);
v_options_179_ = lean_ctor_get(v_toCold_176_, 2);
lean_inc_ref(v_options_179_);
lean_inc_ref(v_lctx_178_);
v___x_180_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_180_, 0, v_env_174_);
lean_ctor_set(v___x_180_, 1, v_mctx_177_);
lean_ctor_set(v___x_180_, 2, v_lctx_178_);
lean_ctor_set(v___x_180_, 3, v_options_179_);
v___x_181_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_181_, 0, v___x_180_);
lean_ctor_set(v___x_181_, 1, v_msgData_165_);
v___x_182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_182_, 0, v___x_181_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object* v_msgData_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_){
_start:
{
lean_object* v_res_189_; 
v_res_189_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3_spec__5(v_msgData_183_, v___y_184_, v___y_185_, v___y_186_, v___y_187_);
lean_dec(v___y_187_);
lean_dec_ref(v___y_186_);
lean_dec(v___y_185_);
lean_dec_ref(v___y_184_);
return v_res_189_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_msg_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_){
_start:
{
lean_object* v_ref_196_; lean_object* v___x_197_; lean_object* v_a_198_; lean_object* v___x_200_; uint8_t v_isShared_201_; uint8_t v_isSharedCheck_206_; 
v_ref_196_ = lean_ctor_get(v___y_193_, 2);
v___x_197_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3_spec__5(v_msg_190_, v___y_191_, v___y_192_, v___y_193_, v___y_194_);
v_a_198_ = lean_ctor_get(v___x_197_, 0);
v_isSharedCheck_206_ = !lean_is_exclusive(v___x_197_);
if (v_isSharedCheck_206_ == 0)
{
v___x_200_ = v___x_197_;
v_isShared_201_ = v_isSharedCheck_206_;
goto v_resetjp_199_;
}
else
{
lean_inc(v_a_198_);
lean_dec(v___x_197_);
v___x_200_ = lean_box(0);
v_isShared_201_ = v_isSharedCheck_206_;
goto v_resetjp_199_;
}
v_resetjp_199_:
{
lean_object* v___x_202_; lean_object* v___x_204_; 
lean_inc(v_ref_196_);
v___x_202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_202_, 0, v_ref_196_);
lean_ctor_set(v___x_202_, 1, v_a_198_);
if (v_isShared_201_ == 0)
{
lean_ctor_set_tag(v___x_200_, 1);
lean_ctor_set(v___x_200_, 0, v___x_202_);
v___x_204_ = v___x_200_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v___x_202_);
v___x_204_ = v_reuseFailAlloc_205_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
return v___x_204_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_msg_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_){
_start:
{
lean_object* v_res_213_; 
v_res_213_ = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3___redArg(v_msg_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_);
lean_dec(v___y_211_);
lean_dec_ref(v___y_210_);
lean_dec(v___y_209_);
lean_dec_ref(v___y_208_);
return v_res_213_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__1(void){
_start:
{
lean_object* v___x_215_; lean_object* v___x_216_; 
v___x_215_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__0));
v___x_216_ = l_Lean_stringToMessageData(v___x_215_);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1(lean_object* v_type_217_, lean_object* v___y_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_){
_start:
{
lean_object* v___x_225_; 
lean_inc_ref(v_type_217_);
v___x_225_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_type_217_, v___y_219_, v___y_220_, v___y_221_, v___y_222_, v___y_223_);
if (lean_ptr_tag(v___x_225_) == 0)
{
lean_object* v_a_226_; lean_object* v___x_228_; uint8_t v_isShared_229_; uint8_t v_isSharedCheck_238_; 
v_a_226_ = lean_ctor_get(v___x_225_, 0);
v_isSharedCheck_238_ = !lean_is_exclusive(v___x_225_);
if (v_isSharedCheck_238_ == 0)
{
v___x_228_ = v___x_225_;
v_isShared_229_ = v_isSharedCheck_238_;
goto v_resetjp_227_;
}
else
{
lean_inc(v_a_226_);
lean_dec(v___x_225_);
v___x_228_ = lean_box(0);
v_isShared_229_ = v_isSharedCheck_238_;
goto v_resetjp_227_;
}
v_resetjp_227_:
{
if (lean_obj_tag(v_a_226_) == 1)
{
lean_object* v_val_230_; lean_object* v___x_232_; 
lean_dec_ref(v_type_217_);
v_val_230_ = lean_ctor_get(v_a_226_, 0);
lean_inc(v_val_230_);
lean_dec_ref_known(v_a_226_, 1);
if (v_isShared_229_ == 0)
{
lean_ctor_set(v___x_228_, 0, v_val_230_);
v___x_232_ = v___x_228_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v_val_230_);
v___x_232_ = v_reuseFailAlloc_233_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
return v___x_232_;
}
}
else
{
lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; 
lean_del_object(v___x_228_);
lean_dec(v_a_226_);
v___x_234_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__1, &l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__1);
v___x_235_ = l_Lean_indentExpr(v_type_217_);
v___x_236_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_236_, 0, v___x_234_);
lean_ctor_set(v___x_236_, 1, v___x_235_);
v___x_237_ = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3___redArg(v___x_236_, v___y_220_, v___y_221_, v___y_222_, v___y_223_);
return v___x_237_;
}
}
}
else
{
lean_object* v_a_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_246_; 
lean_dec_ref(v_type_217_);
v_a_239_ = lean_ctor_get(v___x_225_, 0);
v_isSharedCheck_246_ = !lean_is_exclusive(v___x_225_);
if (v_isSharedCheck_246_ == 0)
{
v___x_241_ = v___x_225_;
v_isShared_242_ = v_isSharedCheck_246_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_a_239_);
lean_dec(v___x_225_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_246_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v___x_244_; 
if (v_isShared_242_ == 0)
{
v___x_244_ = v___x_241_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v_a_239_);
v___x_244_ = v_reuseFailAlloc_245_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
return v___x_244_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_type_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_){
_start:
{
lean_object* v_res_255_; 
v_res_255_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1(v_type_247_, v___y_248_, v___y_249_, v___y_250_, v___y_251_, v___y_252_, v___y_253_);
lean_dec(v___y_253_);
lean_dec_ref(v___y_252_);
lean_dec(v___y_251_);
lean_dec_ref(v___y_250_);
lean_dec(v___y_249_);
lean_dec_ref(v___y_248_);
return v_res_255_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0(lean_object* v_type_256_, lean_object* v_u_257_, lean_object* v_instDeclName_258_, lean_object* v_declName_259_, lean_object* v_expectedInst_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_){
_start:
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; 
v___x_268_ = lean_box(0);
lean_inc_n(v_u_257_, 2);
v___x_269_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_269_, 0, v_u_257_);
lean_ctor_set(v___x_269_, 1, v___x_268_);
v___x_270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_270_, 0, v_u_257_);
lean_ctor_set(v___x_270_, 1, v___x_269_);
v___x_271_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_271_, 0, v_u_257_);
lean_ctor_set(v___x_271_, 1, v___x_270_);
lean_inc_ref(v___x_271_);
v___x_272_ = l_Lean_mkConst(v_instDeclName_258_, v___x_271_);
lean_inc_ref_n(v_type_256_, 3);
v___x_273_ = l_Lean_mkApp3(v___x_272_, v_type_256_, v_type_256_, v_type_256_);
v___x_274_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1(v___x_273_, v___y_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
if (lean_ptr_tag(v___x_274_) == 0)
{
lean_object* v_a_275_; lean_object* v___x_276_; 
v_a_275_ = lean_ctor_get(v___x_274_, 0);
lean_inc_n(v_a_275_, 2);
lean_dec_ref_known(v___x_274_, 1);
lean_inc(v_declName_259_);
v___x_276_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v_declName_259_, v_a_275_, v_expectedInst_260_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
if (lean_ptr_tag(v___x_276_) == 0)
{
lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; 
lean_dec_ref_known(v___x_276_, 1);
v___x_277_ = l_Lean_mkConst(v_declName_259_, v___x_271_);
lean_inc_ref_n(v_type_256_, 2);
v___x_278_ = l_Lean_mkApp4(v___x_277_, v_type_256_, v_type_256_, v_type_256_, v_a_275_);
v___x_279_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn(v___x_278_, v___y_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
return v___x_279_;
}
else
{
lean_object* v_a_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_287_; 
lean_dec(v_a_275_);
lean_dec_ref_known(v___x_271_, 2);
lean_dec(v_declName_259_);
lean_dec_ref(v_type_256_);
v_a_280_ = lean_ctor_get(v___x_276_, 0);
v_isSharedCheck_287_ = !lean_is_exclusive(v___x_276_);
if (v_isSharedCheck_287_ == 0)
{
v___x_282_ = v___x_276_;
v_isShared_283_ = v_isSharedCheck_287_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_a_280_);
lean_dec(v___x_276_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_287_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v___x_285_; 
if (v_isShared_283_ == 0)
{
v___x_285_ = v___x_282_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v_a_280_);
v___x_285_ = v_reuseFailAlloc_286_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
return v___x_285_;
}
}
}
}
else
{
lean_dec_ref_known(v___x_271_, 2);
lean_dec_ref(v_expectedInst_260_);
lean_dec(v_declName_259_);
lean_dec_ref(v_type_256_);
return v___x_274_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0___boxed(lean_object* v_type_288_, lean_object* v_u_289_, lean_object* v_instDeclName_290_, lean_object* v_declName_291_, lean_object* v_expectedInst_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_){
_start:
{
lean_object* v_res_300_; 
v_res_300_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0(v_type_288_, v_u_289_, v_instDeclName_290_, v_declName_291_, v_expectedInst_292_, v___y_293_, v___y_294_, v___y_295_, v___y_296_, v___y_297_, v___y_298_);
lean_dec(v___y_298_);
lean_dec_ref(v___y_297_);
lean_dec(v___y_296_);
lean_dec_ref(v___y_295_);
lean_dec(v___y_294_);
lean_dec_ref(v___y_293_);
return v_res_300_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__2(lean_object* v_type_301_, lean_object* v_u_302_, lean_object* v_instDeclName_303_, lean_object* v_declName_304_, lean_object* v_expectedInst_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_){
_start:
{
lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; 
v___x_313_ = lean_box(0);
v___x_314_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_314_, 0, v_u_302_);
lean_ctor_set(v___x_314_, 1, v___x_313_);
lean_inc_ref(v___x_314_);
v___x_315_ = l_Lean_mkConst(v_instDeclName_303_, v___x_314_);
lean_inc_ref(v_type_301_);
v___x_316_ = l_Lean_Expr_app___override(v___x_315_, v_type_301_);
v___x_317_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1(v___x_316_, v___y_306_, v___y_307_, v___y_308_, v___y_309_, v___y_310_, v___y_311_);
if (lean_ptr_tag(v___x_317_) == 0)
{
lean_object* v_a_318_; lean_object* v___x_319_; 
v_a_318_ = lean_ctor_get(v___x_317_, 0);
lean_inc_n(v_a_318_, 2);
lean_dec_ref_known(v___x_317_, 1);
lean_inc(v_declName_304_);
v___x_319_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v_declName_304_, v_a_318_, v_expectedInst_305_, v___y_308_, v___y_309_, v___y_310_, v___y_311_);
if (lean_ptr_tag(v___x_319_) == 0)
{
lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; 
lean_dec_ref_known(v___x_319_, 1);
v___x_320_ = l_Lean_mkConst(v_declName_304_, v___x_314_);
v___x_321_ = l_Lean_mkAppB(v___x_320_, v_type_301_, v_a_318_);
v___x_322_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn(v___x_321_, v___y_306_, v___y_307_, v___y_308_, v___y_309_, v___y_310_, v___y_311_);
return v___x_322_;
}
else
{
lean_object* v_a_323_; lean_object* v___x_325_; uint8_t v_isShared_326_; uint8_t v_isSharedCheck_330_; 
lean_dec(v_a_318_);
lean_dec_ref_known(v___x_314_, 2);
lean_dec(v_declName_304_);
lean_dec_ref(v_type_301_);
v_a_323_ = lean_ctor_get(v___x_319_, 0);
v_isSharedCheck_330_ = !lean_is_exclusive(v___x_319_);
if (v_isSharedCheck_330_ == 0)
{
v___x_325_ = v___x_319_;
v_isShared_326_ = v_isSharedCheck_330_;
goto v_resetjp_324_;
}
else
{
lean_inc(v_a_323_);
lean_dec(v___x_319_);
v___x_325_ = lean_box(0);
v_isShared_326_ = v_isSharedCheck_330_;
goto v_resetjp_324_;
}
v_resetjp_324_:
{
lean_object* v___x_328_; 
if (v_isShared_326_ == 0)
{
v___x_328_ = v___x_325_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_329_; 
v_reuseFailAlloc_329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_329_, 0, v_a_323_);
v___x_328_ = v_reuseFailAlloc_329_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
return v___x_328_;
}
}
}
}
else
{
lean_dec_ref_known(v___x_314_, 2);
lean_dec_ref(v_expectedInst_305_);
lean_dec(v_declName_304_);
lean_dec_ref(v_type_301_);
return v___x_317_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__2___boxed(lean_object* v_type_331_, lean_object* v_u_332_, lean_object* v_instDeclName_333_, lean_object* v_declName_334_, lean_object* v_expectedInst_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_){
_start:
{
lean_object* v_res_343_; 
v_res_343_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__2(v_type_331_, v_u_332_, v_instDeclName_333_, v_declName_334_, v_expectedInst_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_);
lean_dec(v___y_341_);
lean_dec_ref(v___y_340_);
lean_dec(v___y_339_);
lean_dec_ref(v___y_338_);
lean_dec(v___y_337_);
lean_dec_ref(v___y_336_);
return v_res_343_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__21(void){
_start:
{
lean_object* v___x_373_; lean_object* v___x_374_; 
v___x_373_ = lean_unsigned_to_nat(0u);
v___x_374_ = l_Lean_mkRawNatLit(v___x_373_);
return v___x_374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0(lean_object* v_type_428_, lean_object* v_u_429_, lean_object* v_inst_430_, uint8_t v_integers_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_){
_start:
{
lean_object* v___y_440_; lean_object* v___y_441_; lean_object* v___y_442_; lean_object* v___y_443_; lean_object* v___y_444_; lean_object* v___y_445_; lean_object* v___y_446_; lean_object* v___y_447_; lean_object* v___y_448_; lean_object* v_ofNatInst_449_; lean_object* v___y_450_; lean_object* v___y_451_; lean_object* v___y_452_; lean_object* v___y_453_; lean_object* v___y_454_; lean_object* v___y_455_; lean_object* v___y_547_; lean_object* v___y_548_; lean_object* v___y_549_; lean_object* v___y_550_; lean_object* v___y_551_; lean_object* v___y_552_; lean_object* v_zeroInst_553_; lean_object* v___y_554_; lean_object* v___y_555_; lean_object* v___y_556_; lean_object* v___y_557_; lean_object* v___y_558_; lean_object* v___y_559_; lean_object* v___y_606_; 
if (v_integers_431_ == 0)
{
lean_inc_ref(v_inst_430_);
v___y_606_ = v_inst_430_;
goto v___jp_605_;
}
else
{
lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_674_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__45));
v___x_675_ = lean_box(0);
lean_inc(v_u_429_);
v___x_676_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_676_, 0, v_u_429_);
lean_ctor_set(v___x_676_, 1, v___x_675_);
v___x_677_ = l_Lean_mkConst(v___x_674_, v___x_676_);
lean_inc_ref(v_inst_430_);
lean_inc_ref(v_type_428_);
v___x_678_ = l_Lean_mkAppB(v___x_677_, v_type_428_, v_inst_430_);
v___y_606_ = v___x_678_;
goto v___jp_605_;
}
v___jp_439_:
{
lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_456_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__0));
lean_inc_ref(v___y_443_);
v___x_457_ = l_Lean_Name_mkStr2(v___y_443_, v___x_456_);
lean_inc(v___y_442_);
v___x_458_ = l_Lean_mkConst(v___x_457_, v___y_442_);
lean_inc_ref(v_type_428_);
v___x_459_ = l_Lean_mkApp3(v___x_458_, v_type_428_, v___y_441_, v_ofNatInst_449_);
v___x_460_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn(v___x_459_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
if (lean_ptr_tag(v___x_460_) == 0)
{
lean_object* v_a_461_; lean_object* v___x_463_; uint8_t v_isShared_464_; uint8_t v_isSharedCheck_537_; 
v_a_461_ = lean_ctor_get(v___x_460_, 0);
v_isSharedCheck_537_ = !lean_is_exclusive(v___x_460_);
if (v_isSharedCheck_537_ == 0)
{
v___x_463_ = v___x_460_;
v_isShared_464_ = v_isSharedCheck_537_;
goto v_resetjp_462_;
}
else
{
lean_inc(v_a_461_);
lean_dec(v___x_460_);
v___x_463_ = lean_box(0);
v_isShared_464_ = v_isSharedCheck_537_;
goto v_resetjp_462_;
}
v_resetjp_462_:
{
lean_object* v___x_465_; lean_object* v_mod_466_; 
v___x_465_ = lean_box(0);
lean_inc_ref(v___y_445_);
lean_inc(v_a_461_);
lean_inc_ref(v___y_448_);
lean_inc_ref(v___y_446_);
lean_inc_ref(v_inst_430_);
lean_inc(v_u_429_);
lean_inc_ref(v_type_428_);
lean_inc(v___y_447_);
v_mod_466_ = lean_alloc_ctor(0, 11, 1);
lean_ctor_set(v_mod_466_, 0, v___y_447_);
lean_ctor_set(v_mod_466_, 1, v_type_428_);
lean_ctor_set(v_mod_466_, 2, v_u_429_);
lean_ctor_set(v_mod_466_, 3, v_inst_430_);
lean_ctor_set(v_mod_466_, 4, v___y_446_);
lean_ctor_set(v_mod_466_, 5, v___y_448_);
lean_ctor_set(v_mod_466_, 6, v_a_461_);
lean_ctor_set(v_mod_466_, 7, v___y_445_);
lean_ctor_set(v_mod_466_, 8, v___x_465_);
lean_ctor_set(v_mod_466_, 9, v___x_465_);
lean_ctor_set(v_mod_466_, 10, v___x_465_);
lean_ctor_set_uint8(v_mod_466_, sizeof(void*)*11, v_integers_431_);
if (v_integers_431_ == 0)
{
lean_object* v___x_468_; 
lean_dec(v_a_461_);
lean_dec_ref(v___y_448_);
lean_dec(v___y_447_);
lean_dec_ref(v___y_446_);
lean_dec_ref(v___y_445_);
lean_dec(v___y_442_);
lean_dec_ref(v_inst_430_);
lean_dec(v_u_429_);
lean_dec_ref(v_type_428_);
if (v_isShared_464_ == 0)
{
lean_ctor_set(v___x_463_, 0, v_mod_466_);
v___x_468_ = v___x_463_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_469_; 
v_reuseFailAlloc_469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_469_, 0, v_mod_466_);
v___x_468_ = v_reuseFailAlloc_469_;
goto v_reusejp_467_;
}
v_reusejp_467_:
{
return v___x_468_;
}
}
else
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v_group_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
lean_dec_ref_known(v_mod_466_, 11);
lean_del_object(v___x_463_);
v___x_470_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__1));
v___x_471_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__2));
lean_inc_ref_n(v___y_444_, 2);
lean_inc_ref_n(v___y_440_, 2);
v___x_472_ = l_Lean_Name_mkStr4(v___y_440_, v___y_444_, v___x_470_, v___x_471_);
lean_inc_n(v___y_442_, 3);
v___x_473_ = l_Lean_mkConst(v___x_472_, v___y_442_);
lean_inc_ref(v_inst_430_);
lean_inc_ref_n(v_type_428_, 4);
v_group_474_ = l_Lean_mkAppB(v___x_473_, v_type_428_, v_inst_430_);
v___x_475_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__4));
v___x_476_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6));
v___x_477_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__8));
v___x_478_ = l_Lean_mkConst(v___x_477_, v___y_442_);
v___x_479_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__9));
v___x_480_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__10));
v___x_481_ = l_Lean_Name_mkStr4(v___y_440_, v___y_444_, v___x_479_, v___x_480_);
v___x_482_ = l_Lean_mkConst(v___x_481_, v___y_442_);
lean_inc_ref(v_group_474_);
v___x_483_ = l_Lean_mkAppB(v___x_482_, v_type_428_, v_group_474_);
v___x_484_ = l_Lean_mkAppB(v___x_478_, v_type_428_, v___x_483_);
lean_inc(v_u_429_);
v___x_485_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0(v_type_428_, v_u_429_, v___x_475_, v___x_476_, v___x_484_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
if (lean_ptr_tag(v___x_485_) == 0)
{
lean_object* v_a_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; 
v_a_486_ = lean_ctor_get(v___x_485_, 0);
lean_inc(v_a_486_);
lean_dec_ref_known(v___x_485_, 1);
v___x_487_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__12));
v___x_488_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_489_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__15));
lean_inc_ref(v___y_444_);
lean_inc_ref(v___y_440_);
v___x_490_ = l_Lean_Name_mkStr4(v___y_440_, v___y_444_, v___x_479_, v___x_489_);
lean_inc(v___y_442_);
v___x_491_ = l_Lean_mkConst(v___x_490_, v___y_442_);
lean_inc_ref_n(v_type_428_, 2);
v___x_492_ = l_Lean_mkAppB(v___x_491_, v_type_428_, v_group_474_);
lean_inc(v_u_429_);
v___x_493_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__2(v_type_428_, v_u_429_, v___x_487_, v___x_488_, v___x_492_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
if (lean_ptr_tag(v___x_493_) == 0)
{
lean_object* v_a_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; 
v_a_494_ = lean_ctor_get(v___x_493_, 0);
lean_inc(v_a_494_);
lean_dec_ref_known(v___x_493_, 1);
v___x_495_ = l_Lean_Int_mkType;
v___x_496_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__16));
lean_inc_ref(v___y_444_);
lean_inc_ref(v___y_440_);
v___x_497_ = l_Lean_Name_mkStr4(v___y_440_, v___y_444_, v___x_470_, v___x_496_);
v___x_498_ = l_Lean_mkConst(v___x_497_, v___y_442_);
lean_inc_ref(v_inst_430_);
lean_inc_ref_n(v_type_428_, 2);
v___x_499_ = l_Lean_mkAppB(v___x_498_, v_type_428_, v_inst_430_);
lean_inc(v_u_429_);
v___x_500_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1(v_u_429_, v_type_428_, v___x_495_, v___x_499_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
if (lean_ptr_tag(v___x_500_) == 0)
{
lean_object* v_a_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_512_; 
v_a_501_ = lean_ctor_get(v___x_500_, 0);
v_isSharedCheck_512_ = !lean_is_exclusive(v___x_500_);
if (v_isSharedCheck_512_ == 0)
{
v___x_503_ = v___x_500_;
v_isShared_504_ = v_isSharedCheck_512_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_a_501_);
lean_dec(v___x_500_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_512_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_510_; 
v___x_505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_505_, 0, v_a_486_);
v___x_506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_506_, 0, v_a_494_);
v___x_507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_507_, 0, v_a_501_);
v___x_508_ = lean_alloc_ctor(0, 11, 1);
lean_ctor_set(v___x_508_, 0, v___y_447_);
lean_ctor_set(v___x_508_, 1, v_type_428_);
lean_ctor_set(v___x_508_, 2, v_u_429_);
lean_ctor_set(v___x_508_, 3, v_inst_430_);
lean_ctor_set(v___x_508_, 4, v___y_446_);
lean_ctor_set(v___x_508_, 5, v___y_448_);
lean_ctor_set(v___x_508_, 6, v_a_461_);
lean_ctor_set(v___x_508_, 7, v___y_445_);
lean_ctor_set(v___x_508_, 8, v___x_505_);
lean_ctor_set(v___x_508_, 9, v___x_506_);
lean_ctor_set(v___x_508_, 10, v___x_507_);
lean_ctor_set_uint8(v___x_508_, sizeof(void*)*11, v_integers_431_);
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 0, v___x_508_);
v___x_510_ = v___x_503_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v___x_508_);
v___x_510_ = v_reuseFailAlloc_511_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
return v___x_510_;
}
}
}
else
{
lean_object* v_a_513_; lean_object* v___x_515_; uint8_t v_isShared_516_; uint8_t v_isSharedCheck_520_; 
lean_dec(v_a_494_);
lean_dec(v_a_486_);
lean_dec(v_a_461_);
lean_dec_ref(v___y_448_);
lean_dec(v___y_447_);
lean_dec_ref(v___y_446_);
lean_dec_ref(v___y_445_);
lean_dec_ref(v_inst_430_);
lean_dec(v_u_429_);
lean_dec_ref(v_type_428_);
v_a_513_ = lean_ctor_get(v___x_500_, 0);
v_isSharedCheck_520_ = !lean_is_exclusive(v___x_500_);
if (v_isSharedCheck_520_ == 0)
{
v___x_515_ = v___x_500_;
v_isShared_516_ = v_isSharedCheck_520_;
goto v_resetjp_514_;
}
else
{
lean_inc(v_a_513_);
lean_dec(v___x_500_);
v___x_515_ = lean_box(0);
v_isShared_516_ = v_isSharedCheck_520_;
goto v_resetjp_514_;
}
v_resetjp_514_:
{
lean_object* v___x_518_; 
if (v_isShared_516_ == 0)
{
v___x_518_ = v___x_515_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v_a_513_);
v___x_518_ = v_reuseFailAlloc_519_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
return v___x_518_;
}
}
}
}
else
{
lean_object* v_a_521_; lean_object* v___x_523_; uint8_t v_isShared_524_; uint8_t v_isSharedCheck_528_; 
lean_dec(v_a_486_);
lean_dec(v_a_461_);
lean_dec_ref(v___y_448_);
lean_dec(v___y_447_);
lean_dec_ref(v___y_446_);
lean_dec_ref(v___y_445_);
lean_dec(v___y_442_);
lean_dec_ref(v_inst_430_);
lean_dec(v_u_429_);
lean_dec_ref(v_type_428_);
v_a_521_ = lean_ctor_get(v___x_493_, 0);
v_isSharedCheck_528_ = !lean_is_exclusive(v___x_493_);
if (v_isSharedCheck_528_ == 0)
{
v___x_523_ = v___x_493_;
v_isShared_524_ = v_isSharedCheck_528_;
goto v_resetjp_522_;
}
else
{
lean_inc(v_a_521_);
lean_dec(v___x_493_);
v___x_523_ = lean_box(0);
v_isShared_524_ = v_isSharedCheck_528_;
goto v_resetjp_522_;
}
v_resetjp_522_:
{
lean_object* v___x_526_; 
if (v_isShared_524_ == 0)
{
v___x_526_ = v___x_523_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v_a_521_);
v___x_526_ = v_reuseFailAlloc_527_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
return v___x_526_;
}
}
}
}
else
{
lean_object* v_a_529_; lean_object* v___x_531_; uint8_t v_isShared_532_; uint8_t v_isSharedCheck_536_; 
lean_dec_ref(v_group_474_);
lean_dec(v_a_461_);
lean_dec_ref(v___y_448_);
lean_dec(v___y_447_);
lean_dec_ref(v___y_446_);
lean_dec_ref(v___y_445_);
lean_dec(v___y_442_);
lean_dec_ref(v_inst_430_);
lean_dec(v_u_429_);
lean_dec_ref(v_type_428_);
v_a_529_ = lean_ctor_get(v___x_485_, 0);
v_isSharedCheck_536_ = !lean_is_exclusive(v___x_485_);
if (v_isSharedCheck_536_ == 0)
{
v___x_531_ = v___x_485_;
v_isShared_532_ = v_isSharedCheck_536_;
goto v_resetjp_530_;
}
else
{
lean_inc(v_a_529_);
lean_dec(v___x_485_);
v___x_531_ = lean_box(0);
v_isShared_532_ = v_isSharedCheck_536_;
goto v_resetjp_530_;
}
v_resetjp_530_:
{
lean_object* v___x_534_; 
if (v_isShared_532_ == 0)
{
v___x_534_ = v___x_531_;
goto v_reusejp_533_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v_a_529_);
v___x_534_ = v_reuseFailAlloc_535_;
goto v_reusejp_533_;
}
v_reusejp_533_:
{
return v___x_534_;
}
}
}
}
}
}
else
{
lean_object* v_a_538_; lean_object* v___x_540_; uint8_t v_isShared_541_; uint8_t v_isSharedCheck_545_; 
lean_dec_ref(v___y_448_);
lean_dec(v___y_447_);
lean_dec_ref(v___y_446_);
lean_dec_ref(v___y_445_);
lean_dec(v___y_442_);
lean_dec_ref(v_inst_430_);
lean_dec(v_u_429_);
lean_dec_ref(v_type_428_);
v_a_538_ = lean_ctor_get(v___x_460_, 0);
v_isSharedCheck_545_ = !lean_is_exclusive(v___x_460_);
if (v_isSharedCheck_545_ == 0)
{
v___x_540_ = v___x_460_;
v_isShared_541_ = v_isSharedCheck_545_;
goto v_resetjp_539_;
}
else
{
lean_inc(v_a_538_);
lean_dec(v___x_460_);
v___x_540_ = lean_box(0);
v_isShared_541_ = v_isSharedCheck_545_;
goto v_resetjp_539_;
}
v_resetjp_539_:
{
lean_object* v___x_543_; 
if (v_isShared_541_ == 0)
{
v___x_543_ = v___x_540_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_544_; 
v_reuseFailAlloc_544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_544_, 0, v_a_538_);
v___x_543_ = v_reuseFailAlloc_544_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
return v___x_543_;
}
}
}
}
v___jp_546_:
{
lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_560_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__17));
lean_inc_ref(v___y_547_);
v___x_561_ = l_Lean_Name_mkStr2(v___y_547_, v___x_560_);
lean_inc(v___y_549_);
v___x_562_ = l_Lean_mkConst(v___x_561_, v___y_549_);
lean_inc_ref(v_zeroInst_553_);
lean_inc_ref(v_type_428_);
v___x_563_ = l_Lean_mkAppB(v___x_562_, v_type_428_, v_zeroInst_553_);
v___x_564_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn(v___x_563_, v___y_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_);
if (lean_ptr_tag(v___x_564_) == 0)
{
lean_object* v_a_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v_ofNatInst_x27_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v_a_565_ = lean_ctor_get(v___x_564_, 0);
lean_inc(v_a_565_);
lean_dec_ref_known(v___x_564_, 1);
v___x_566_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__18));
lean_inc_ref(v___y_547_);
v___x_567_ = l_Lean_Name_mkStr2(v___y_547_, v___x_566_);
lean_inc_n(v___y_549_, 2);
v___x_568_ = l_Lean_mkConst(v___x_567_, v___y_549_);
lean_inc_ref_n(v_type_428_, 2);
v_ofNatInst_x27_569_ = l_Lean_mkAppB(v___x_568_, v_type_428_, v_zeroInst_553_);
v___x_570_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__19));
v___x_571_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__20));
v___x_572_ = l_Lean_mkConst(v___x_571_, v___y_549_);
v___x_573_ = lean_unsigned_to_nat(0u);
v___x_574_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__21, &l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__21_once, _init_l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__21);
v___x_575_ = l_Lean_mkAppB(v___x_572_, v_type_428_, v___x_574_);
v___x_576_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_575_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_);
if (lean_ptr_tag(v___x_576_) == 0)
{
lean_object* v_a_577_; 
v_a_577_ = lean_ctor_get(v___x_576_, 0);
lean_inc(v_a_577_);
lean_dec_ref_known(v___x_576_, 1);
if (!lean_is_scalar(v_a_577_))
{
lean_object* v_val_578_; lean_object* v___x_579_; lean_object* v___x_580_; 
v_val_578_ = lean_ctor_get(v_a_577_, 0);
lean_inc_n(v_val_578_, 2);
lean_dec_ref_known(v_a_577_, 1);
v___x_579_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22));
v___x_580_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_579_, v_val_578_, v_ofNatInst_x27_569_, v___y_556_, v___y_557_, v___y_558_, v___y_559_);
if (lean_ptr_tag(v___x_580_) == 0)
{
lean_dec_ref_known(v___x_580_, 1);
v___y_440_ = v___y_548_;
v___y_441_ = v___x_574_;
v___y_442_ = v___y_549_;
v___y_443_ = v___x_570_;
v___y_444_ = v___y_550_;
v___y_445_ = v_a_565_;
v___y_446_ = v___y_551_;
v___y_447_ = v___x_573_;
v___y_448_ = v___y_552_;
v_ofNatInst_449_ = v_val_578_;
v___y_450_ = v___y_554_;
v___y_451_ = v___y_555_;
v___y_452_ = v___y_556_;
v___y_453_ = v___y_557_;
v___y_454_ = v___y_558_;
v___y_455_ = v___y_559_;
goto v___jp_439_;
}
else
{
lean_object* v_a_581_; lean_object* v___x_583_; uint8_t v_isShared_584_; uint8_t v_isSharedCheck_588_; 
lean_dec(v_val_578_);
lean_dec(v_a_565_);
lean_dec_ref(v___y_552_);
lean_dec_ref(v___y_551_);
lean_dec(v___y_549_);
lean_dec_ref(v_inst_430_);
lean_dec(v_u_429_);
lean_dec_ref(v_type_428_);
v_a_581_ = lean_ctor_get(v___x_580_, 0);
v_isSharedCheck_588_ = !lean_is_exclusive(v___x_580_);
if (v_isSharedCheck_588_ == 0)
{
v___x_583_ = v___x_580_;
v_isShared_584_ = v_isSharedCheck_588_;
goto v_resetjp_582_;
}
else
{
lean_inc(v_a_581_);
lean_dec(v___x_580_);
v___x_583_ = lean_box(0);
v_isShared_584_ = v_isSharedCheck_588_;
goto v_resetjp_582_;
}
v_resetjp_582_:
{
lean_object* v___x_586_; 
if (v_isShared_584_ == 0)
{
v___x_586_ = v___x_583_;
goto v_reusejp_585_;
}
else
{
lean_object* v_reuseFailAlloc_587_; 
v_reuseFailAlloc_587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_587_, 0, v_a_581_);
v___x_586_ = v_reuseFailAlloc_587_;
goto v_reusejp_585_;
}
v_reusejp_585_:
{
return v___x_586_;
}
}
}
}
else
{
v___y_440_ = v___y_548_;
v___y_441_ = v___x_574_;
v___y_442_ = v___y_549_;
v___y_443_ = v___x_570_;
v___y_444_ = v___y_550_;
v___y_445_ = v_a_565_;
v___y_446_ = v___y_551_;
v___y_447_ = v___x_573_;
v___y_448_ = v___y_552_;
v_ofNatInst_449_ = v_ofNatInst_x27_569_;
v___y_450_ = v___y_554_;
v___y_451_ = v___y_555_;
v___y_452_ = v___y_556_;
v___y_453_ = v___y_557_;
v___y_454_ = v___y_558_;
v___y_455_ = v___y_559_;
goto v___jp_439_;
}
}
else
{
lean_object* v_a_589_; lean_object* v___x_591_; uint8_t v_isShared_592_; uint8_t v_isSharedCheck_596_; 
lean_dec_ref(v_ofNatInst_x27_569_);
lean_dec(v_a_565_);
lean_dec_ref(v___y_552_);
lean_dec_ref(v___y_551_);
lean_dec(v___y_549_);
lean_dec_ref(v_inst_430_);
lean_dec(v_u_429_);
lean_dec_ref(v_type_428_);
v_a_589_ = lean_ctor_get(v___x_576_, 0);
v_isSharedCheck_596_ = !lean_is_exclusive(v___x_576_);
if (v_isSharedCheck_596_ == 0)
{
v___x_591_ = v___x_576_;
v_isShared_592_ = v_isSharedCheck_596_;
goto v_resetjp_590_;
}
else
{
lean_inc(v_a_589_);
lean_dec(v___x_576_);
v___x_591_ = lean_box(0);
v_isShared_592_ = v_isSharedCheck_596_;
goto v_resetjp_590_;
}
v_resetjp_590_:
{
lean_object* v___x_594_; 
if (v_isShared_592_ == 0)
{
v___x_594_ = v___x_591_;
goto v_reusejp_593_;
}
else
{
lean_object* v_reuseFailAlloc_595_; 
v_reuseFailAlloc_595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_595_, 0, v_a_589_);
v___x_594_ = v_reuseFailAlloc_595_;
goto v_reusejp_593_;
}
v_reusejp_593_:
{
return v___x_594_;
}
}
}
}
else
{
lean_object* v_a_597_; lean_object* v___x_599_; uint8_t v_isShared_600_; uint8_t v_isSharedCheck_604_; 
lean_dec_ref(v_zeroInst_553_);
lean_dec_ref(v___y_552_);
lean_dec_ref(v___y_551_);
lean_dec(v___y_549_);
lean_dec_ref(v_inst_430_);
lean_dec(v_u_429_);
lean_dec_ref(v_type_428_);
v_a_597_ = lean_ctor_get(v___x_564_, 0);
v_isSharedCheck_604_ = !lean_is_exclusive(v___x_564_);
if (v_isSharedCheck_604_ == 0)
{
v___x_599_ = v___x_564_;
v_isShared_600_ = v_isSharedCheck_604_;
goto v_resetjp_598_;
}
else
{
lean_inc(v_a_597_);
lean_dec(v___x_564_);
v___x_599_ = lean_box(0);
v_isShared_600_ = v_isSharedCheck_604_;
goto v_resetjp_598_;
}
v_resetjp_598_:
{
lean_object* v___x_602_; 
if (v_isShared_600_ == 0)
{
v___x_602_ = v___x_599_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v_a_597_);
v___x_602_ = v_reuseFailAlloc_603_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
return v___x_602_;
}
}
}
}
v___jp_605_:
{
lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v_monoid_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; 
v___x_607_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23));
v___x_608_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24));
v___x_609_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__27));
v___x_610_ = lean_box(0);
lean_inc_n(v_u_429_, 2);
v___x_611_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_611_, 0, v_u_429_);
lean_ctor_set(v___x_611_, 1, v___x_610_);
lean_inc_ref_n(v___x_611_, 3);
v___x_612_ = l_Lean_mkConst(v___x_609_, v___x_611_);
lean_inc_ref(v___y_606_);
lean_inc_ref_n(v_type_428_, 4);
v_monoid_613_ = l_Lean_mkAppB(v___x_612_, v_type_428_, v___y_606_);
v___x_614_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__29));
v___x_615_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31));
v___x_616_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__33));
v___x_617_ = l_Lean_mkConst(v___x_616_, v___x_611_);
v___x_618_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__36));
v___x_619_ = l_Lean_mkConst(v___x_618_, v___x_611_);
lean_inc_ref(v_monoid_613_);
v___x_620_ = l_Lean_mkAppB(v___x_619_, v_type_428_, v_monoid_613_);
v___x_621_ = l_Lean_mkAppB(v___x_617_, v_type_428_, v___x_620_);
v___x_622_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0(v_type_428_, v_u_429_, v___x_614_, v___x_615_, v___x_621_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_);
if (lean_ptr_tag(v___x_622_) == 0)
{
lean_object* v_a_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; 
v_a_623_ = lean_ctor_get(v___x_622_, 0);
lean_inc(v_a_623_);
lean_dec_ref_known(v___x_622_, 1);
v___x_624_ = l_Lean_Nat_mkType;
v___x_625_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__38));
lean_inc_ref(v___x_611_);
v___x_626_ = l_Lean_mkConst(v___x_625_, v___x_611_);
lean_inc_ref_n(v_type_428_, 2);
v___x_627_ = l_Lean_mkAppB(v___x_626_, v_type_428_, v___y_606_);
lean_inc(v_u_429_);
v___x_628_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1(v_u_429_, v_type_428_, v___x_624_, v___x_627_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_);
if (lean_ptr_tag(v___x_628_) == 0)
{
lean_object* v_a_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v_zeroInst_x27_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; 
v_a_629_ = lean_ctor_get(v___x_628_, 0);
lean_inc(v_a_629_);
lean_dec_ref_known(v___x_628_, 1);
v___x_630_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__40));
lean_inc_ref_n(v___x_611_, 2);
v___x_631_ = l_Lean_mkConst(v___x_630_, v___x_611_);
lean_inc_ref_n(v_type_428_, 2);
v_zeroInst_x27_632_ = l_Lean_mkAppB(v___x_631_, v_type_428_, v_monoid_613_);
v___x_633_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__41));
v___x_634_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__42));
v___x_635_ = l_Lean_mkConst(v___x_634_, v___x_611_);
v___x_636_ = l_Lean_Expr_app___override(v___x_635_, v_type_428_);
v___x_637_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_636_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_);
if (lean_ptr_tag(v___x_637_) == 0)
{
lean_object* v_a_638_; 
v_a_638_ = lean_ctor_get(v___x_637_, 0);
lean_inc(v_a_638_);
lean_dec_ref_known(v___x_637_, 1);
if (!lean_is_scalar(v_a_638_))
{
lean_object* v_val_639_; lean_object* v___x_640_; lean_object* v___x_641_; 
v_val_639_ = lean_ctor_get(v_a_638_, 0);
lean_inc_n(v_val_639_, 2);
lean_dec_ref_known(v_a_638_, 1);
v___x_640_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__43));
v___x_641_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_640_, v_val_639_, v_zeroInst_x27_632_, v___y_434_, v___y_435_, v___y_436_, v___y_437_);
if (lean_ptr_tag(v___x_641_) == 0)
{
lean_dec_ref_known(v___x_641_, 1);
v___y_547_ = v___x_633_;
v___y_548_ = v___x_607_;
v___y_549_ = v___x_611_;
v___y_550_ = v___x_608_;
v___y_551_ = v_a_623_;
v___y_552_ = v_a_629_;
v_zeroInst_553_ = v_val_639_;
v___y_554_ = v___y_432_;
v___y_555_ = v___y_433_;
v___y_556_ = v___y_434_;
v___y_557_ = v___y_435_;
v___y_558_ = v___y_436_;
v___y_559_ = v___y_437_;
goto v___jp_546_;
}
else
{
lean_object* v_a_642_; lean_object* v___x_644_; uint8_t v_isShared_645_; uint8_t v_isSharedCheck_649_; 
lean_dec(v_val_639_);
lean_dec(v_a_629_);
lean_dec(v_a_623_);
lean_dec_ref_known(v___x_611_, 2);
lean_dec_ref(v_inst_430_);
lean_dec(v_u_429_);
lean_dec_ref(v_type_428_);
v_a_642_ = lean_ctor_get(v___x_641_, 0);
v_isSharedCheck_649_ = !lean_is_exclusive(v___x_641_);
if (v_isSharedCheck_649_ == 0)
{
v___x_644_ = v___x_641_;
v_isShared_645_ = v_isSharedCheck_649_;
goto v_resetjp_643_;
}
else
{
lean_inc(v_a_642_);
lean_dec(v___x_641_);
v___x_644_ = lean_box(0);
v_isShared_645_ = v_isSharedCheck_649_;
goto v_resetjp_643_;
}
v_resetjp_643_:
{
lean_object* v___x_647_; 
if (v_isShared_645_ == 0)
{
v___x_647_ = v___x_644_;
goto v_reusejp_646_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v_a_642_);
v___x_647_ = v_reuseFailAlloc_648_;
goto v_reusejp_646_;
}
v_reusejp_646_:
{
return v___x_647_;
}
}
}
}
else
{
v___y_547_ = v___x_633_;
v___y_548_ = v___x_607_;
v___y_549_ = v___x_611_;
v___y_550_ = v___x_608_;
v___y_551_ = v_a_623_;
v___y_552_ = v_a_629_;
v_zeroInst_553_ = v_zeroInst_x27_632_;
v___y_554_ = v___y_432_;
v___y_555_ = v___y_433_;
v___y_556_ = v___y_434_;
v___y_557_ = v___y_435_;
v___y_558_ = v___y_436_;
v___y_559_ = v___y_437_;
goto v___jp_546_;
}
}
else
{
lean_object* v_a_650_; lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_657_; 
lean_dec_ref(v_zeroInst_x27_632_);
lean_dec(v_a_629_);
lean_dec(v_a_623_);
lean_dec_ref_known(v___x_611_, 2);
lean_dec_ref(v_inst_430_);
lean_dec(v_u_429_);
lean_dec_ref(v_type_428_);
v_a_650_ = lean_ctor_get(v___x_637_, 0);
v_isSharedCheck_657_ = !lean_is_exclusive(v___x_637_);
if (v_isSharedCheck_657_ == 0)
{
v___x_652_ = v___x_637_;
v_isShared_653_ = v_isSharedCheck_657_;
goto v_resetjp_651_;
}
else
{
lean_inc(v_a_650_);
lean_dec(v___x_637_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_657_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
lean_object* v___x_655_; 
if (v_isShared_653_ == 0)
{
v___x_655_ = v___x_652_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_656_; 
v_reuseFailAlloc_656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_656_, 0, v_a_650_);
v___x_655_ = v_reuseFailAlloc_656_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
return v___x_655_;
}
}
}
}
else
{
lean_object* v_a_658_; lean_object* v___x_660_; uint8_t v_isShared_661_; uint8_t v_isSharedCheck_665_; 
lean_dec(v_a_623_);
lean_dec_ref(v_monoid_613_);
lean_dec_ref_known(v___x_611_, 2);
lean_dec_ref(v_inst_430_);
lean_dec(v_u_429_);
lean_dec_ref(v_type_428_);
v_a_658_ = lean_ctor_get(v___x_628_, 0);
v_isSharedCheck_665_ = !lean_is_exclusive(v___x_628_);
if (v_isSharedCheck_665_ == 0)
{
v___x_660_ = v___x_628_;
v_isShared_661_ = v_isSharedCheck_665_;
goto v_resetjp_659_;
}
else
{
lean_inc(v_a_658_);
lean_dec(v___x_628_);
v___x_660_ = lean_box(0);
v_isShared_661_ = v_isSharedCheck_665_;
goto v_resetjp_659_;
}
v_resetjp_659_:
{
lean_object* v___x_663_; 
if (v_isShared_661_ == 0)
{
v___x_663_ = v___x_660_;
goto v_reusejp_662_;
}
else
{
lean_object* v_reuseFailAlloc_664_; 
v_reuseFailAlloc_664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_664_, 0, v_a_658_);
v___x_663_ = v_reuseFailAlloc_664_;
goto v_reusejp_662_;
}
v_reusejp_662_:
{
return v___x_663_;
}
}
}
}
else
{
lean_object* v_a_666_; lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_673_; 
lean_dec_ref(v_monoid_613_);
lean_dec_ref_known(v___x_611_, 2);
lean_dec_ref(v___y_606_);
lean_dec_ref(v_inst_430_);
lean_dec(v_u_429_);
lean_dec_ref(v_type_428_);
v_a_666_ = lean_ctor_get(v___x_622_, 0);
v_isSharedCheck_673_ = !lean_is_exclusive(v___x_622_);
if (v_isSharedCheck_673_ == 0)
{
v___x_668_ = v___x_622_;
v_isShared_669_ = v_isSharedCheck_673_;
goto v_resetjp_667_;
}
else
{
lean_inc(v_a_666_);
lean_dec(v___x_622_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_673_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v___x_671_; 
if (v_isShared_669_ == 0)
{
v___x_671_ = v___x_668_;
goto v_reusejp_670_;
}
else
{
lean_object* v_reuseFailAlloc_672_; 
v_reuseFailAlloc_672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_672_, 0, v_a_666_);
v___x_671_ = v_reuseFailAlloc_672_;
goto v_reusejp_670_;
}
v_reusejp_670_:
{
return v___x_671_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___boxed(lean_object* v_type_679_, lean_object* v_u_680_, lean_object* v_inst_681_, lean_object* v_integers_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_){
_start:
{
uint8_t v_integers_boxed_690_; lean_object* v_res_691_; 
v_integers_boxed_690_ = lean_unbox(v_integers_682_);
v_res_691_ = l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0(v_type_679_, v_u_680_, v_inst_681_, v_integers_boxed_690_, v___y_683_, v___y_684_, v___y_685_, v___y_686_, v___y_687_, v___y_688_);
lean_dec(v___y_688_);
lean_dec_ref(v___y_687_);
lean_dec(v___y_686_);
lean_dec_ref(v___y_685_);
lean_dec(v___y_684_);
lean_dec_ref(v___y_683_);
return v_res_691_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__1(void){
_start:
{
lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_693_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__0));
v___x_694_ = l_Lean_stringToMessageData(v___x_693_);
return v___x_694_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__3(void){
_start:
{
lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_696_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__2));
v___x_697_ = l_Lean_stringToMessageData(v___x_696_);
return v___x_697_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f(lean_object* v_type_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_){
_start:
{
lean_object* v___x_717_; 
lean_inc_ref(v_type_706_);
v___x_717_ = l_Lean_Meta_getDecLevel_x3f(v_type_706_, v_a_709_, v_a_710_, v_a_711_, v_a_712_);
if (lean_ptr_tag(v___x_717_) == 0)
{
lean_object* v_a_718_; lean_object* v___x_720_; uint8_t v_isShared_721_; uint8_t v_isSharedCheck_856_; 
v_a_718_ = lean_ctor_get(v___x_717_, 0);
v_isSharedCheck_856_ = !lean_is_exclusive(v___x_717_);
if (v_isSharedCheck_856_ == 0)
{
v___x_720_ = v___x_717_;
v_isShared_721_ = v_isSharedCheck_856_;
goto v_resetjp_719_;
}
else
{
lean_inc(v_a_718_);
lean_dec(v___x_717_);
v___x_720_ = lean_box(0);
v_isShared_721_ = v_isSharedCheck_856_;
goto v_resetjp_719_;
}
v_resetjp_719_:
{
if (lean_obj_tag(v_a_718_) == 1)
{
lean_object* v_val_722_; lean_object* v___x_724_; uint8_t v_isShared_725_; uint8_t v_isSharedCheck_851_; 
lean_del_object(v___x_720_);
v_val_722_ = lean_ctor_get(v_a_718_, 0);
v_isSharedCheck_851_ = !lean_is_exclusive(v_a_718_);
if (v_isSharedCheck_851_ == 0)
{
v___x_724_ = v_a_718_;
v_isShared_725_ = v_isSharedCheck_851_;
goto v_resetjp_723_;
}
else
{
lean_inc(v_val_722_);
lean_dec(v_a_718_);
v___x_724_ = lean_box(0);
v_isShared_725_ = v_isSharedCheck_851_;
goto v_resetjp_723_;
}
v_resetjp_723_:
{
lean_object* v_fst_727_; uint8_t v_snd_728_; lean_object* v___y_729_; lean_object* v___y_730_; lean_object* v___y_731_; lean_object* v___y_732_; lean_object* v___y_733_; lean_object* v___y_734_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; 
v___x_811_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__4));
v___x_812_ = lean_box(0);
lean_inc(v_val_722_);
v___x_813_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_813_, 0, v_val_722_);
lean_ctor_set(v___x_813_, 1, v___x_812_);
lean_inc_ref(v___x_813_);
v___x_814_ = l_Lean_mkConst(v___x_811_, v___x_813_);
lean_inc_ref(v_type_706_);
v___x_815_ = l_Lean_Expr_app___override(v___x_814_, v_type_706_);
v___x_816_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_815_, v_a_708_, v_a_709_, v_a_710_, v_a_711_, v_a_712_);
if (lean_ptr_tag(v___x_816_) == 0)
{
lean_object* v_a_817_; 
v_a_817_ = lean_ctor_get(v___x_816_, 0);
lean_inc(v_a_817_);
lean_dec_ref_known(v___x_816_, 1);
if (!lean_is_scalar(v_a_817_))
{
lean_object* v_val_841_; uint8_t v___x_842_; 
lean_dec_ref_known(v___x_813_, 2);
v_val_841_ = lean_ctor_get(v_a_817_, 0);
lean_inc(v_val_841_);
lean_dec_ref_known(v_a_817_, 1);
v___x_842_ = 1;
v_fst_727_ = v_val_841_;
v_snd_728_ = v___x_842_;
v___y_729_ = v_a_707_;
v___y_730_ = v_a_708_;
v___y_731_ = v_a_709_;
v___y_732_ = v_a_710_;
v___y_733_ = v_a_711_;
v___y_734_ = v_a_712_;
goto v___jp_726_;
}
else
{
lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; 
v___x_818_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__5));
v___x_819_ = l_Lean_mkConst(v___x_818_, v___x_813_);
lean_inc_ref(v_type_706_);
v___x_820_ = l_Lean_Expr_app___override(v___x_819_, v_type_706_);
v___x_821_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_820_, v_a_708_, v_a_709_, v_a_710_, v_a_711_, v_a_712_);
if (lean_ptr_tag(v___x_821_) == 0)
{
lean_object* v_a_822_; lean_object* v___x_824_; uint8_t v_isShared_825_; uint8_t v_isSharedCheck_832_; 
v_a_822_ = lean_ctor_get(v___x_821_, 0);
v_isSharedCheck_832_ = !lean_is_exclusive(v___x_821_);
if (v_isSharedCheck_832_ == 0)
{
v___x_824_ = v___x_821_;
v_isShared_825_ = v_isSharedCheck_832_;
goto v_resetjp_823_;
}
else
{
lean_inc(v_a_822_);
lean_dec(v___x_821_);
v___x_824_ = lean_box(0);
v_isShared_825_ = v_isSharedCheck_832_;
goto v_resetjp_823_;
}
v_resetjp_823_:
{
if (lean_obj_tag(v_a_822_) == 1)
{
lean_object* v_val_826_; uint8_t v___x_827_; 
lean_del_object(v___x_824_);
v_val_826_ = lean_ctor_get(v_a_822_, 0);
lean_inc(v_val_826_);
lean_dec_ref_known(v_a_822_, 1);
v___x_827_ = 0;
v_fst_727_ = v_val_826_;
v_snd_728_ = v___x_827_;
v___y_729_ = v_a_707_;
v___y_730_ = v_a_708_;
v___y_731_ = v_a_709_;
v___y_732_ = v_a_710_;
v___y_733_ = v_a_711_;
v___y_734_ = v_a_712_;
goto v___jp_726_;
}
else
{
lean_object* v___x_828_; lean_object* v___x_830_; 
lean_dec(v_a_822_);
lean_del_object(v___x_724_);
lean_dec(v_val_722_);
lean_dec_ref(v_type_706_);
v___x_828_ = lean_box(0);
if (v_isShared_825_ == 0)
{
lean_ctor_set(v___x_824_, 0, v___x_828_);
v___x_830_ = v___x_824_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_831_; 
v_reuseFailAlloc_831_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_831_, 0, v___x_828_);
v___x_830_ = v_reuseFailAlloc_831_;
goto v_reusejp_829_;
}
v_reusejp_829_:
{
return v___x_830_;
}
}
}
}
else
{
lean_object* v_a_833_; lean_object* v___x_835_; uint8_t v_isShared_836_; uint8_t v_isSharedCheck_840_; 
lean_del_object(v___x_724_);
lean_dec(v_val_722_);
lean_dec_ref(v_type_706_);
v_a_833_ = lean_ctor_get(v___x_821_, 0);
v_isSharedCheck_840_ = !lean_is_exclusive(v___x_821_);
if (v_isSharedCheck_840_ == 0)
{
v___x_835_ = v___x_821_;
v_isShared_836_ = v_isSharedCheck_840_;
goto v_resetjp_834_;
}
else
{
lean_inc(v_a_833_);
lean_dec(v___x_821_);
v___x_835_ = lean_box(0);
v_isShared_836_ = v_isSharedCheck_840_;
goto v_resetjp_834_;
}
v_resetjp_834_:
{
lean_object* v___x_838_; 
if (v_isShared_836_ == 0)
{
v___x_838_ = v___x_835_;
goto v_reusejp_837_;
}
else
{
lean_object* v_reuseFailAlloc_839_; 
v_reuseFailAlloc_839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_839_, 0, v_a_833_);
v___x_838_ = v_reuseFailAlloc_839_;
goto v_reusejp_837_;
}
v_reusejp_837_:
{
return v___x_838_;
}
}
}
}
}
else
{
lean_object* v_a_843_; lean_object* v___x_845_; uint8_t v_isShared_846_; uint8_t v_isSharedCheck_850_; 
lean_dec_ref_known(v___x_813_, 2);
lean_del_object(v___x_724_);
lean_dec(v_val_722_);
lean_dec_ref(v_type_706_);
v_a_843_ = lean_ctor_get(v___x_816_, 0);
v_isSharedCheck_850_ = !lean_is_exclusive(v___x_816_);
if (v_isSharedCheck_850_ == 0)
{
v___x_845_ = v___x_816_;
v_isShared_846_ = v_isSharedCheck_850_;
goto v_resetjp_844_;
}
else
{
lean_inc(v_a_843_);
lean_dec(v___x_816_);
v___x_845_ = lean_box(0);
v_isShared_846_ = v_isSharedCheck_850_;
goto v_resetjp_844_;
}
v_resetjp_844_:
{
lean_object* v___x_848_; 
if (v_isShared_846_ == 0)
{
v___x_848_ = v___x_845_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_849_; 
v_reuseFailAlloc_849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_849_, 0, v_a_843_);
v___x_848_ = v_reuseFailAlloc_849_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
return v___x_848_;
}
}
}
v___jp_726_:
{
lean_object* v___x_735_; 
lean_inc_ref(v_type_706_);
v___x_735_ = l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0(v_type_706_, v_val_722_, v_fst_727_, v_snd_728_, v___y_729_, v___y_730_, v___y_731_, v___y_732_, v___y_733_, v___y_734_);
if (lean_ptr_tag(v___x_735_) == 0)
{
lean_object* v_a_736_; lean_object* v___x_737_; 
lean_dec_ref(v_type_706_);
v_a_736_ = lean_ctor_get(v___x_735_, 0);
lean_inc(v_a_736_);
lean_dec_ref_known(v___x_735_, 1);
v___x_737_ = l_Lean_Meta_Sym_Arith_getArithState___redArg(v___y_730_, v___y_733_);
if (lean_ptr_tag(v___x_737_) == 0)
{
lean_object* v_a_738_; lean_object* v_modules_739_; lean_object* v___x_740_; lean_object* v___f_741_; lean_object* v___x_742_; lean_object* v___x_743_; 
v_a_738_ = lean_ctor_get(v___x_737_, 0);
lean_inc(v_a_738_);
lean_dec_ref_known(v___x_737_, 1);
v_modules_739_ = lean_ctor_get(v_a_738_, 8);
lean_inc_ref(v_modules_739_);
lean_dec(v_a_738_);
v___x_740_ = lean_array_get_size(v_modules_739_);
lean_dec_ref(v_modules_739_);
v___f_741_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___lam__0), 3, 2);
lean_closure_set(v___f_741_, 0, v_a_736_);
lean_closure_set(v___f_741_, 1, v___x_740_);
v___x_742_ = l_Lean_Meta_Sym_Arith_arithExt;
v___x_743_ = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_742_, v___f_741_, v___y_730_);
if (lean_ptr_tag(v___x_743_) == 0)
{
lean_object* v___x_745_; uint8_t v_isShared_746_; uint8_t v_isSharedCheck_753_; 
v_isSharedCheck_753_ = !lean_is_exclusive(v___x_743_);
if (v_isSharedCheck_753_ == 0)
{
lean_object* v_unused_754_; 
v_unused_754_ = lean_ctor_get(v___x_743_, 0);
lean_dec(v_unused_754_);
v___x_745_ = v___x_743_;
v_isShared_746_ = v_isSharedCheck_753_;
goto v_resetjp_744_;
}
else
{
lean_dec(v___x_743_);
v___x_745_ = lean_box(0);
v_isShared_746_ = v_isSharedCheck_753_;
goto v_resetjp_744_;
}
v_resetjp_744_:
{
lean_object* v___x_748_; 
if (v_isShared_725_ == 0)
{
lean_ctor_set(v___x_724_, 0, v___x_740_);
v___x_748_ = v___x_724_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_752_; 
v_reuseFailAlloc_752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_752_, 0, v___x_740_);
v___x_748_ = v_reuseFailAlloc_752_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
lean_object* v___x_750_; 
if (v_isShared_746_ == 0)
{
lean_ctor_set(v___x_745_, 0, v___x_748_);
v___x_750_ = v___x_745_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_751_; 
v_reuseFailAlloc_751_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_751_, 0, v___x_748_);
v___x_750_ = v_reuseFailAlloc_751_;
goto v_reusejp_749_;
}
v_reusejp_749_:
{
return v___x_750_;
}
}
}
}
else
{
lean_object* v_a_755_; lean_object* v___x_757_; uint8_t v_isShared_758_; uint8_t v_isSharedCheck_762_; 
lean_del_object(v___x_724_);
v_a_755_ = lean_ctor_get(v___x_743_, 0);
v_isSharedCheck_762_ = !lean_is_exclusive(v___x_743_);
if (v_isSharedCheck_762_ == 0)
{
v___x_757_ = v___x_743_;
v_isShared_758_ = v_isSharedCheck_762_;
goto v_resetjp_756_;
}
else
{
lean_inc(v_a_755_);
lean_dec(v___x_743_);
v___x_757_ = lean_box(0);
v_isShared_758_ = v_isSharedCheck_762_;
goto v_resetjp_756_;
}
v_resetjp_756_:
{
lean_object* v___x_760_; 
if (v_isShared_758_ == 0)
{
v___x_760_ = v___x_757_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v_a_755_);
v___x_760_ = v_reuseFailAlloc_761_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
return v___x_760_;
}
}
}
}
else
{
lean_object* v_a_763_; lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_770_; 
lean_dec(v_a_736_);
lean_del_object(v___x_724_);
v_a_763_ = lean_ctor_get(v___x_737_, 0);
v_isSharedCheck_770_ = !lean_is_exclusive(v___x_737_);
if (v_isSharedCheck_770_ == 0)
{
v___x_765_ = v___x_737_;
v_isShared_766_ = v_isSharedCheck_770_;
goto v_resetjp_764_;
}
else
{
lean_inc(v_a_763_);
lean_dec(v___x_737_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_770_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
lean_object* v___x_768_; 
if (v_isShared_766_ == 0)
{
v___x_768_ = v___x_765_;
goto v_reusejp_767_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v_a_763_);
v___x_768_ = v_reuseFailAlloc_769_;
goto v_reusejp_767_;
}
v_reusejp_767_:
{
return v___x_768_;
}
}
}
}
else
{
lean_object* v_a_771_; lean_object* v___x_773_; uint8_t v_isShared_774_; uint8_t v_isSharedCheck_810_; 
lean_del_object(v___x_724_);
v_a_771_ = lean_ctor_get(v___x_735_, 0);
v_isSharedCheck_810_ = !lean_is_exclusive(v___x_735_);
if (v_isSharedCheck_810_ == 0)
{
v___x_773_ = v___x_735_;
v_isShared_774_ = v_isSharedCheck_810_;
goto v_resetjp_772_;
}
else
{
lean_inc(v_a_771_);
lean_dec(v___x_735_);
v___x_773_ = lean_box(0);
v_isShared_774_ = v_isSharedCheck_810_;
goto v_resetjp_772_;
}
v_resetjp_772_:
{
uint8_t v___x_775_; 
v___x_775_ = l_Lean_Exception_isInterrupt(v_a_771_);
if (v___x_775_ == 0)
{
uint8_t v___x_776_; 
lean_inc(v_a_771_);
v___x_776_ = l_Lean_Exception_isRuntime(v_a_771_);
if (v___x_776_ == 0)
{
lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; 
lean_del_object(v___x_773_);
v___x_777_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__1, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__1);
v___x_778_ = l_Lean_indentExpr(v_type_706_);
v___x_779_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_779_, 0, v___x_777_);
lean_ctor_set(v___x_779_, 1, v___x_778_);
v___x_780_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__3);
v___x_781_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_781_, 0, v___x_779_);
lean_ctor_set(v___x_781_, 1, v___x_780_);
v___x_782_ = l_Lean_Exception_toMessageData(v_a_771_);
lean_dec(v_a_771_);
v___x_783_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_783_, 0, v___x_781_);
lean_ctor_set(v___x_783_, 1, v___x_782_);
v___x_784_ = l_Lean_Meta_Sym_getConfig___redArg(v___y_729_);
if (lean_ptr_tag(v___x_784_) == 0)
{
lean_object* v_a_785_; uint8_t v_verbose_786_; 
v_a_785_ = lean_ctor_get(v___x_784_, 0);
lean_inc(v_a_785_);
lean_dec_ref_known(v___x_784_, 1);
v_verbose_786_ = lean_ctor_get_uint8(v_a_785_, 0);
lean_dec(v_a_785_);
if (v_verbose_786_ == 0)
{
lean_dec_ref_known(v___x_783_, 2);
goto v___jp_714_;
}
else
{
lean_object* v___x_787_; 
v___x_787_ = l_Lean_Meta_Sym_reportIssue(v___x_783_, v___y_729_, v___y_730_, v___y_731_, v___y_732_, v___y_733_, v___y_734_);
if (lean_ptr_tag(v___x_787_) == 0)
{
lean_dec_ref_known(v___x_787_, 1);
goto v___jp_714_;
}
else
{
lean_object* v_a_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_795_; 
v_a_788_ = lean_ctor_get(v___x_787_, 0);
v_isSharedCheck_795_ = !lean_is_exclusive(v___x_787_);
if (v_isSharedCheck_795_ == 0)
{
v___x_790_ = v___x_787_;
v_isShared_791_ = v_isSharedCheck_795_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_a_788_);
lean_dec(v___x_787_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_795_;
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
lean_object* v_reuseFailAlloc_794_; 
v_reuseFailAlloc_794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_794_, 0, v_a_788_);
v___x_793_ = v_reuseFailAlloc_794_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
return v___x_793_;
}
}
}
}
}
else
{
lean_object* v_a_796_; lean_object* v___x_798_; uint8_t v_isShared_799_; uint8_t v_isSharedCheck_803_; 
lean_dec_ref_known(v___x_783_, 2);
v_a_796_ = lean_ctor_get(v___x_784_, 0);
v_isSharedCheck_803_ = !lean_is_exclusive(v___x_784_);
if (v_isSharedCheck_803_ == 0)
{
v___x_798_ = v___x_784_;
v_isShared_799_ = v_isSharedCheck_803_;
goto v_resetjp_797_;
}
else
{
lean_inc(v_a_796_);
lean_dec(v___x_784_);
v___x_798_ = lean_box(0);
v_isShared_799_ = v_isSharedCheck_803_;
goto v_resetjp_797_;
}
v_resetjp_797_:
{
lean_object* v___x_801_; 
if (v_isShared_799_ == 0)
{
v___x_801_ = v___x_798_;
goto v_reusejp_800_;
}
else
{
lean_object* v_reuseFailAlloc_802_; 
v_reuseFailAlloc_802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_802_, 0, v_a_796_);
v___x_801_ = v_reuseFailAlloc_802_;
goto v_reusejp_800_;
}
v_reusejp_800_:
{
return v___x_801_;
}
}
}
}
else
{
lean_object* v___x_805_; 
lean_dec_ref(v_type_706_);
if (v_isShared_774_ == 0)
{
v___x_805_ = v___x_773_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v_a_771_);
v___x_805_ = v_reuseFailAlloc_806_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
return v___x_805_;
}
}
}
else
{
lean_object* v___x_808_; 
lean_dec_ref(v_type_706_);
if (v_isShared_774_ == 0)
{
v___x_808_ = v___x_773_;
goto v_reusejp_807_;
}
else
{
lean_object* v_reuseFailAlloc_809_; 
v_reuseFailAlloc_809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_809_, 0, v_a_771_);
v___x_808_ = v_reuseFailAlloc_809_;
goto v_reusejp_807_;
}
v_reusejp_807_:
{
return v___x_808_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_852_; lean_object* v___x_854_; 
lean_dec(v_a_718_);
lean_dec_ref(v_type_706_);
v___x_852_ = lean_box(0);
if (v_isShared_721_ == 0)
{
lean_ctor_set(v___x_720_, 0, v___x_852_);
v___x_854_ = v___x_720_;
goto v_reusejp_853_;
}
else
{
lean_object* v_reuseFailAlloc_855_; 
v_reuseFailAlloc_855_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_855_, 0, v___x_852_);
v___x_854_ = v_reuseFailAlloc_855_;
goto v_reusejp_853_;
}
v_reusejp_853_:
{
return v___x_854_;
}
}
}
}
else
{
lean_object* v_a_857_; lean_object* v___x_859_; uint8_t v_isShared_860_; uint8_t v_isSharedCheck_864_; 
lean_dec_ref(v_type_706_);
v_a_857_ = lean_ctor_get(v___x_717_, 0);
v_isSharedCheck_864_ = !lean_is_exclusive(v___x_717_);
if (v_isSharedCheck_864_ == 0)
{
v___x_859_ = v___x_717_;
v_isShared_860_ = v_isSharedCheck_864_;
goto v_resetjp_858_;
}
else
{
lean_inc(v_a_857_);
lean_dec(v___x_717_);
v___x_859_ = lean_box(0);
v_isShared_860_ = v_isSharedCheck_864_;
goto v_resetjp_858_;
}
v_resetjp_858_:
{
lean_object* v___x_862_; 
if (v_isShared_860_ == 0)
{
v___x_862_ = v___x_859_;
goto v_reusejp_861_;
}
else
{
lean_object* v_reuseFailAlloc_863_; 
v_reuseFailAlloc_863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_863_, 0, v_a_857_);
v___x_862_ = v_reuseFailAlloc_863_;
goto v_reusejp_861_;
}
v_reusejp_861_:
{
return v___x_862_;
}
}
}
v___jp_714_:
{
lean_object* v___x_715_; lean_object* v___x_716_; 
v___x_715_ = lean_box(0);
v___x_716_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_716_, 0, v___x_715_);
return v___x_716_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___boxed(lean_object* v_type_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_, lean_object* v_a_872_){
_start:
{
lean_object* v_res_873_; 
v_res_873_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f(v_type_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_, v_a_870_, v_a_871_);
lean_dec(v_a_871_);
lean_dec_ref(v_a_870_);
lean_dec(v_a_869_);
lean_dec_ref(v_a_868_);
lean_dec(v_a_867_);
lean_dec_ref(v_a_866_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b1_874_, lean_object* v_msg_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_){
_start:
{
lean_object* v___x_883_; 
v___x_883_ = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3___redArg(v_msg_875_, v___y_878_, v___y_879_, v___y_880_, v___y_881_);
return v___x_883_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b1_884_, lean_object* v_msg_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_){
_start:
{
lean_object* v_res_893_; 
v_res_893_ = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3(v_00_u03b1_884_, v_msg_885_, v___y_886_, v___y_887_, v___y_888_, v___y_889_, v___y_890_, v___y_891_);
lean_dec(v___y_891_);
lean_dec_ref(v___y_890_);
lean_dec(v___y_889_);
lean_dec_ref(v___y_888_);
lean_dec(v___y_887_);
lean_dec_ref(v___y_886_);
return v_res_893_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4_spec__5___redArg(lean_object* v_x_894_, lean_object* v_x_895_, lean_object* v_x_896_, lean_object* v_x_897_){
_start:
{
lean_object* v_ks_898_; lean_object* v_vs_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_925_; 
v_ks_898_ = lean_ctor_get(v_x_894_, 0);
v_vs_899_ = lean_ctor_get(v_x_894_, 1);
v_isSharedCheck_925_ = !lean_is_exclusive(v_x_894_);
if (v_isSharedCheck_925_ == 0)
{
v___x_901_ = v_x_894_;
v_isShared_902_ = v_isSharedCheck_925_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_vs_899_);
lean_inc(v_ks_898_);
lean_dec(v_x_894_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_925_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
lean_object* v___x_903_; uint8_t v___x_904_; 
v___x_903_ = lean_array_get_size(v_ks_898_);
v___x_904_ = lean_nat_dec_lt(v_x_895_, v___x_903_);
if (v___x_904_ == 0)
{
lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_908_; 
lean_dec(v_x_895_);
v___x_905_ = lean_array_push(v_ks_898_, v_x_896_);
v___x_906_ = lean_array_push(v_vs_899_, v_x_897_);
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 1, v___x_906_);
lean_ctor_set(v___x_901_, 0, v___x_905_);
v___x_908_ = v___x_901_;
goto v_reusejp_907_;
}
else
{
lean_object* v_reuseFailAlloc_909_; 
v_reuseFailAlloc_909_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_909_, 0, v___x_905_);
lean_ctor_set(v_reuseFailAlloc_909_, 1, v___x_906_);
v___x_908_ = v_reuseFailAlloc_909_;
goto v_reusejp_907_;
}
v_reusejp_907_:
{
return v___x_908_;
}
}
else
{
lean_object* v_k_x27_910_; size_t v___x_911_; size_t v___x_912_; uint8_t v___x_913_; 
v_k_x27_910_ = lean_array_fget_borrowed(v_ks_898_, v_x_895_);
v___x_911_ = lean_ptr_addr(v_x_896_);
v___x_912_ = lean_ptr_addr(v_k_x27_910_);
v___x_913_ = lean_usize_dec_eq(v___x_911_, v___x_912_);
if (v___x_913_ == 0)
{
lean_object* v___x_915_; 
if (v_isShared_902_ == 0)
{
v___x_915_ = v___x_901_;
goto v_reusejp_914_;
}
else
{
lean_object* v_reuseFailAlloc_919_; 
v_reuseFailAlloc_919_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_919_, 0, v_ks_898_);
lean_ctor_set(v_reuseFailAlloc_919_, 1, v_vs_899_);
v___x_915_ = v_reuseFailAlloc_919_;
goto v_reusejp_914_;
}
v_reusejp_914_:
{
lean_object* v___x_916_; lean_object* v___x_917_; 
v___x_916_ = lean_unsigned_to_nat(1u);
v___x_917_ = lean_nat_add(v_x_895_, v___x_916_);
lean_dec(v_x_895_);
v_x_894_ = v___x_915_;
v_x_895_ = v___x_917_;
goto _start;
}
}
else
{
lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_923_; 
v___x_920_ = lean_array_fset(v_ks_898_, v_x_895_, v_x_896_);
v___x_921_ = lean_array_fset(v_vs_899_, v_x_895_, v_x_897_);
lean_dec(v_x_895_);
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 1, v___x_921_);
lean_ctor_set(v___x_901_, 0, v___x_920_);
v___x_923_ = v___x_901_;
goto v_reusejp_922_;
}
else
{
lean_object* v_reuseFailAlloc_924_; 
v_reuseFailAlloc_924_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_924_, 0, v___x_920_);
lean_ctor_set(v_reuseFailAlloc_924_, 1, v___x_921_);
v___x_923_ = v_reuseFailAlloc_924_;
goto v_reusejp_922_;
}
v_reusejp_922_:
{
return v___x_923_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4___redArg(lean_object* v_n_926_, lean_object* v_k_927_, lean_object* v_v_928_){
_start:
{
lean_object* v___x_929_; lean_object* v___x_930_; 
v___x_929_ = lean_unsigned_to_nat(0u);
v___x_930_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4_spec__5___redArg(v_n_926_, v___x_929_, v_k_927_, v_v_928_);
return v___x_930_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_931_; 
v___x_931_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_931_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(lean_object* v_x_932_, size_t v_x_933_, size_t v_x_934_, lean_object* v_x_935_, lean_object* v_x_936_){
_start:
{
if (lean_ptr_tag(v_x_932_) == 0)
{
lean_object* v_es_937_; size_t v___x_938_; size_t v___x_939_; lean_object* v_j_940_; lean_object* v___x_941_; uint8_t v___x_942_; 
v_es_937_ = lean_ctor_get(v_x_932_, 0);
v___x_938_ = ((size_t)31ULL);
v___x_939_ = lean_usize_land(v_x_933_, v___x_938_);
v_j_940_ = lean_usize_to_nat(v___x_939_);
v___x_941_ = lean_array_get_size(v_es_937_);
v___x_942_ = lean_nat_dec_lt(v_j_940_, v___x_941_);
if (v___x_942_ == 0)
{
lean_dec(v_j_940_);
lean_dec(v_x_936_);
lean_dec_ref(v_x_935_);
return v_x_932_;
}
else
{
lean_object* v___x_944_; uint8_t v_isShared_945_; uint8_t v_isSharedCheck_984_; 
lean_inc_ref(v_es_937_);
v_isSharedCheck_984_ = !lean_is_exclusive(v_x_932_);
if (v_isSharedCheck_984_ == 0)
{
lean_object* v_unused_985_; 
v_unused_985_ = lean_ctor_get(v_x_932_, 0);
lean_dec(v_unused_985_);
v___x_944_ = v_x_932_;
v_isShared_945_ = v_isSharedCheck_984_;
goto v_resetjp_943_;
}
else
{
lean_dec(v_x_932_);
v___x_944_ = lean_box(0);
v_isShared_945_ = v_isSharedCheck_984_;
goto v_resetjp_943_;
}
v_resetjp_943_:
{
lean_object* v_xs_946_; lean_object* v_v_947_; lean_object* v___x_948_; lean_object* v_xs_x27_949_; lean_object* v___y_951_; 
v_xs_946_ = lean_ensure_exclusive_array(v_es_937_);
v_v_947_ = lean_array_fget_borrowed(v_xs_946_, v_j_940_);
v___x_948_ = lean_box(0);
v_xs_x27_949_ = lean_array_fset_exclusive_no_dec(v_xs_946_, v_j_940_, v___x_948_);
switch(lean_obj_tag(v_v_947_))
{
case 0:
{
lean_object* v_key_956_; lean_object* v_val_957_; lean_object* v___x_959_; uint8_t v_isShared_960_; uint8_t v_isSharedCheck_969_; 
v_key_956_ = lean_ctor_get(v_v_947_, 0);
v_val_957_ = lean_ctor_get(v_v_947_, 1);
v_isSharedCheck_969_ = !lean_is_exclusive(v_v_947_);
if (v_isSharedCheck_969_ == 0)
{
v___x_959_ = v_v_947_;
v_isShared_960_ = v_isSharedCheck_969_;
goto v_resetjp_958_;
}
else
{
lean_inc(v_val_957_);
lean_inc(v_key_956_);
lean_dec(v_v_947_);
v___x_959_ = lean_box(0);
v_isShared_960_ = v_isSharedCheck_969_;
goto v_resetjp_958_;
}
v_resetjp_958_:
{
size_t v___x_961_; size_t v___x_962_; uint8_t v___x_963_; 
v___x_961_ = lean_ptr_addr(v_x_935_);
v___x_962_ = lean_ptr_addr(v_key_956_);
v___x_963_ = lean_usize_dec_eq(v___x_961_, v___x_962_);
if (v___x_963_ == 0)
{
lean_object* v___x_964_; lean_object* v___x_965_; 
lean_del_object(v___x_959_);
v___x_964_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_956_, v_val_957_, v_x_935_, v_x_936_);
v___x_965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_965_, 0, v___x_964_);
v___y_951_ = v___x_965_;
goto v___jp_950_;
}
else
{
lean_object* v___x_967_; 
lean_dec(v_val_957_);
lean_dec(v_key_956_);
if (v_isShared_960_ == 0)
{
lean_ctor_set(v___x_959_, 1, v_x_936_);
lean_ctor_set(v___x_959_, 0, v_x_935_);
v___x_967_ = v___x_959_;
goto v_reusejp_966_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v_x_935_);
lean_ctor_set(v_reuseFailAlloc_968_, 1, v_x_936_);
v___x_967_ = v_reuseFailAlloc_968_;
goto v_reusejp_966_;
}
v_reusejp_966_:
{
v___y_951_ = v___x_967_;
goto v___jp_950_;
}
}
}
}
case 1:
{
lean_object* v_node_970_; lean_object* v___x_972_; uint8_t v_isShared_973_; uint8_t v_isSharedCheck_982_; 
v_node_970_ = lean_ctor_get(v_v_947_, 0);
v_isSharedCheck_982_ = !lean_is_exclusive(v_v_947_);
if (v_isSharedCheck_982_ == 0)
{
v___x_972_ = v_v_947_;
v_isShared_973_ = v_isSharedCheck_982_;
goto v_resetjp_971_;
}
else
{
lean_inc(v_node_970_);
lean_dec(v_v_947_);
v___x_972_ = lean_box(0);
v_isShared_973_ = v_isSharedCheck_982_;
goto v_resetjp_971_;
}
v_resetjp_971_:
{
size_t v___x_974_; size_t v___x_975_; size_t v___x_976_; size_t v___x_977_; lean_object* v___x_978_; lean_object* v___x_980_; 
v___x_974_ = ((size_t)5ULL);
v___x_975_ = lean_usize_shift_right(v_x_933_, v___x_974_);
v___x_976_ = ((size_t)1ULL);
v___x_977_ = lean_usize_add(v_x_934_, v___x_976_);
v___x_978_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(v_node_970_, v___x_975_, v___x_977_, v_x_935_, v_x_936_);
if (v_isShared_973_ == 0)
{
lean_ctor_set(v___x_972_, 0, v___x_978_);
v___x_980_ = v___x_972_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_981_; 
v_reuseFailAlloc_981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_981_, 0, v___x_978_);
v___x_980_ = v_reuseFailAlloc_981_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
v___y_951_ = v___x_980_;
goto v___jp_950_;
}
}
}
case 2:
{
lean_object* v___x_983_; 
v___x_983_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_983_, 0, v_x_935_);
lean_ctor_set(v___x_983_, 1, v_x_936_);
v___y_951_ = v___x_983_;
goto v___jp_950_;
}
default: LEAN_UNREACHABLE();
}
v___jp_950_:
{
lean_object* v___x_952_; lean_object* v___x_954_; 
v___x_952_ = lean_array_fset(v_xs_x27_949_, v_j_940_, v___y_951_);
lean_dec(v_j_940_);
if (v_isShared_945_ == 0)
{
lean_ctor_set(v___x_944_, 0, v___x_952_);
v___x_954_ = v___x_944_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_955_; 
v_reuseFailAlloc_955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_955_, 0, v___x_952_);
v___x_954_ = v_reuseFailAlloc_955_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
return v___x_954_;
}
}
}
}
}
else
{
lean_object* v_ks_986_; lean_object* v_vs_987_; lean_object* v___x_989_; uint8_t v_isShared_990_; uint8_t v_isSharedCheck_1005_; 
v_ks_986_ = lean_ctor_get(v_x_932_, 0);
v_vs_987_ = lean_ctor_get(v_x_932_, 1);
v_isSharedCheck_1005_ = !lean_is_exclusive(v_x_932_);
if (v_isSharedCheck_1005_ == 0)
{
v___x_989_ = v_x_932_;
v_isShared_990_ = v_isSharedCheck_1005_;
goto v_resetjp_988_;
}
else
{
lean_inc(v_vs_987_);
lean_inc(v_ks_986_);
lean_dec(v_x_932_);
v___x_989_ = lean_box(0);
v_isShared_990_ = v_isSharedCheck_1005_;
goto v_resetjp_988_;
}
v_resetjp_988_:
{
lean_object* v___x_992_; 
if (v_isShared_990_ == 0)
{
v___x_992_ = v___x_989_;
goto v_reusejp_991_;
}
else
{
lean_object* v_reuseFailAlloc_1004_; 
v_reuseFailAlloc_1004_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1004_, 0, v_ks_986_);
lean_ctor_set(v_reuseFailAlloc_1004_, 1, v_vs_987_);
v___x_992_ = v_reuseFailAlloc_1004_;
goto v_reusejp_991_;
}
v_reusejp_991_:
{
lean_object* v_newNode_993_; size_t v___x_994_; uint8_t v___x_995_; 
v_newNode_993_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4___redArg(v___x_992_, v_x_935_, v_x_936_);
v___x_994_ = ((size_t)7ULL);
v___x_995_ = lean_usize_dec_le(v___x_994_, v_x_934_);
if (v___x_995_ == 0)
{
lean_object* v___x_996_; lean_object* v___x_997_; uint8_t v___x_998_; 
v___x_996_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_993_);
v___x_997_ = lean_unsigned_to_nat(4u);
v___x_998_ = lean_nat_dec_lt(v___x_996_, v___x_997_);
lean_dec(v___x_996_);
if (v___x_998_ == 0)
{
lean_object* v_ks_999_; lean_object* v_vs_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; 
v_ks_999_ = lean_ctor_get(v_newNode_993_, 0);
lean_inc_ref(v_ks_999_);
v_vs_1000_ = lean_ctor_get(v_newNode_993_, 1);
lean_inc_ref(v_vs_1000_);
lean_dec_ref(v_newNode_993_);
v___x_1001_ = lean_unsigned_to_nat(0u);
v___x_1002_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg___closed__0);
v___x_1003_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___redArg(v_x_934_, v_ks_999_, v_vs_1000_, v___x_1001_, v___x_1002_);
lean_dec_ref(v_vs_1000_);
lean_dec_ref(v_ks_999_);
return v___x_1003_;
}
else
{
return v_newNode_993_;
}
}
else
{
return v_newNode_993_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___redArg(size_t v_depth_1006_, lean_object* v_keys_1007_, lean_object* v_vals_1008_, lean_object* v_i_1009_, lean_object* v_entries_1010_){
_start:
{
lean_object* v___x_1011_; uint8_t v___x_1012_; 
v___x_1011_ = lean_array_get_size(v_keys_1007_);
v___x_1012_ = lean_nat_dec_lt(v_i_1009_, v___x_1011_);
if (v___x_1012_ == 0)
{
lean_dec(v_i_1009_);
return v_entries_1010_;
}
else
{
lean_object* v_k_1013_; lean_object* v_v_1014_; size_t v___x_1015_; size_t v___x_1016_; size_t v___x_1017_; uint64_t v___x_1018_; size_t v_h_1019_; size_t v___x_1020_; lean_object* v___x_1021_; size_t v___x_1022_; size_t v___x_1023_; size_t v___x_1024_; size_t v_h_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
v_k_1013_ = lean_array_fget_borrowed(v_keys_1007_, v_i_1009_);
v_v_1014_ = lean_array_fget_borrowed(v_vals_1008_, v_i_1009_);
v___x_1015_ = lean_ptr_addr(v_k_1013_);
v___x_1016_ = ((size_t)3ULL);
v___x_1017_ = lean_usize_shift_right(v___x_1015_, v___x_1016_);
v___x_1018_ = lean_usize_to_uint64(v___x_1017_);
v_h_1019_ = lean_uint64_to_usize(v___x_1018_);
v___x_1020_ = ((size_t)5ULL);
v___x_1021_ = lean_unsigned_to_nat(1u);
v___x_1022_ = ((size_t)1ULL);
v___x_1023_ = lean_usize_sub(v_depth_1006_, v___x_1022_);
v___x_1024_ = lean_usize_mul(v___x_1020_, v___x_1023_);
v_h_1025_ = lean_usize_shift_right(v_h_1019_, v___x_1024_);
v___x_1026_ = lean_nat_add(v_i_1009_, v___x_1021_);
lean_dec(v_i_1009_);
lean_inc(v_v_1014_);
lean_inc(v_k_1013_);
v___x_1027_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(v_entries_1010_, v_h_1025_, v_depth_1006_, v_k_1013_, v_v_1014_);
v_i_1009_ = v___x_1026_;
v_entries_1010_ = v___x_1027_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_1029_, lean_object* v_keys_1030_, lean_object* v_vals_1031_, lean_object* v_i_1032_, lean_object* v_entries_1033_){
_start:
{
size_t v_depth_boxed_1034_; lean_object* v_res_1035_; 
v_depth_boxed_1034_ = lean_unbox_usize(v_depth_1029_);
lean_dec(v_depth_1029_);
v_res_1035_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___redArg(v_depth_boxed_1034_, v_keys_1030_, v_vals_1031_, v_i_1032_, v_entries_1033_);
lean_dec_ref(v_vals_1031_);
lean_dec_ref(v_keys_1030_);
return v_res_1035_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg___boxed(lean_object* v_x_1036_, lean_object* v_x_1037_, lean_object* v_x_1038_, lean_object* v_x_1039_, lean_object* v_x_1040_){
_start:
{
size_t v_x_1606__boxed_1041_; size_t v_x_1607__boxed_1042_; lean_object* v_res_1043_; 
v_x_1606__boxed_1041_ = lean_unbox_usize(v_x_1037_);
lean_dec(v_x_1037_);
v_x_1607__boxed_1042_ = lean_unbox_usize(v_x_1038_);
lean_dec(v_x_1038_);
v_res_1043_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(v_x_1036_, v_x_1606__boxed_1041_, v_x_1607__boxed_1042_, v_x_1039_, v_x_1040_);
return v_res_1043_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1___redArg(lean_object* v_x_1044_, lean_object* v_x_1045_, lean_object* v_x_1046_){
_start:
{
size_t v___x_1047_; size_t v___x_1048_; size_t v___x_1049_; uint64_t v___x_1050_; size_t v___x_1051_; size_t v___x_1052_; lean_object* v___x_1053_; 
v___x_1047_ = lean_ptr_addr(v_x_1045_);
v___x_1048_ = ((size_t)3ULL);
v___x_1049_ = lean_usize_shift_right(v___x_1047_, v___x_1048_);
v___x_1050_ = lean_usize_to_uint64(v___x_1049_);
v___x_1051_ = lean_uint64_to_usize(v___x_1050_);
v___x_1052_ = ((size_t)1ULL);
v___x_1053_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(v_x_1044_, v___x_1051_, v___x_1052_, v_x_1045_, v_x_1046_);
return v___x_1053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classifyModule_x3f___lam__0(lean_object* v_type_1054_, lean_object* v_a_1055_, lean_object* v_s_1056_){
_start:
{
lean_object* v_exp_1057_; lean_object* v_rings_1058_; lean_object* v_semirings_1059_; lean_object* v_ncRings_1060_; lean_object* v_ncSemirings_1061_; lean_object* v_typeClassify_1062_; lean_object* v_orders_1063_; lean_object* v_typeOrderClassify_1064_; lean_object* v_modules_1065_; lean_object* v_typeModuleClassify_1066_; lean_object* v___x_1068_; uint8_t v_isShared_1069_; uint8_t v_isSharedCheck_1074_; 
v_exp_1057_ = lean_ctor_get(v_s_1056_, 0);
v_rings_1058_ = lean_ctor_get(v_s_1056_, 1);
v_semirings_1059_ = lean_ctor_get(v_s_1056_, 2);
v_ncRings_1060_ = lean_ctor_get(v_s_1056_, 3);
v_ncSemirings_1061_ = lean_ctor_get(v_s_1056_, 4);
v_typeClassify_1062_ = lean_ctor_get(v_s_1056_, 5);
v_orders_1063_ = lean_ctor_get(v_s_1056_, 6);
v_typeOrderClassify_1064_ = lean_ctor_get(v_s_1056_, 7);
v_modules_1065_ = lean_ctor_get(v_s_1056_, 8);
v_typeModuleClassify_1066_ = lean_ctor_get(v_s_1056_, 9);
v_isSharedCheck_1074_ = !lean_is_exclusive(v_s_1056_);
if (v_isSharedCheck_1074_ == 0)
{
v___x_1068_ = v_s_1056_;
v_isShared_1069_ = v_isSharedCheck_1074_;
goto v_resetjp_1067_;
}
else
{
lean_inc(v_typeModuleClassify_1066_);
lean_inc(v_modules_1065_);
lean_inc(v_typeOrderClassify_1064_);
lean_inc(v_orders_1063_);
lean_inc(v_typeClassify_1062_);
lean_inc(v_ncSemirings_1061_);
lean_inc(v_ncRings_1060_);
lean_inc(v_semirings_1059_);
lean_inc(v_rings_1058_);
lean_inc(v_exp_1057_);
lean_dec(v_s_1056_);
v___x_1068_ = lean_box(0);
v_isShared_1069_ = v_isSharedCheck_1074_;
goto v_resetjp_1067_;
}
v_resetjp_1067_:
{
lean_object* v___x_1070_; lean_object* v___x_1072_; 
v___x_1070_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1___redArg(v_typeModuleClassify_1066_, v_type_1054_, v_a_1055_);
if (v_isShared_1069_ == 0)
{
lean_ctor_set(v___x_1068_, 9, v___x_1070_);
v___x_1072_ = v___x_1068_;
goto v_reusejp_1071_;
}
else
{
lean_object* v_reuseFailAlloc_1073_; 
v_reuseFailAlloc_1073_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1073_, 0, v_exp_1057_);
lean_ctor_set(v_reuseFailAlloc_1073_, 1, v_rings_1058_);
lean_ctor_set(v_reuseFailAlloc_1073_, 2, v_semirings_1059_);
lean_ctor_set(v_reuseFailAlloc_1073_, 3, v_ncRings_1060_);
lean_ctor_set(v_reuseFailAlloc_1073_, 4, v_ncSemirings_1061_);
lean_ctor_set(v_reuseFailAlloc_1073_, 5, v_typeClassify_1062_);
lean_ctor_set(v_reuseFailAlloc_1073_, 6, v_orders_1063_);
lean_ctor_set(v_reuseFailAlloc_1073_, 7, v_typeOrderClassify_1064_);
lean_ctor_set(v_reuseFailAlloc_1073_, 8, v_modules_1065_);
lean_ctor_set(v_reuseFailAlloc_1073_, 9, v___x_1070_);
v___x_1072_ = v_reuseFailAlloc_1073_;
goto v_reusejp_1071_;
}
v_reusejp_1071_:
{
return v___x_1072_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1075_, lean_object* v_vals_1076_, lean_object* v_k_1077_, lean_object* v_miss_1078_, size_t v_i_1079_){
_start:
{
size_t v___x_1080_; uint8_t v___x_1081_; 
v___x_1080_ = lean_array_size(v_keys_1075_);
v___x_1081_ = lean_usize_dec_lt(v_i_1079_, v___x_1080_);
if (v___x_1081_ == 0)
{
lean_inc(v_miss_1078_);
return v_miss_1078_;
}
else
{
lean_object* v_key_1082_; size_t v___x_1083_; size_t v___x_1084_; uint8_t v___x_1085_; 
v_key_1082_ = lean_array_uget_borrowed(v_keys_1075_, v_i_1079_);
v___x_1083_ = lean_ptr_addr(v_k_1077_);
v___x_1084_ = lean_ptr_addr(v_key_1082_);
v___x_1085_ = lean_usize_dec_eq(v___x_1083_, v___x_1084_);
if (v___x_1085_ == 0)
{
size_t v___x_1086_; size_t v___x_1087_; 
v___x_1086_ = ((size_t)1ULL);
v___x_1087_ = lean_usize_add(v_i_1079_, v___x_1086_);
v_i_1079_ = v___x_1087_;
goto _start;
}
else
{
lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1089_ = lean_array_uget_borrowed(v_vals_1076_, v_i_1079_);
lean_inc(v___x_1089_);
v___x_1090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1090_, 0, v___x_1089_);
return v___x_1090_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1091_, lean_object* v_vals_1092_, lean_object* v_k_1093_, lean_object* v_miss_1094_, lean_object* v_i_1095_){
_start:
{
size_t v_i_boxed_1096_; lean_object* v_res_1097_; 
v_i_boxed_1096_ = lean_unbox_usize(v_i_1095_);
lean_dec(v_i_1095_);
v_res_1097_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1091_, v_vals_1092_, v_k_1093_, v_miss_1094_, v_i_boxed_1096_);
lean_dec(v_miss_1094_);
lean_dec_ref(v_k_1093_);
lean_dec_ref(v_vals_1092_);
lean_dec_ref(v_keys_1091_);
return v_res_1097_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg(lean_object* v_x_1098_, size_t v_x_1099_, lean_object* v_x_1100_){
_start:
{
if (lean_ptr_tag(v_x_1098_) == 0)
{
lean_object* v_es_1101_; lean_object* v___x_1102_; size_t v___x_1103_; size_t v___x_1104_; lean_object* v_j_1105_; lean_object* v___x_1106_; 
v_es_1101_ = lean_ctor_get(v_x_1098_, 0);
v___x_1102_ = lean_box(2);
v___x_1103_ = ((size_t)31ULL);
v___x_1104_ = lean_usize_land(v_x_1099_, v___x_1103_);
v_j_1105_ = lean_usize_to_nat(v___x_1104_);
v___x_1106_ = lean_array_get_borrowed(v___x_1102_, v_es_1101_, v_j_1105_);
lean_dec(v_j_1105_);
switch(lean_obj_tag(v___x_1106_))
{
case 0:
{
lean_object* v_key_1107_; lean_object* v_val_1108_; size_t v___x_1109_; size_t v___x_1110_; uint8_t v___x_1111_; 
v_key_1107_ = lean_ctor_get(v___x_1106_, 0);
v_val_1108_ = lean_ctor_get(v___x_1106_, 1);
v___x_1109_ = lean_ptr_addr(v_x_1100_);
v___x_1110_ = lean_ptr_addr(v_key_1107_);
v___x_1111_ = lean_usize_dec_eq(v___x_1109_, v___x_1110_);
if (v___x_1111_ == 0)
{
lean_object* v___x_1112_; 
v___x_1112_ = lean_box(0);
return v___x_1112_;
}
else
{
lean_object* v___x_1113_; 
lean_inc(v_val_1108_);
v___x_1113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1113_, 0, v_val_1108_);
return v___x_1113_;
}
}
case 1:
{
lean_object* v_node_1114_; size_t v___x_1115_; size_t v___x_1116_; 
v_node_1114_ = lean_ctor_get(v___x_1106_, 0);
v___x_1115_ = ((size_t)5ULL);
v___x_1116_ = lean_usize_shift_right(v_x_1099_, v___x_1115_);
v_x_1098_ = v_node_1114_;
v_x_1099_ = v___x_1116_;
goto _start;
}
case 2:
{
lean_object* v___x_1118_; 
v___x_1118_ = lean_box(0);
return v___x_1118_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1119_; lean_object* v_vs_1120_; lean_object* v___x_1121_; size_t v_i_1122_; lean_object* v___x_1123_; 
v_ks_1119_ = lean_ctor_get(v_x_1098_, 0);
v_vs_1120_ = lean_ctor_get(v_x_1098_, 1);
v___x_1121_ = lean_box(0);
v_i_1122_ = ((size_t)0ULL);
v___x_1123_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg(v_ks_1119_, v_vs_1120_, v_x_1100_, v___x_1121_, v_i_1122_);
return v___x_1123_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_1124_, lean_object* v_x_1125_, lean_object* v_x_1126_){
_start:
{
size_t v_x_1825__boxed_1127_; lean_object* v_res_1128_; 
v_x_1825__boxed_1127_ = lean_unbox_usize(v_x_1125_);
lean_dec(v_x_1125_);
v_res_1128_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg(v_x_1124_, v_x_1825__boxed_1127_, v_x_1126_);
lean_dec_ref(v_x_1126_);
lean_dec_ref(v_x_1124_);
return v_res_1128_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg(lean_object* v_x_1129_, lean_object* v_x_1130_){
_start:
{
size_t v___x_1131_; size_t v___x_1132_; size_t v___x_1133_; uint64_t v___x_1134_; size_t v___x_1135_; lean_object* v___x_1136_; 
v___x_1131_ = lean_ptr_addr(v_x_1130_);
v___x_1132_ = ((size_t)3ULL);
v___x_1133_ = lean_usize_shift_right(v___x_1131_, v___x_1132_);
v___x_1134_ = lean_usize_to_uint64(v___x_1133_);
v___x_1135_ = lean_uint64_to_usize(v___x_1134_);
v___x_1136_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg(v_x_1129_, v___x_1135_, v_x_1130_);
return v___x_1136_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg___boxed(lean_object* v_x_1137_, lean_object* v_x_1138_){
_start:
{
lean_object* v_res_1139_; 
v_res_1139_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg(v_x_1137_, v_x_1138_);
lean_dec_ref(v_x_1138_);
lean_dec_ref(v_x_1137_);
return v_res_1139_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classifyModule_x3f(lean_object* v_type_1140_, lean_object* v_a_1141_, lean_object* v_a_1142_, lean_object* v_a_1143_, lean_object* v_a_1144_, lean_object* v_a_1145_, lean_object* v_a_1146_){
_start:
{
lean_object* v___x_1148_; 
v___x_1148_ = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_1142_, v_a_1145_);
if (lean_ptr_tag(v___x_1148_) == 0)
{
lean_object* v_a_1149_; lean_object* v___x_1151_; uint8_t v_isShared_1152_; uint8_t v_isSharedCheck_1180_; 
v_a_1149_ = lean_ctor_get(v___x_1148_, 0);
v_isSharedCheck_1180_ = !lean_is_exclusive(v___x_1148_);
if (v_isSharedCheck_1180_ == 0)
{
v___x_1151_ = v___x_1148_;
v_isShared_1152_ = v_isSharedCheck_1180_;
goto v_resetjp_1150_;
}
else
{
lean_inc(v_a_1149_);
lean_dec(v___x_1148_);
v___x_1151_ = lean_box(0);
v_isShared_1152_ = v_isSharedCheck_1180_;
goto v_resetjp_1150_;
}
v_resetjp_1150_:
{
lean_object* v_typeModuleClassify_1153_; lean_object* v___x_1154_; 
v_typeModuleClassify_1153_ = lean_ctor_get(v_a_1149_, 9);
lean_inc_ref(v_typeModuleClassify_1153_);
lean_dec(v_a_1149_);
v___x_1154_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg(v_typeModuleClassify_1153_, v_type_1140_);
lean_dec_ref(v_typeModuleClassify_1153_);
if (lean_obj_tag(v___x_1154_) == 1)
{
lean_object* v_val_1155_; lean_object* v___x_1157_; 
lean_dec_ref(v_type_1140_);
v_val_1155_ = lean_ctor_get(v___x_1154_, 0);
lean_inc(v_val_1155_);
lean_dec_ref_known(v___x_1154_, 1);
if (v_isShared_1152_ == 0)
{
lean_ctor_set(v___x_1151_, 0, v_val_1155_);
v___x_1157_ = v___x_1151_;
goto v_reusejp_1156_;
}
else
{
lean_object* v_reuseFailAlloc_1158_; 
v_reuseFailAlloc_1158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1158_, 0, v_val_1155_);
v___x_1157_ = v_reuseFailAlloc_1158_;
goto v_reusejp_1156_;
}
v_reusejp_1156_:
{
return v___x_1157_;
}
}
else
{
lean_object* v___x_1159_; 
lean_dec(v___x_1154_);
lean_del_object(v___x_1151_);
lean_inc_ref(v_type_1140_);
v___x_1159_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f(v_type_1140_, v_a_1141_, v_a_1142_, v_a_1143_, v_a_1144_, v_a_1145_, v_a_1146_);
if (lean_ptr_tag(v___x_1159_) == 0)
{
lean_object* v_a_1160_; lean_object* v___f_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; 
v_a_1160_ = lean_ctor_get(v___x_1159_, 0);
lean_inc_n(v_a_1160_, 2);
lean_dec_ref_known(v___x_1159_, 1);
v___f_1161_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_classifyModule_x3f___lam__0), 3, 2);
lean_closure_set(v___f_1161_, 0, v_type_1140_);
lean_closure_set(v___f_1161_, 1, v_a_1160_);
v___x_1162_ = l_Lean_Meta_Sym_Arith_arithExt;
v___x_1163_ = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_1162_, v___f_1161_, v_a_1142_);
if (lean_ptr_tag(v___x_1163_) == 0)
{
lean_object* v___x_1165_; uint8_t v_isShared_1166_; uint8_t v_isSharedCheck_1170_; 
v_isSharedCheck_1170_ = !lean_is_exclusive(v___x_1163_);
if (v_isSharedCheck_1170_ == 0)
{
lean_object* v_unused_1171_; 
v_unused_1171_ = lean_ctor_get(v___x_1163_, 0);
lean_dec(v_unused_1171_);
v___x_1165_ = v___x_1163_;
v_isShared_1166_ = v_isSharedCheck_1170_;
goto v_resetjp_1164_;
}
else
{
lean_dec(v___x_1163_);
v___x_1165_ = lean_box(0);
v_isShared_1166_ = v_isSharedCheck_1170_;
goto v_resetjp_1164_;
}
v_resetjp_1164_:
{
lean_object* v___x_1168_; 
if (v_isShared_1166_ == 0)
{
lean_ctor_set(v___x_1165_, 0, v_a_1160_);
v___x_1168_ = v___x_1165_;
goto v_reusejp_1167_;
}
else
{
lean_object* v_reuseFailAlloc_1169_; 
v_reuseFailAlloc_1169_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1169_, 0, v_a_1160_);
v___x_1168_ = v_reuseFailAlloc_1169_;
goto v_reusejp_1167_;
}
v_reusejp_1167_:
{
return v___x_1168_;
}
}
}
else
{
lean_object* v_a_1172_; lean_object* v___x_1174_; uint8_t v_isShared_1175_; uint8_t v_isSharedCheck_1179_; 
lean_dec(v_a_1160_);
v_a_1172_ = lean_ctor_get(v___x_1163_, 0);
v_isSharedCheck_1179_ = !lean_is_exclusive(v___x_1163_);
if (v_isSharedCheck_1179_ == 0)
{
v___x_1174_ = v___x_1163_;
v_isShared_1175_ = v_isSharedCheck_1179_;
goto v_resetjp_1173_;
}
else
{
lean_inc(v_a_1172_);
lean_dec(v___x_1163_);
v___x_1174_ = lean_box(0);
v_isShared_1175_ = v_isSharedCheck_1179_;
goto v_resetjp_1173_;
}
v_resetjp_1173_:
{
lean_object* v___x_1177_; 
if (v_isShared_1175_ == 0)
{
v___x_1177_ = v___x_1174_;
goto v_reusejp_1176_;
}
else
{
lean_object* v_reuseFailAlloc_1178_; 
v_reuseFailAlloc_1178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1178_, 0, v_a_1172_);
v___x_1177_ = v_reuseFailAlloc_1178_;
goto v_reusejp_1176_;
}
v_reusejp_1176_:
{
return v___x_1177_;
}
}
}
}
else
{
lean_dec_ref(v_type_1140_);
return v___x_1159_;
}
}
}
}
else
{
lean_object* v_a_1181_; lean_object* v___x_1183_; uint8_t v_isShared_1184_; uint8_t v_isSharedCheck_1188_; 
lean_dec_ref(v_type_1140_);
v_a_1181_ = lean_ctor_get(v___x_1148_, 0);
v_isSharedCheck_1188_ = !lean_is_exclusive(v___x_1148_);
if (v_isSharedCheck_1188_ == 0)
{
v___x_1183_ = v___x_1148_;
v_isShared_1184_ = v_isSharedCheck_1188_;
goto v_resetjp_1182_;
}
else
{
lean_inc(v_a_1181_);
lean_dec(v___x_1148_);
v___x_1183_ = lean_box(0);
v_isShared_1184_ = v_isSharedCheck_1188_;
goto v_resetjp_1182_;
}
v_resetjp_1182_:
{
lean_object* v___x_1186_; 
if (v_isShared_1184_ == 0)
{
v___x_1186_ = v___x_1183_;
goto v_reusejp_1185_;
}
else
{
lean_object* v_reuseFailAlloc_1187_; 
v_reuseFailAlloc_1187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1187_, 0, v_a_1181_);
v___x_1186_ = v_reuseFailAlloc_1187_;
goto v_reusejp_1185_;
}
v_reusejp_1185_:
{
return v___x_1186_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classifyModule_x3f___boxed(lean_object* v_type_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_){
_start:
{
lean_object* v_res_1197_; 
v_res_1197_ = l_Lean_Meta_Sym_Arith_classifyModule_x3f(v_type_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_);
lean_dec(v_a_1195_);
lean_dec_ref(v_a_1194_);
lean_dec(v_a_1193_);
lean_dec_ref(v_a_1192_);
lean_dec(v_a_1191_);
lean_dec_ref(v_a_1190_);
return v_res_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0(lean_object* v_00_u03b2_1198_, lean_object* v_x_1199_, lean_object* v_x_1200_){
_start:
{
lean_object* v___x_1201_; 
v___x_1201_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg(v_x_1199_, v_x_1200_);
return v___x_1201_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___boxed(lean_object* v_00_u03b2_1202_, lean_object* v_x_1203_, lean_object* v_x_1204_){
_start:
{
lean_object* v_res_1205_; 
v_res_1205_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0(v_00_u03b2_1202_, v_x_1203_, v_x_1204_);
lean_dec_ref(v_x_1204_);
lean_dec_ref(v_x_1203_);
return v_res_1205_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1(lean_object* v_00_u03b2_1206_, lean_object* v_x_1207_, lean_object* v_x_1208_, lean_object* v_x_1209_){
_start:
{
lean_object* v___x_1210_; 
v___x_1210_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1___redArg(v_x_1207_, v_x_1208_, v_x_1209_);
return v___x_1210_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0(lean_object* v_00_u03b2_1211_, lean_object* v_x_1212_, size_t v_x_1213_, lean_object* v_x_1214_){
_start:
{
lean_object* v___x_1215_; 
v___x_1215_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg(v_x_1212_, v_x_1213_, v_x_1214_);
return v___x_1215_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1216_, lean_object* v_x_1217_, lean_object* v_x_1218_, lean_object* v_x_1219_){
_start:
{
size_t v_x_1995__boxed_1220_; lean_object* v_res_1221_; 
v_x_1995__boxed_1220_ = lean_unbox_usize(v_x_1218_);
lean_dec(v_x_1218_);
v_res_1221_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0(v_00_u03b2_1216_, v_x_1217_, v_x_1995__boxed_1220_, v_x_1219_);
lean_dec_ref(v_x_1219_);
lean_dec_ref(v_x_1217_);
return v_res_1221_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2(lean_object* v_00_u03b2_1222_, lean_object* v_x_1223_, size_t v_x_1224_, size_t v_x_1225_, lean_object* v_x_1226_, lean_object* v_x_1227_){
_start:
{
lean_object* v___x_1228_; 
v___x_1228_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(v_x_1223_, v_x_1224_, v_x_1225_, v_x_1226_, v_x_1227_);
return v___x_1228_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1229_, lean_object* v_x_1230_, lean_object* v_x_1231_, lean_object* v_x_1232_, lean_object* v_x_1233_, lean_object* v_x_1234_){
_start:
{
size_t v_x_2006__boxed_1235_; size_t v_x_2007__boxed_1236_; lean_object* v_res_1237_; 
v_x_2006__boxed_1235_ = lean_unbox_usize(v_x_1231_);
lean_dec(v_x_1231_);
v_x_2007__boxed_1236_ = lean_unbox_usize(v_x_1232_);
lean_dec(v_x_1232_);
v_res_1237_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2(v_00_u03b2_1229_, v_x_1230_, v_x_2006__boxed_1235_, v_x_2007__boxed_1236_, v_x_1233_, v_x_1234_);
return v_res_1237_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1238_, lean_object* v_keys_1239_, lean_object* v_vals_1240_, lean_object* v_heq_1241_, lean_object* v_k_1242_, lean_object* v_miss_1243_, size_t v_i_1244_){
_start:
{
lean_object* v___x_1245_; 
v___x_1245_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1239_, v_vals_1240_, v_k_1242_, v_miss_1243_, v_i_1244_);
return v___x_1245_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1246_, lean_object* v_keys_1247_, lean_object* v_vals_1248_, lean_object* v_heq_1249_, lean_object* v_k_1250_, lean_object* v_miss_1251_, lean_object* v_i_1252_){
_start:
{
size_t v_i_boxed_1253_; lean_object* v_res_1254_; 
v_i_boxed_1253_ = lean_unbox_usize(v_i_1252_);
lean_dec(v_i_1252_);
v_res_1254_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1(v_00_u03b2_1246_, v_keys_1247_, v_vals_1248_, v_heq_1249_, v_k_1250_, v_miss_1251_, v_i_boxed_1253_);
lean_dec(v_miss_1251_);
lean_dec_ref(v_k_1250_);
lean_dec_ref(v_vals_1248_);
lean_dec_ref(v_keys_1247_);
return v_res_1254_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1255_, lean_object* v_n_1256_, lean_object* v_k_1257_, lean_object* v_v_1258_){
_start:
{
lean_object* v___x_1259_; 
v___x_1259_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4___redArg(v_n_1256_, v_k_1257_, v_v_1258_);
return v___x_1259_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_1260_, size_t v_depth_1261_, lean_object* v_keys_1262_, lean_object* v_vals_1263_, lean_object* v_heq_1264_, lean_object* v_i_1265_, lean_object* v_entries_1266_){
_start:
{
lean_object* v___x_1267_; 
v___x_1267_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___redArg(v_depth_1261_, v_keys_1262_, v_vals_1263_, v_i_1265_, v_entries_1266_);
return v___x_1267_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1268_, lean_object* v_depth_1269_, lean_object* v_keys_1270_, lean_object* v_vals_1271_, lean_object* v_heq_1272_, lean_object* v_i_1273_, lean_object* v_entries_1274_){
_start:
{
size_t v_depth_boxed_1275_; lean_object* v_res_1276_; 
v_depth_boxed_1275_ = lean_unbox_usize(v_depth_1269_);
lean_dec(v_depth_1269_);
v_res_1276_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5(v_00_u03b2_1268_, v_depth_boxed_1275_, v_keys_1270_, v_vals_1271_, v_heq_1272_, v_i_1273_, v_entries_1274_);
lean_dec_ref(v_vals_1271_);
lean_dec_ref(v_keys_1270_);
return v_res_1276_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_1277_, lean_object* v_x_1278_, lean_object* v_x_1279_, lean_object* v_x_1280_, lean_object* v_x_1281_){
_start:
{
lean_object* v___x_1282_; 
v___x_1282_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4_spec__5___redArg(v_x_1278_, v_x_1279_, v_x_1280_, v_x_1281_);
return v___x_1282_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength(lean_object* v_x_1283_){
_start:
{
if (!lean_is_scalar(v_x_1283_))
{
lean_object* v_p_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; 
v_p_1285_ = lean_ctor_get(v_x_1283_, 2);
v___x_1286_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength(v_p_1285_);
v___x_1287_ = lean_unsigned_to_nat(1u);
v___x_1288_ = lean_nat_add(v___x_1286_, v___x_1287_);
lean_dec(v___x_1286_);
return v___x_1288_;
}
else
{
lean_object* v___x_1284_; 
v___x_1284_ = lean_unsigned_to_nat(0u);
return v___x_1284_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength___boxed(lean_object* v_x_1289_){
_start:
{
lean_object* v_res_1290_; 
v_res_1290_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength(v_x_1289_);
lean_dec(v_x_1289_);
return v_res_1290_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults(lean_object* v_e_1299_, lean_object* v_e_u2081_1300_, lean_object* v_r_u2081_1301_, lean_object* v_r_u2082_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_){
_start:
{
if (lean_ptr_tag(v_r_u2081_1301_) == 0)
{
lean_dec_ref(v_e_u2081_1300_);
lean_dec_ref(v_e_1299_);
if (lean_ptr_tag(v_r_u2082_1302_) == 0)
{
uint8_t v_contextDependent_1310_; uint8_t v_done_1311_; uint8_t v_contextDependent_1312_; lean_object* v___x_1314_; uint8_t v_isShared_1315_; uint8_t v_isSharedCheck_1322_; 
v_contextDependent_1310_ = lean_ctor_get_uint8(v_r_u2081_1301_, 1);
lean_dec_ref_known(v_r_u2081_1301_, 0);
v_done_1311_ = lean_ctor_get_uint8(v_r_u2082_1302_, 0);
v_contextDependent_1312_ = lean_ctor_get_uint8(v_r_u2082_1302_, 1);
v_isSharedCheck_1322_ = !lean_is_exclusive(v_r_u2082_1302_);
if (v_isSharedCheck_1322_ == 0)
{
v___x_1314_ = v_r_u2082_1302_;
v_isShared_1315_ = v_isSharedCheck_1322_;
goto v_resetjp_1313_;
}
else
{
lean_dec(v_r_u2082_1302_);
v___x_1314_ = lean_box(0);
v_isShared_1315_ = v_isSharedCheck_1322_;
goto v_resetjp_1313_;
}
v_resetjp_1313_:
{
uint8_t v___y_1317_; 
if (v_contextDependent_1310_ == 0)
{
v___y_1317_ = v_contextDependent_1312_;
goto v___jp_1316_;
}
else
{
v___y_1317_ = v_contextDependent_1310_;
goto v___jp_1316_;
}
v___jp_1316_:
{
lean_object* v___x_1319_; 
if (v_isShared_1315_ == 0)
{
v___x_1319_ = v___x_1314_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1321_; 
v_reuseFailAlloc_1321_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v_reuseFailAlloc_1321_, 0, v_done_1311_);
v___x_1319_ = v_reuseFailAlloc_1321_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
lean_object* v___x_1320_; 
lean_ctor_set_uint8(v___x_1319_, 1, v___y_1317_);
v___x_1320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1320_, 0, v___x_1319_);
return v___x_1320_;
}
}
}
}
else
{
uint8_t v_contextDependent_1323_; lean_object* v_e_x27_1324_; lean_object* v_proof_1325_; uint8_t v_done_1326_; uint8_t v_contextDependent_1327_; lean_object* v___x_1329_; uint8_t v_isShared_1330_; uint8_t v_isSharedCheck_1337_; 
v_contextDependent_1323_ = lean_ctor_get_uint8(v_r_u2081_1301_, 1);
lean_dec_ref_known(v_r_u2081_1301_, 0);
v_e_x27_1324_ = lean_ctor_get(v_r_u2082_1302_, 0);
v_proof_1325_ = lean_ctor_get(v_r_u2082_1302_, 1);
v_done_1326_ = lean_ctor_get_uint8(v_r_u2082_1302_, sizeof(void*)*2);
v_contextDependent_1327_ = lean_ctor_get_uint8(v_r_u2082_1302_, sizeof(void*)*2 + 1);
v_isSharedCheck_1337_ = !lean_is_exclusive(v_r_u2082_1302_);
if (v_isSharedCheck_1337_ == 0)
{
v___x_1329_ = v_r_u2082_1302_;
v_isShared_1330_ = v_isSharedCheck_1337_;
goto v_resetjp_1328_;
}
else
{
lean_inc(v_proof_1325_);
lean_inc(v_e_x27_1324_);
lean_dec(v_r_u2082_1302_);
v___x_1329_ = lean_box(0);
v_isShared_1330_ = v_isSharedCheck_1337_;
goto v_resetjp_1328_;
}
v_resetjp_1328_:
{
uint8_t v___y_1332_; 
if (v_contextDependent_1323_ == 0)
{
v___y_1332_ = v_contextDependent_1327_;
goto v___jp_1331_;
}
else
{
v___y_1332_ = v_contextDependent_1323_;
goto v___jp_1331_;
}
v___jp_1331_:
{
lean_object* v___x_1334_; 
if (v_isShared_1330_ == 0)
{
v___x_1334_ = v___x_1329_;
goto v_reusejp_1333_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v_e_x27_1324_);
lean_ctor_set(v_reuseFailAlloc_1336_, 1, v_proof_1325_);
lean_ctor_set_uint8(v_reuseFailAlloc_1336_, sizeof(void*)*2, v_done_1326_);
v___x_1334_ = v_reuseFailAlloc_1336_;
goto v_reusejp_1333_;
}
v_reusejp_1333_:
{
lean_object* v___x_1335_; 
lean_ctor_set_uint8(v___x_1334_, sizeof(void*)*2 + 1, v___y_1332_);
v___x_1335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1335_, 0, v___x_1334_);
return v___x_1335_;
}
}
}
}
}
else
{
if (lean_ptr_tag(v_r_u2082_1302_) == 0)
{
lean_object* v_proof_1338_; uint8_t v_contextDependent_1339_; lean_object* v___x_1341_; uint8_t v_isShared_1342_; uint8_t v_isSharedCheck_1351_; 
lean_dec_ref(v_e_1299_);
v_proof_1338_ = lean_ctor_get(v_r_u2081_1301_, 1);
v_contextDependent_1339_ = lean_ctor_get_uint8(v_r_u2081_1301_, sizeof(void*)*2 + 1);
v_isSharedCheck_1351_ = !lean_is_exclusive(v_r_u2081_1301_);
if (v_isSharedCheck_1351_ == 0)
{
lean_object* v_unused_1352_; 
v_unused_1352_ = lean_ctor_get(v_r_u2081_1301_, 0);
lean_dec(v_unused_1352_);
v___x_1341_ = v_r_u2081_1301_;
v_isShared_1342_ = v_isSharedCheck_1351_;
goto v_resetjp_1340_;
}
else
{
lean_inc(v_proof_1338_);
lean_dec(v_r_u2081_1301_);
v___x_1341_ = lean_box(0);
v_isShared_1342_ = v_isSharedCheck_1351_;
goto v_resetjp_1340_;
}
v_resetjp_1340_:
{
uint8_t v_done_1343_; uint8_t v_contextDependent_1344_; uint8_t v___y_1346_; 
v_done_1343_ = lean_ctor_get_uint8(v_r_u2082_1302_, 0);
v_contextDependent_1344_ = lean_ctor_get_uint8(v_r_u2082_1302_, 1);
lean_dec_ref_known(v_r_u2082_1302_, 0);
if (v_contextDependent_1339_ == 0)
{
v___y_1346_ = v_contextDependent_1344_;
goto v___jp_1345_;
}
else
{
v___y_1346_ = v_contextDependent_1339_;
goto v___jp_1345_;
}
v___jp_1345_:
{
lean_object* v___x_1348_; 
if (v_isShared_1342_ == 0)
{
lean_ctor_set(v___x_1341_, 0, v_e_u2081_1300_);
v___x_1348_ = v___x_1341_;
goto v_reusejp_1347_;
}
else
{
lean_object* v_reuseFailAlloc_1350_; 
v_reuseFailAlloc_1350_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1350_, 0, v_e_u2081_1300_);
lean_ctor_set(v_reuseFailAlloc_1350_, 1, v_proof_1338_);
v___x_1348_ = v_reuseFailAlloc_1350_;
goto v_reusejp_1347_;
}
v_reusejp_1347_:
{
lean_object* v___x_1349_; 
lean_ctor_set_uint8(v___x_1348_, sizeof(void*)*2, v_done_1343_);
lean_ctor_set_uint8(v___x_1348_, sizeof(void*)*2 + 1, v___y_1346_);
v___x_1349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1349_, 0, v___x_1348_);
return v___x_1349_;
}
}
}
}
else
{
lean_object* v_proof_1353_; uint8_t v_contextDependent_1354_; lean_object* v_e_x27_1355_; lean_object* v_proof_1356_; uint8_t v_done_1357_; uint8_t v_contextDependent_1358_; lean_object* v___x_1360_; uint8_t v_isShared_1361_; uint8_t v_isSharedCheck_1384_; 
v_proof_1353_ = lean_ctor_get(v_r_u2081_1301_, 1);
lean_inc_ref(v_proof_1353_);
v_contextDependent_1354_ = lean_ctor_get_uint8(v_r_u2081_1301_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_r_u2081_1301_, 2);
v_e_x27_1355_ = lean_ctor_get(v_r_u2082_1302_, 0);
v_proof_1356_ = lean_ctor_get(v_r_u2082_1302_, 1);
v_done_1357_ = lean_ctor_get_uint8(v_r_u2082_1302_, sizeof(void*)*2);
v_contextDependent_1358_ = lean_ctor_get_uint8(v_r_u2082_1302_, sizeof(void*)*2 + 1);
v_isSharedCheck_1384_ = !lean_is_exclusive(v_r_u2082_1302_);
if (v_isSharedCheck_1384_ == 0)
{
v___x_1360_ = v_r_u2082_1302_;
v_isShared_1361_ = v_isSharedCheck_1384_;
goto v_resetjp_1359_;
}
else
{
lean_inc(v_proof_1356_);
lean_inc(v_e_x27_1355_);
lean_dec(v_r_u2082_1302_);
v___x_1360_ = lean_box(0);
v_isShared_1361_ = v_isSharedCheck_1384_;
goto v_resetjp_1359_;
}
v_resetjp_1359_:
{
lean_object* v___x_1362_; 
lean_inc_ref(v_e_x27_1355_);
v___x_1362_ = l_Lean_Meta_Sym_Simp_mkEqTrans(v_e_1299_, v_e_u2081_1300_, v_proof_1353_, v_e_x27_1355_, v_proof_1356_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_, v_a_1308_);
if (lean_ptr_tag(v___x_1362_) == 0)
{
lean_object* v_a_1363_; lean_object* v___x_1365_; uint8_t v_isShared_1366_; uint8_t v_isSharedCheck_1375_; 
v_a_1363_ = lean_ctor_get(v___x_1362_, 0);
v_isSharedCheck_1375_ = !lean_is_exclusive(v___x_1362_);
if (v_isSharedCheck_1375_ == 0)
{
v___x_1365_ = v___x_1362_;
v_isShared_1366_ = v_isSharedCheck_1375_;
goto v_resetjp_1364_;
}
else
{
lean_inc(v_a_1363_);
lean_dec(v___x_1362_);
v___x_1365_ = lean_box(0);
v_isShared_1366_ = v_isSharedCheck_1375_;
goto v_resetjp_1364_;
}
v_resetjp_1364_:
{
uint8_t v___y_1368_; 
if (v_contextDependent_1354_ == 0)
{
v___y_1368_ = v_contextDependent_1358_;
goto v___jp_1367_;
}
else
{
v___y_1368_ = v_contextDependent_1354_;
goto v___jp_1367_;
}
v___jp_1367_:
{
lean_object* v___x_1370_; 
if (v_isShared_1361_ == 0)
{
lean_ctor_set(v___x_1360_, 1, v_a_1363_);
v___x_1370_ = v___x_1360_;
goto v_reusejp_1369_;
}
else
{
lean_object* v_reuseFailAlloc_1374_; 
v_reuseFailAlloc_1374_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1374_, 0, v_e_x27_1355_);
lean_ctor_set(v_reuseFailAlloc_1374_, 1, v_a_1363_);
lean_ctor_set_uint8(v_reuseFailAlloc_1374_, sizeof(void*)*2, v_done_1357_);
v___x_1370_ = v_reuseFailAlloc_1374_;
goto v_reusejp_1369_;
}
v_reusejp_1369_:
{
lean_object* v___x_1372_; 
lean_ctor_set_uint8(v___x_1370_, sizeof(void*)*2 + 1, v___y_1368_);
if (v_isShared_1366_ == 0)
{
lean_ctor_set(v___x_1365_, 0, v___x_1370_);
v___x_1372_ = v___x_1365_;
goto v_reusejp_1371_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v___x_1370_);
v___x_1372_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1371_;
}
v_reusejp_1371_:
{
return v___x_1372_;
}
}
}
}
}
else
{
lean_object* v_a_1376_; lean_object* v___x_1378_; uint8_t v_isShared_1379_; uint8_t v_isSharedCheck_1383_; 
lean_del_object(v___x_1360_);
lean_dec_ref(v_e_x27_1355_);
v_a_1376_ = lean_ctor_get(v___x_1362_, 0);
v_isSharedCheck_1383_ = !lean_is_exclusive(v___x_1362_);
if (v_isSharedCheck_1383_ == 0)
{
v___x_1378_ = v___x_1362_;
v_isShared_1379_ = v_isSharedCheck_1383_;
goto v_resetjp_1377_;
}
else
{
lean_inc(v_a_1376_);
lean_dec(v___x_1362_);
v___x_1378_ = lean_box(0);
v_isShared_1379_ = v_isSharedCheck_1383_;
goto v_resetjp_1377_;
}
v_resetjp_1377_:
{
lean_object* v___x_1381_; 
if (v_isShared_1379_ == 0)
{
v___x_1381_ = v___x_1378_;
goto v_reusejp_1380_;
}
else
{
lean_object* v_reuseFailAlloc_1382_; 
v_reuseFailAlloc_1382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1382_, 0, v_a_1376_);
v___x_1381_ = v_reuseFailAlloc_1382_;
goto v_reusejp_1380_;
}
v_reusejp_1380_:
{
return v___x_1381_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults___boxed(lean_object* v_e_1385_, lean_object* v_e_u2081_1386_, lean_object* v_r_u2081_1387_, lean_object* v_r_u2082_1388_, lean_object* v_a_1389_, lean_object* v_a_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_){
_start:
{
lean_object* v_res_1396_; 
v_res_1396_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults(v_e_1385_, v_e_u2081_1386_, v_r_u2081_1387_, v_r_u2082_1388_, v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_, v_a_1393_, v_a_1394_);
lean_dec(v_a_1394_);
lean_dec_ref(v_a_1393_);
lean_dec(v_a_1392_);
lean_dec_ref(v_a_1391_);
lean_dec(v_a_1390_);
lean_dec_ref(v_a_1389_);
return v_res_1396_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__0(lean_object* v___x_1397_, lean_object* v_toPure_1398_, lean_object* v_____x_1399_){
_start:
{
lean_object* v_snd_1400_; lean_object* v___x_1402_; uint8_t v_isShared_1403_; uint8_t v_isSharedCheck_1408_; 
v_snd_1400_ = lean_ctor_get(v_____x_1399_, 1);
v_isSharedCheck_1408_ = !lean_is_exclusive(v_____x_1399_);
if (v_isSharedCheck_1408_ == 0)
{
lean_object* v_unused_1409_; 
v_unused_1409_ = lean_ctor_get(v_____x_1399_, 0);
lean_dec(v_unused_1409_);
v___x_1402_ = v_____x_1399_;
v_isShared_1403_ = v_isSharedCheck_1408_;
goto v_resetjp_1401_;
}
else
{
lean_inc(v_snd_1400_);
lean_dec(v_____x_1399_);
v___x_1402_ = lean_box(0);
v_isShared_1403_ = v_isSharedCheck_1408_;
goto v_resetjp_1401_;
}
v_resetjp_1401_:
{
lean_object* v___x_1405_; 
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 0, v___x_1397_);
v___x_1405_ = v___x_1402_;
goto v_reusejp_1404_;
}
else
{
lean_object* v_reuseFailAlloc_1407_; 
v_reuseFailAlloc_1407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1407_, 0, v___x_1397_);
lean_ctor_set(v_reuseFailAlloc_1407_, 1, v_snd_1400_);
v___x_1405_ = v_reuseFailAlloc_1407_;
goto v_reusejp_1404_;
}
v_reusejp_1404_:
{
lean_object* v___x_1406_; 
v___x_1406_ = lean_apply_2(v_toPure_1398_, lean_box(0), v___x_1405_);
return v___x_1406_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__1(lean_object* v_toPure_1410_, lean_object* v_e_1411_, lean_object* v___f_1412_, lean_object* v___f_1413_, lean_object* v_toBind_1414_, lean_object* v_____x_1415_){
_start:
{
lean_object* v_fst_1416_; lean_object* v_snd_1417_; lean_object* v___x_1419_; uint8_t v_isShared_1420_; uint8_t v_isSharedCheck_1443_; 
v_fst_1416_ = lean_ctor_get(v_____x_1415_, 0);
v_snd_1417_ = lean_ctor_get(v_____x_1415_, 1);
v_isSharedCheck_1443_ = !lean_is_exclusive(v_____x_1415_);
if (v_isSharedCheck_1443_ == 0)
{
v___x_1419_ = v_____x_1415_;
v_isShared_1420_ = v_isSharedCheck_1443_;
goto v_resetjp_1418_;
}
else
{
lean_inc(v_snd_1417_);
lean_inc(v_fst_1416_);
lean_dec(v_____x_1415_);
v___x_1419_ = lean_box(0);
v_isShared_1420_ = v_isSharedCheck_1443_;
goto v_resetjp_1418_;
}
v_resetjp_1418_:
{
lean_object* v_vars_1421_; lean_object* v_vars_1422_; lean_object* v_varMap_1423_; lean_object* v_one_x3f_1424_; lean_object* v_maxTerms_1425_; lean_object* v___x_1427_; uint8_t v_isShared_1428_; uint8_t v_isSharedCheck_1442_; 
v_vars_1421_ = lean_ctor_get(v_fst_1416_, 0);
lean_inc_ref(v_vars_1421_);
lean_dec(v_fst_1416_);
v_vars_1422_ = lean_ctor_get(v_snd_1417_, 0);
v_varMap_1423_ = lean_ctor_get(v_snd_1417_, 1);
v_one_x3f_1424_ = lean_ctor_get(v_snd_1417_, 2);
v_maxTerms_1425_ = lean_ctor_get(v_snd_1417_, 3);
v_isSharedCheck_1442_ = !lean_is_exclusive(v_snd_1417_);
if (v_isSharedCheck_1442_ == 0)
{
v___x_1427_ = v_snd_1417_;
v_isShared_1428_ = v_isSharedCheck_1442_;
goto v_resetjp_1426_;
}
else
{
lean_inc(v_maxTerms_1425_);
lean_inc(v_one_x3f_1424_);
lean_inc(v_varMap_1423_);
lean_inc(v_vars_1422_);
lean_dec(v_snd_1417_);
v___x_1427_ = lean_box(0);
v_isShared_1428_ = v_isSharedCheck_1442_;
goto v_resetjp_1426_;
}
v_resetjp_1426_:
{
lean_object* v___x_1429_; lean_object* v___f_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1435_; 
v___x_1429_ = lean_array_get_size(v_vars_1421_);
lean_dec_ref(v_vars_1421_);
lean_inc(v_toPure_1410_);
v___f_1430_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1430_, 0, v___x_1429_);
lean_closure_set(v___f_1430_, 1, v_toPure_1410_);
v___x_1431_ = lean_box(0);
lean_inc_ref(v_e_1411_);
v___x_1432_ = lean_array_push(v_vars_1422_, v_e_1411_);
v___x_1433_ = l_Lean_PersistentHashMap_insert___redArg(v___f_1412_, v___f_1413_, v_varMap_1423_, v_e_1411_, v___x_1429_);
if (v_isShared_1428_ == 0)
{
lean_ctor_set(v___x_1427_, 1, v___x_1433_);
lean_ctor_set(v___x_1427_, 0, v___x_1432_);
v___x_1435_ = v___x_1427_;
goto v_reusejp_1434_;
}
else
{
lean_object* v_reuseFailAlloc_1441_; 
v_reuseFailAlloc_1441_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1441_, 0, v___x_1432_);
lean_ctor_set(v_reuseFailAlloc_1441_, 1, v___x_1433_);
lean_ctor_set(v_reuseFailAlloc_1441_, 2, v_one_x3f_1424_);
lean_ctor_set(v_reuseFailAlloc_1441_, 3, v_maxTerms_1425_);
v___x_1435_ = v_reuseFailAlloc_1441_;
goto v_reusejp_1434_;
}
v_reusejp_1434_:
{
lean_object* v___x_1437_; 
if (v_isShared_1420_ == 0)
{
lean_ctor_set(v___x_1419_, 1, v___x_1435_);
lean_ctor_set(v___x_1419_, 0, v___x_1431_);
v___x_1437_ = v___x_1419_;
goto v_reusejp_1436_;
}
else
{
lean_object* v_reuseFailAlloc_1440_; 
v_reuseFailAlloc_1440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1440_, 0, v___x_1431_);
lean_ctor_set(v_reuseFailAlloc_1440_, 1, v___x_1435_);
v___x_1437_ = v_reuseFailAlloc_1440_;
goto v_reusejp_1436_;
}
v_reusejp_1436_:
{
lean_object* v___x_1438_; lean_object* v___x_1439_; 
v___x_1438_ = lean_apply_2(v_toPure_1410_, lean_box(0), v___x_1437_);
v___x_1439_ = lean_apply_4(v_toBind_1414_, lean_box(0), lean_box(0), v___x_1438_, v___f_1430_);
return v___x_1439_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__2(lean_object* v___f_1444_, lean_object* v___f_1445_, lean_object* v_e_1446_, lean_object* v_toPure_1447_, lean_object* v_toBind_1448_, lean_object* v___f_1449_, lean_object* v_____x_1450_){
_start:
{
lean_object* v_fst_1451_; lean_object* v_snd_1452_; lean_object* v___x_1454_; uint8_t v_isShared_1455_; uint8_t v_isSharedCheck_1468_; 
v_fst_1451_ = lean_ctor_get(v_____x_1450_, 0);
v_snd_1452_ = lean_ctor_get(v_____x_1450_, 1);
v_isSharedCheck_1468_ = !lean_is_exclusive(v_____x_1450_);
if (v_isSharedCheck_1468_ == 0)
{
v___x_1454_ = v_____x_1450_;
v_isShared_1455_ = v_isSharedCheck_1468_;
goto v_resetjp_1453_;
}
else
{
lean_inc(v_snd_1452_);
lean_inc(v_fst_1451_);
lean_dec(v_____x_1450_);
v___x_1454_ = lean_box(0);
v_isShared_1455_ = v_isSharedCheck_1468_;
goto v_resetjp_1453_;
}
v_resetjp_1453_:
{
lean_object* v_varMap_1456_; lean_object* v___x_1457_; 
v_varMap_1456_ = lean_ctor_get(v_fst_1451_, 1);
lean_inc_ref(v_varMap_1456_);
lean_dec(v_fst_1451_);
v___x_1457_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___f_1444_, v___f_1445_, v_varMap_1456_, v_e_1446_);
lean_dec_ref(v_varMap_1456_);
if (lean_obj_tag(v___x_1457_) == 1)
{
lean_object* v_val_1458_; lean_object* v___x_1460_; 
lean_dec(v___f_1449_);
lean_dec(v_toBind_1448_);
v_val_1458_ = lean_ctor_get(v___x_1457_, 0);
lean_inc(v_val_1458_);
lean_dec_ref_known(v___x_1457_, 1);
if (v_isShared_1455_ == 0)
{
lean_ctor_set(v___x_1454_, 0, v_val_1458_);
v___x_1460_ = v___x_1454_;
goto v_reusejp_1459_;
}
else
{
lean_object* v_reuseFailAlloc_1462_; 
v_reuseFailAlloc_1462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1462_, 0, v_val_1458_);
lean_ctor_set(v_reuseFailAlloc_1462_, 1, v_snd_1452_);
v___x_1460_ = v_reuseFailAlloc_1462_;
goto v_reusejp_1459_;
}
v_reusejp_1459_:
{
lean_object* v___x_1461_; 
v___x_1461_ = lean_apply_2(v_toPure_1447_, lean_box(0), v___x_1460_);
return v___x_1461_;
}
}
else
{
lean_object* v___x_1464_; 
lean_dec(v___x_1457_);
lean_inc(v_snd_1452_);
if (v_isShared_1455_ == 0)
{
lean_ctor_set(v___x_1454_, 0, v_snd_1452_);
v___x_1464_ = v___x_1454_;
goto v_reusejp_1463_;
}
else
{
lean_object* v_reuseFailAlloc_1467_; 
v_reuseFailAlloc_1467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1467_, 0, v_snd_1452_);
lean_ctor_set(v_reuseFailAlloc_1467_, 1, v_snd_1452_);
v___x_1464_ = v_reuseFailAlloc_1467_;
goto v_reusejp_1463_;
}
v_reusejp_1463_:
{
lean_object* v___x_1465_; lean_object* v___x_1466_; 
v___x_1465_ = lean_apply_2(v_toPure_1447_, lean_box(0), v___x_1464_);
v___x_1466_ = lean_apply_4(v_toBind_1448_, lean_box(0), lean_box(0), v___x_1465_, v___f_1449_);
return v___x_1466_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg(lean_object* v_inst_1471_, lean_object* v_e_1472_, lean_object* v_a_1473_){
_start:
{
lean_object* v_toApplicative_1474_; lean_object* v_toBind_1475_; lean_object* v___x_1477_; uint8_t v_isShared_1478_; uint8_t v_isSharedCheck_1489_; 
v_toApplicative_1474_ = lean_ctor_get(v_inst_1471_, 0);
v_toBind_1475_ = lean_ctor_get(v_inst_1471_, 1);
v_isSharedCheck_1489_ = !lean_is_exclusive(v_inst_1471_);
if (v_isSharedCheck_1489_ == 0)
{
v___x_1477_ = v_inst_1471_;
v_isShared_1478_ = v_isSharedCheck_1489_;
goto v_resetjp_1476_;
}
else
{
lean_inc(v_toBind_1475_);
lean_inc(v_toApplicative_1474_);
lean_dec(v_inst_1471_);
v___x_1477_ = lean_box(0);
v_isShared_1478_ = v_isSharedCheck_1489_;
goto v_resetjp_1476_;
}
v_resetjp_1476_:
{
lean_object* v_toPure_1479_; lean_object* v___f_1480_; lean_object* v___f_1481_; lean_object* v___f_1482_; lean_object* v___f_1483_; lean_object* v___x_1485_; 
v_toPure_1479_ = lean_ctor_get(v_toApplicative_1474_, 1);
lean_inc_n(v_toPure_1479_, 3);
lean_dec_ref(v_toApplicative_1474_);
v___f_1480_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___closed__0));
v___f_1481_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___closed__1));
lean_inc_n(v_toBind_1475_, 2);
lean_inc_ref(v_e_1472_);
v___f_1482_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__1), 6, 5);
lean_closure_set(v___f_1482_, 0, v_toPure_1479_);
lean_closure_set(v___f_1482_, 1, v_e_1472_);
lean_closure_set(v___f_1482_, 2, v___f_1480_);
lean_closure_set(v___f_1482_, 3, v___f_1481_);
lean_closure_set(v___f_1482_, 4, v_toBind_1475_);
v___f_1483_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__2), 7, 6);
lean_closure_set(v___f_1483_, 0, v___f_1480_);
lean_closure_set(v___f_1483_, 1, v___f_1481_);
lean_closure_set(v___f_1483_, 2, v_e_1472_);
lean_closure_set(v___f_1483_, 3, v_toPure_1479_);
lean_closure_set(v___f_1483_, 4, v_toBind_1475_);
lean_closure_set(v___f_1483_, 5, v___f_1482_);
lean_inc_ref(v_a_1473_);
if (v_isShared_1478_ == 0)
{
lean_ctor_set(v___x_1477_, 1, v_a_1473_);
lean_ctor_set(v___x_1477_, 0, v_a_1473_);
v___x_1485_ = v___x_1477_;
goto v_reusejp_1484_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v_a_1473_);
lean_ctor_set(v_reuseFailAlloc_1488_, 1, v_a_1473_);
v___x_1485_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1484_;
}
v_reusejp_1484_:
{
lean_object* v___x_1486_; lean_object* v___x_1487_; 
v___x_1486_ = lean_apply_2(v_toPure_1479_, lean_box(0), v___x_1485_);
v___x_1487_ = lean_apply_4(v_toBind_1475_, lean_box(0), lean_box(0), v___x_1486_, v___f_1483_);
return v___x_1487_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar(lean_object* v_m_1490_, lean_object* v_inst_1491_, lean_object* v_e_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_){
_start:
{
lean_object* v___x_1495_; 
v___x_1495_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg(v_inst_1491_, v_e_1492_, v_a_1494_);
return v___x_1495_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___boxed(lean_object* v_m_1496_, lean_object* v_inst_1497_, lean_object* v_e_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_){
_start:
{
lean_object* v_res_1501_; 
v_res_1501_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar(v_m_1496_, v_inst_1497_, v_e_1498_, v_a_1499_, v_a_1500_);
lean_dec_ref(v_a_1499_);
return v_res_1501_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1502_; lean_object* v___x_1503_; 
v___x_1502_ = lean_unsigned_to_nat(1u);
v___x_1503_ = lean_nat_to_int(v___x_1502_);
return v___x_1503_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0(lean_object* v_toApplicative_1504_, lean_object* v_r_1505_, uint8_t v_kept_1506_, lean_object* v_____x_1507_){
_start:
{
lean_object* v_fst_1508_; lean_object* v_snd_1509_; lean_object* v___x_1511_; uint8_t v_isShared_1512_; uint8_t v_isSharedCheck_1523_; 
v_fst_1508_ = lean_ctor_get(v_____x_1507_, 0);
v_snd_1509_ = lean_ctor_get(v_____x_1507_, 1);
v_isSharedCheck_1523_ = !lean_is_exclusive(v_____x_1507_);
if (v_isSharedCheck_1523_ == 0)
{
v___x_1511_ = v_____x_1507_;
v_isShared_1512_ = v_isSharedCheck_1523_;
goto v_resetjp_1510_;
}
else
{
lean_inc(v_snd_1509_);
lean_inc(v_fst_1508_);
lean_dec(v_____x_1507_);
v___x_1511_ = lean_box(0);
v_isShared_1512_ = v_isSharedCheck_1523_;
goto v_resetjp_1510_;
}
v_resetjp_1510_:
{
lean_object* v_toPure_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1520_; 
v_toPure_1513_ = lean_ctor_get(v_toApplicative_1504_, 1);
lean_inc(v_toPure_1513_);
lean_dec_ref(v_toApplicative_1504_);
lean_inc(v_fst_1508_);
v___x_1514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1514_, 0, v_fst_1508_);
v___x_1515_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_1516_ = lean_box(0);
v___x_1517_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1517_, 0, v___x_1515_);
lean_ctor_set(v___x_1517_, 1, v_fst_1508_);
lean_ctor_set(v___x_1517_, 2, v___x_1516_);
v___x_1518_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1518_, 0, v_r_1505_);
lean_ctor_set(v___x_1518_, 1, v___x_1514_);
lean_ctor_set(v___x_1518_, 2, v___x_1517_);
lean_ctor_set_uint8(v___x_1518_, sizeof(void*)*3, v_kept_1506_);
if (v_isShared_1512_ == 0)
{
lean_ctor_set(v___x_1511_, 0, v___x_1518_);
v___x_1520_ = v___x_1511_;
goto v_reusejp_1519_;
}
else
{
lean_object* v_reuseFailAlloc_1522_; 
v_reuseFailAlloc_1522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1522_, 0, v___x_1518_);
lean_ctor_set(v_reuseFailAlloc_1522_, 1, v_snd_1509_);
v___x_1520_ = v_reuseFailAlloc_1522_;
goto v_reusejp_1519_;
}
v_reusejp_1519_:
{
lean_object* v___x_1521_; 
v___x_1521_ = lean_apply_2(v_toPure_1513_, lean_box(0), v___x_1520_);
return v___x_1521_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___boxed(lean_object* v_toApplicative_1524_, lean_object* v_r_1525_, lean_object* v_kept_1526_, lean_object* v_____x_1527_){
_start:
{
uint8_t v_kept_boxed_1528_; lean_object* v_res_1529_; 
v_kept_boxed_1528_ = lean_unbox(v_kept_1526_);
v_res_1529_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0(v_toApplicative_1524_, v_r_1525_, v_kept_boxed_1528_, v_____x_1527_);
return v_res_1529_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(lean_object* v_inst_1530_, lean_object* v_e_u2081_1531_, lean_object* v_r_1532_, uint8_t v_kept_1533_, lean_object* v_a_1534_){
_start:
{
lean_object* v_toApplicative_1535_; lean_object* v_toBind_1536_; lean_object* v___x_1537_; lean_object* v___f_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; 
v_toApplicative_1535_ = lean_ctor_get(v_inst_1530_, 0);
v_toBind_1536_ = lean_ctor_get(v_inst_1530_, 1);
lean_inc(v_toBind_1536_);
v___x_1537_ = lean_box(v_kept_1533_);
lean_inc_ref(v_toApplicative_1535_);
v___f_1538_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1538_, 0, v_toApplicative_1535_);
lean_closure_set(v___f_1538_, 1, v_r_1532_);
lean_closure_set(v___f_1538_, 2, v___x_1537_);
v___x_1539_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg(v_inst_1530_, v_e_u2081_1531_, v_a_1534_);
v___x_1540_ = lean_apply_4(v_toBind_1536_, lean_box(0), lean_box(0), v___x_1539_, v___f_1538_);
return v___x_1540_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___boxed(lean_object* v_inst_1541_, lean_object* v_e_u2081_1542_, lean_object* v_r_1543_, lean_object* v_kept_1544_, lean_object* v_a_1545_){
_start:
{
uint8_t v_kept_boxed_1546_; lean_object* v_res_1547_; 
v_kept_boxed_1546_ = lean_unbox(v_kept_1544_);
v_res_1547_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_1541_, v_e_u2081_1542_, v_r_1543_, v_kept_boxed_1546_, v_a_1545_);
return v_res_1547_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom(lean_object* v_m_1548_, lean_object* v_inst_1549_, lean_object* v_e_u2081_1550_, lean_object* v_r_1551_, uint8_t v_kept_1552_, lean_object* v_a_1553_, lean_object* v_a_1554_){
_start:
{
lean_object* v___x_1555_; 
v___x_1555_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_1549_, v_e_u2081_1550_, v_r_1551_, v_kept_1552_, v_a_1554_);
return v___x_1555_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___boxed(lean_object* v_m_1556_, lean_object* v_inst_1557_, lean_object* v_e_u2081_1558_, lean_object* v_r_1559_, lean_object* v_kept_1560_, lean_object* v_a_1561_, lean_object* v_a_1562_){
_start:
{
uint8_t v_kept_boxed_1563_; lean_object* v_res_1564_; 
v_kept_boxed_1563_ = lean_unbox(v_kept_1560_);
v_res_1564_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom(v_m_1556_, v_inst_1557_, v_e_u2081_1558_, v_r_1559_, v_kept_boxed_1563_, v_a_1561_, v_a_1562_);
lean_dec_ref(v_a_1561_);
return v_res_1564_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__0(lean_object* v_fn_1565_, lean_object* v_toPure_1566_, lean_object* v_____x_1567_){
_start:
{
lean_object* v_fst_1568_; lean_object* v_snd_1569_; lean_object* v___x_1571_; uint8_t v_isShared_1572_; uint8_t v_isSharedCheck_1581_; 
v_fst_1568_ = lean_ctor_get(v_____x_1567_, 0);
v_snd_1569_ = lean_ctor_get(v_____x_1567_, 1);
v_isSharedCheck_1581_ = !lean_is_exclusive(v_____x_1567_);
if (v_isSharedCheck_1581_ == 0)
{
v___x_1571_ = v_____x_1567_;
v_isShared_1572_ = v_isSharedCheck_1581_;
goto v_resetjp_1570_;
}
else
{
lean_inc(v_snd_1569_);
lean_inc(v_fst_1568_);
lean_dec(v_____x_1567_);
v___x_1571_ = lean_box(0);
v_isShared_1572_ = v_isSharedCheck_1581_;
goto v_resetjp_1570_;
}
v_resetjp_1570_:
{
size_t v___x_1573_; size_t v___x_1574_; uint8_t v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1578_; 
v___x_1573_ = lean_ptr_addr(v_fn_1565_);
v___x_1574_ = lean_ptr_addr(v_fst_1568_);
lean_dec(v_fst_1568_);
v___x_1575_ = lean_usize_dec_eq(v___x_1573_, v___x_1574_);
v___x_1576_ = lean_box(v___x_1575_);
if (v_isShared_1572_ == 0)
{
lean_ctor_set(v___x_1571_, 0, v___x_1576_);
v___x_1578_ = v___x_1571_;
goto v_reusejp_1577_;
}
else
{
lean_object* v_reuseFailAlloc_1580_; 
v_reuseFailAlloc_1580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1580_, 0, v___x_1576_);
lean_ctor_set(v_reuseFailAlloc_1580_, 1, v_snd_1569_);
v___x_1578_ = v_reuseFailAlloc_1580_;
goto v_reusejp_1577_;
}
v_reusejp_1577_:
{
lean_object* v___x_1579_; 
v___x_1579_ = lean_apply_2(v_toPure_1566_, lean_box(0), v___x_1578_);
return v___x_1579_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__0___boxed(lean_object* v_fn_1582_, lean_object* v_toPure_1583_, lean_object* v_____x_1584_){
_start:
{
lean_object* v_res_1585_; 
v_res_1585_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__0(v_fn_1582_, v_toPure_1583_, v_____x_1584_);
lean_dec_ref(v_fn_1582_);
return v_res_1585_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__1(lean_object* v_a_1586_, lean_object* v_toPure_1587_, lean_object* v_a_1588_){
_start:
{
lean_object* v___x_1589_; lean_object* v___x_1590_; 
v___x_1589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1589_, 0, v_a_1588_);
lean_ctor_set(v___x_1589_, 1, v_a_1586_);
v___x_1590_ = lean_apply_2(v_toPure_1587_, lean_box(0), v___x_1589_);
return v___x_1590_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(lean_object* v_inst_1591_, lean_object* v_inst_1592_, lean_object* v_fn_1593_, lean_object* v_pre_1594_, lean_object* v_a_1595_){
_start:
{
size_t v___x_1596_; size_t v___x_1597_; uint8_t v___x_1598_; 
v___x_1596_ = lean_ptr_addr(v_fn_1593_);
v___x_1597_ = lean_ptr_addr(v_pre_1594_);
v___x_1598_ = lean_usize_dec_eq(v___x_1596_, v___x_1597_);
if (v___x_1598_ == 0)
{
lean_object* v_toApplicative_1599_; lean_object* v_toBind_1600_; lean_object* v_toPure_1601_; lean_object* v___f_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___f_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; 
v_toApplicative_1599_ = lean_ctor_get(v_inst_1591_, 0);
lean_inc_ref(v_toApplicative_1599_);
v_toBind_1600_ = lean_ctor_get(v_inst_1591_, 1);
lean_inc_n(v_toBind_1600_, 2);
lean_dec_ref(v_inst_1591_);
v_toPure_1601_ = lean_ctor_get(v_toApplicative_1599_, 1);
lean_inc_n(v_toPure_1601_, 2);
lean_dec_ref(v_toApplicative_1599_);
v___f_1602_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1602_, 0, v_fn_1593_);
lean_closure_set(v___f_1602_, 1, v_toPure_1601_);
v___x_1603_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed), 8, 1);
lean_closure_set(v___x_1603_, 0, v_pre_1594_);
v___x_1604_ = lean_apply_2(v_inst_1592_, lean_box(0), v___x_1603_);
v___f_1605_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1605_, 0, v_a_1595_);
lean_closure_set(v___f_1605_, 1, v_toPure_1601_);
v___x_1606_ = lean_apply_4(v_toBind_1600_, lean_box(0), lean_box(0), v___x_1604_, v___f_1605_);
v___x_1607_ = lean_apply_4(v_toBind_1600_, lean_box(0), lean_box(0), v___x_1606_, v___f_1602_);
return v___x_1607_;
}
else
{
lean_object* v_toApplicative_1608_; lean_object* v___x_1610_; uint8_t v_isShared_1611_; uint8_t v_isSharedCheck_1618_; 
lean_dec_ref(v_pre_1594_);
lean_dec_ref(v_fn_1593_);
lean_dec(v_inst_1592_);
v_toApplicative_1608_ = lean_ctor_get(v_inst_1591_, 0);
v_isSharedCheck_1618_ = !lean_is_exclusive(v_inst_1591_);
if (v_isSharedCheck_1618_ == 0)
{
lean_object* v_unused_1619_; 
v_unused_1619_ = lean_ctor_get(v_inst_1591_, 1);
lean_dec(v_unused_1619_);
v___x_1610_ = v_inst_1591_;
v_isShared_1611_ = v_isSharedCheck_1618_;
goto v_resetjp_1609_;
}
else
{
lean_inc(v_toApplicative_1608_);
lean_dec(v_inst_1591_);
v___x_1610_ = lean_box(0);
v_isShared_1611_ = v_isSharedCheck_1618_;
goto v_resetjp_1609_;
}
v_resetjp_1609_:
{
lean_object* v_toPure_1612_; lean_object* v___x_1613_; lean_object* v___x_1615_; 
v_toPure_1612_ = lean_ctor_get(v_toApplicative_1608_, 1);
lean_inc(v_toPure_1612_);
lean_dec_ref(v_toApplicative_1608_);
v___x_1613_ = lean_box(v___x_1598_);
if (v_isShared_1611_ == 0)
{
lean_ctor_set(v___x_1610_, 1, v_a_1595_);
lean_ctor_set(v___x_1610_, 0, v___x_1613_);
v___x_1615_ = v___x_1610_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v___x_1613_);
lean_ctor_set(v_reuseFailAlloc_1617_, 1, v_a_1595_);
v___x_1615_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
lean_object* v___x_1616_; 
v___x_1616_ = lean_apply_2(v_toPure_1612_, lean_box(0), v___x_1615_);
return v___x_1616_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst(lean_object* v_m_1620_, lean_object* v_inst_1621_, lean_object* v_inst_1622_, lean_object* v_fn_1623_, lean_object* v_pre_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_){
_start:
{
lean_object* v___x_1627_; 
v___x_1627_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(v_inst_1621_, v_inst_1622_, v_fn_1623_, v_pre_1624_, v_a_1626_);
return v___x_1627_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___boxed(lean_object* v_m_1628_, lean_object* v_inst_1629_, lean_object* v_inst_1630_, lean_object* v_fn_1631_, lean_object* v_pre_1632_, lean_object* v_a_1633_, lean_object* v_a_1634_){
_start:
{
lean_object* v_res_1635_; 
v_res_1635_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst(v_m_1628_, v_inst_1629_, v_inst_1630_, v_fn_1631_, v_pre_1632_, v_a_1633_, v_a_1634_);
lean_dec_ref(v_a_1633_);
return v_res_1635_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__0(lean_object* v_fst_1636_, lean_object* v_toPure_1637_, lean_object* v_____x_1638_){
_start:
{
lean_object* v_snd_1639_; lean_object* v___x_1641_; uint8_t v_isShared_1642_; uint8_t v_isSharedCheck_1647_; 
v_snd_1639_ = lean_ctor_get(v_____x_1638_, 1);
v_isSharedCheck_1647_ = !lean_is_exclusive(v_____x_1638_);
if (v_isSharedCheck_1647_ == 0)
{
lean_object* v_unused_1648_; 
v_unused_1648_ = lean_ctor_get(v_____x_1638_, 0);
lean_dec(v_unused_1648_);
v___x_1641_ = v_____x_1638_;
v_isShared_1642_ = v_isSharedCheck_1647_;
goto v_resetjp_1640_;
}
else
{
lean_inc(v_snd_1639_);
lean_dec(v_____x_1638_);
v___x_1641_ = lean_box(0);
v_isShared_1642_ = v_isSharedCheck_1647_;
goto v_resetjp_1640_;
}
v_resetjp_1640_:
{
lean_object* v___x_1644_; 
if (v_isShared_1642_ == 0)
{
lean_ctor_set(v___x_1641_, 0, v_fst_1636_);
v___x_1644_ = v___x_1641_;
goto v_reusejp_1643_;
}
else
{
lean_object* v_reuseFailAlloc_1646_; 
v_reuseFailAlloc_1646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1646_, 0, v_fst_1636_);
lean_ctor_set(v_reuseFailAlloc_1646_, 1, v_snd_1639_);
v___x_1644_ = v_reuseFailAlloc_1646_;
goto v_reusejp_1643_;
}
v_reusejp_1643_:
{
lean_object* v___x_1645_; 
v___x_1645_ = lean_apply_2(v_toPure_1637_, lean_box(0), v___x_1644_);
return v___x_1645_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__1(lean_object* v_toPure_1649_, lean_object* v_toBind_1650_, lean_object* v_____x_1651_){
_start:
{
lean_object* v_snd_1652_; lean_object* v_fst_1653_; lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1676_; 
v_snd_1652_ = lean_ctor_get(v_____x_1651_, 1);
v_fst_1653_ = lean_ctor_get(v_____x_1651_, 0);
v_isSharedCheck_1676_ = !lean_is_exclusive(v_____x_1651_);
if (v_isSharedCheck_1676_ == 0)
{
v___x_1655_ = v_____x_1651_;
v_isShared_1656_ = v_isSharedCheck_1676_;
goto v_resetjp_1654_;
}
else
{
lean_inc(v_snd_1652_);
lean_inc(v_fst_1653_);
lean_dec(v_____x_1651_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1676_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v_vars_1657_; lean_object* v_varMap_1658_; lean_object* v_maxTerms_1659_; lean_object* v___x_1661_; uint8_t v_isShared_1662_; uint8_t v_isSharedCheck_1674_; 
v_vars_1657_ = lean_ctor_get(v_snd_1652_, 0);
v_varMap_1658_ = lean_ctor_get(v_snd_1652_, 1);
v_maxTerms_1659_ = lean_ctor_get(v_snd_1652_, 3);
v_isSharedCheck_1674_ = !lean_is_exclusive(v_snd_1652_);
if (v_isSharedCheck_1674_ == 0)
{
lean_object* v_unused_1675_; 
v_unused_1675_ = lean_ctor_get(v_snd_1652_, 2);
lean_dec(v_unused_1675_);
v___x_1661_ = v_snd_1652_;
v_isShared_1662_ = v_isSharedCheck_1674_;
goto v_resetjp_1660_;
}
else
{
lean_inc(v_maxTerms_1659_);
lean_inc(v_varMap_1658_);
lean_inc(v_vars_1657_);
lean_dec(v_snd_1652_);
v___x_1661_ = lean_box(0);
v_isShared_1662_ = v_isSharedCheck_1674_;
goto v_resetjp_1660_;
}
v_resetjp_1660_:
{
lean_object* v___f_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1667_; 
lean_inc(v_toPure_1649_);
lean_inc(v_fst_1653_);
v___f_1663_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1663_, 0, v_fst_1653_);
lean_closure_set(v___f_1663_, 1, v_toPure_1649_);
v___x_1664_ = lean_box(0);
v___x_1665_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1665_, 0, v_fst_1653_);
if (v_isShared_1662_ == 0)
{
lean_ctor_set(v___x_1661_, 2, v___x_1665_);
v___x_1667_ = v___x_1661_;
goto v_reusejp_1666_;
}
else
{
lean_object* v_reuseFailAlloc_1673_; 
v_reuseFailAlloc_1673_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1673_, 0, v_vars_1657_);
lean_ctor_set(v_reuseFailAlloc_1673_, 1, v_varMap_1658_);
lean_ctor_set(v_reuseFailAlloc_1673_, 2, v___x_1665_);
lean_ctor_set(v_reuseFailAlloc_1673_, 3, v_maxTerms_1659_);
v___x_1667_ = v_reuseFailAlloc_1673_;
goto v_reusejp_1666_;
}
v_reusejp_1666_:
{
lean_object* v___x_1669_; 
if (v_isShared_1656_ == 0)
{
lean_ctor_set(v___x_1655_, 1, v___x_1667_);
lean_ctor_set(v___x_1655_, 0, v___x_1664_);
v___x_1669_ = v___x_1655_;
goto v_reusejp_1668_;
}
else
{
lean_object* v_reuseFailAlloc_1672_; 
v_reuseFailAlloc_1672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1672_, 0, v___x_1664_);
lean_ctor_set(v_reuseFailAlloc_1672_, 1, v___x_1667_);
v___x_1669_ = v_reuseFailAlloc_1672_;
goto v_reusejp_1668_;
}
v_reusejp_1668_:
{
lean_object* v___x_1670_; lean_object* v___x_1671_; 
v___x_1670_ = lean_apply_2(v_toPure_1649_, lean_box(0), v___x_1669_);
v___x_1671_ = lean_apply_4(v_toBind_1650_, lean_box(0), lean_box(0), v___x_1670_, v___f_1663_);
return v___x_1671_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2(lean_object* v_snd_1677_, lean_object* v_toPure_1678_, lean_object* v_a_1679_){
_start:
{
lean_object* v___x_1680_; lean_object* v___x_1681_; 
v___x_1680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1680_, 0, v_a_1679_);
lean_ctor_set(v___x_1680_, 1, v_snd_1677_);
v___x_1681_ = lean_apply_2(v_toPure_1678_, lean_box(0), v___x_1680_);
return v___x_1681_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0(void){
_start:
{
lean_object* v___x_1682_; lean_object* v___x_1683_; 
v___x_1682_ = lean_unsigned_to_nat(0u);
v___x_1683_ = lean_nat_to_int(v___x_1682_);
return v___x_1683_;
}
}
static uint8_t _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__1(void){
_start:
{
lean_object* v___x_1684_; lean_object* v___x_1685_; uint8_t v___x_1686_; 
v___x_1684_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_1685_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0);
v___x_1686_ = lean_int_dec_le(v___x_1685_, v___x_1684_);
return v___x_1686_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__2(void){
_start:
{
lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; 
v___x_1687_ = lean_box(0);
v___x_1688_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2);
v___x_1689_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1689_, 0, v___x_1688_);
lean_ctor_set(v___x_1689_, 1, v___x_1687_);
return v___x_1689_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3(void){
_start:
{
lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; 
v___x_1690_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__2, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__2);
v___x_1691_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_1692_ = l_Lean_Expr_const___override(v___x_1691_, v___x_1690_);
return v___x_1692_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6(void){
_start:
{
lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; 
v___x_1696_ = lean_box(0);
v___x_1697_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5));
v___x_1698_ = l_Lean_Expr_const___override(v___x_1697_, v___x_1696_);
return v___x_1698_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9(void){
_start:
{
lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; 
v___x_1703_ = lean_box(0);
v___x_1704_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__8));
v___x_1705_ = l_Lean_Expr_const___override(v___x_1704_, v___x_1703_);
return v___x_1705_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10(void){
_start:
{
lean_object* v___x_1706_; lean_object* v___x_1707_; 
v___x_1706_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_1707_ = lean_int_neg(v___x_1706_);
return v___x_1707_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__11(void){
_start:
{
lean_object* v___x_1708_; lean_object* v___x_1709_; 
v___x_1708_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10);
v___x_1709_ = l_Int_toNat(v___x_1708_);
return v___x_1709_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__12(void){
_start:
{
lean_object* v___x_1710_; lean_object* v___x_1711_; 
v___x_1710_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__11, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__11_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__11);
v___x_1711_ = l_Lean_instToExprInt_mkNat(v___x_1710_);
return v___x_1711_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__13(void){
_start:
{
lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; 
v___x_1712_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__12, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__12_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__12);
v___x_1713_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9);
v___x_1714_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6);
v___x_1715_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3);
v___x_1716_ = l_Lean_mkApp3(v___x_1715_, v___x_1714_, v___x_1713_, v___x_1712_);
return v___x_1716_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__14(void){
_start:
{
lean_object* v___x_1717_; lean_object* v___x_1718_; 
v___x_1717_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_1718_ = l_Int_toNat(v___x_1717_);
return v___x_1718_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__15(void){
_start:
{
lean_object* v___x_1719_; lean_object* v___x_1720_; 
v___x_1719_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__14, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__14_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__14);
v___x_1720_ = l_Lean_instToExprInt_mkNat(v___x_1719_);
return v___x_1720_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__16(void){
_start:
{
lean_object* v___x_1721_; lean_object* v___x_1722_; 
v___x_1721_ = lean_unsigned_to_nat(1u);
v___x_1722_ = l_Lean_mkNatLit(v___x_1721_);
return v___x_1722_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3(lean_object* v_toPure_1723_, lean_object* v_inst_1724_, lean_object* v_toBind_1725_, lean_object* v___f_1726_, uint8_t v_isNat_1727_, lean_object* v_____x_1728_){
_start:
{
lean_object* v_fst_1729_; lean_object* v_snd_1730_; lean_object* v___x_1732_; uint8_t v_isShared_1733_; uint8_t v_isSharedCheck_1751_; 
v_fst_1729_ = lean_ctor_get(v_____x_1728_, 0);
v_snd_1730_ = lean_ctor_get(v_____x_1728_, 1);
v_isSharedCheck_1751_ = !lean_is_exclusive(v_____x_1728_);
if (v_isSharedCheck_1751_ == 0)
{
v___x_1732_ = v_____x_1728_;
v_isShared_1733_ = v_isSharedCheck_1751_;
goto v_resetjp_1731_;
}
else
{
lean_inc(v_snd_1730_);
lean_inc(v_fst_1729_);
lean_dec(v_____x_1728_);
v___x_1732_ = lean_box(0);
v_isShared_1733_ = v_isSharedCheck_1751_;
goto v_resetjp_1731_;
}
v_resetjp_1731_:
{
lean_object* v___y_1735_; lean_object* v_one_x3f_1741_; 
v_one_x3f_1741_ = lean_ctor_get(v_fst_1729_, 2);
lean_inc(v_one_x3f_1741_);
lean_dec(v_fst_1729_);
if (lean_obj_tag(v_one_x3f_1741_) == 1)
{
lean_object* v_val_1742_; lean_object* v___x_1744_; 
lean_dec(v___f_1726_);
lean_dec(v_toBind_1725_);
lean_dec(v_inst_1724_);
v_val_1742_ = lean_ctor_get(v_one_x3f_1741_, 0);
lean_inc(v_val_1742_);
lean_dec_ref_known(v_one_x3f_1741_, 1);
if (v_isShared_1733_ == 0)
{
lean_ctor_set(v___x_1732_, 0, v_val_1742_);
v___x_1744_ = v___x_1732_;
goto v_reusejp_1743_;
}
else
{
lean_object* v_reuseFailAlloc_1746_; 
v_reuseFailAlloc_1746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1746_, 0, v_val_1742_);
lean_ctor_set(v_reuseFailAlloc_1746_, 1, v_snd_1730_);
v___x_1744_ = v_reuseFailAlloc_1746_;
goto v_reusejp_1743_;
}
v_reusejp_1743_:
{
lean_object* v___x_1745_; 
v___x_1745_ = lean_apply_2(v_toPure_1723_, lean_box(0), v___x_1744_);
return v___x_1745_;
}
}
else
{
lean_dec(v_one_x3f_1741_);
lean_del_object(v___x_1732_);
if (v_isNat_1727_ == 0)
{
uint8_t v___x_1747_; 
v___x_1747_ = lean_uint8_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__1, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__1);
if (v___x_1747_ == 0)
{
lean_object* v___x_1748_; 
v___x_1748_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__13, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__13_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__13);
v___y_1735_ = v___x_1748_;
goto v___jp_1734_;
}
else
{
lean_object* v___x_1749_; 
v___x_1749_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__15, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__15_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__15);
v___y_1735_ = v___x_1749_;
goto v___jp_1734_;
}
}
else
{
lean_object* v___x_1750_; 
v___x_1750_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__16, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__16_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__16);
v___y_1735_ = v___x_1750_;
goto v___jp_1734_;
}
}
v___jp_1734_:
{
lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___f_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; 
lean_inc_ref(v___y_1735_);
v___x_1736_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed), 8, 1);
lean_closure_set(v___x_1736_, 0, v___y_1735_);
v___x_1737_ = lean_apply_2(v_inst_1724_, lean_box(0), v___x_1736_);
v___f_1738_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_1738_, 0, v_snd_1730_);
lean_closure_set(v___f_1738_, 1, v_toPure_1723_);
lean_inc(v_toBind_1725_);
v___x_1739_ = lean_apply_4(v_toBind_1725_, lean_box(0), lean_box(0), v___x_1737_, v___f_1738_);
v___x_1740_ = lean_apply_4(v_toBind_1725_, lean_box(0), lean_box(0), v___x_1739_, v___f_1726_);
return v___x_1740_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___boxed(lean_object* v_toPure_1752_, lean_object* v_inst_1753_, lean_object* v_toBind_1754_, lean_object* v___f_1755_, lean_object* v_isNat_1756_, lean_object* v_____x_1757_){
_start:
{
uint8_t v_isNat_boxed_1758_; lean_object* v_res_1759_; 
v_isNat_boxed_1758_ = lean_unbox(v_isNat_1756_);
v_res_1759_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3(v_toPure_1752_, v_inst_1753_, v_toBind_1754_, v___f_1755_, v_isNat_boxed_1758_, v_____x_1757_);
return v_res_1759_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg(lean_object* v_inst_1760_, lean_object* v_inst_1761_, uint8_t v_isNat_1762_, lean_object* v_a_1763_){
_start:
{
lean_object* v_toApplicative_1764_; lean_object* v_toBind_1765_; lean_object* v___x_1767_; uint8_t v_isShared_1768_; uint8_t v_isSharedCheck_1778_; 
v_toApplicative_1764_ = lean_ctor_get(v_inst_1760_, 0);
v_toBind_1765_ = lean_ctor_get(v_inst_1760_, 1);
v_isSharedCheck_1778_ = !lean_is_exclusive(v_inst_1760_);
if (v_isSharedCheck_1778_ == 0)
{
v___x_1767_ = v_inst_1760_;
v_isShared_1768_ = v_isSharedCheck_1778_;
goto v_resetjp_1766_;
}
else
{
lean_inc(v_toBind_1765_);
lean_inc(v_toApplicative_1764_);
lean_dec(v_inst_1760_);
v___x_1767_ = lean_box(0);
v_isShared_1768_ = v_isSharedCheck_1778_;
goto v_resetjp_1766_;
}
v_resetjp_1766_:
{
lean_object* v_toPure_1769_; lean_object* v___f_1770_; lean_object* v___x_1771_; lean_object* v___f_1772_; lean_object* v___x_1774_; 
v_toPure_1769_ = lean_ctor_get(v_toApplicative_1764_, 1);
lean_inc_n(v_toPure_1769_, 3);
lean_dec_ref(v_toApplicative_1764_);
lean_inc_n(v_toBind_1765_, 2);
v___f_1770_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1770_, 0, v_toPure_1769_);
lean_closure_set(v___f_1770_, 1, v_toBind_1765_);
v___x_1771_ = lean_box(v_isNat_1762_);
v___f_1772_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___boxed), 6, 5);
lean_closure_set(v___f_1772_, 0, v_toPure_1769_);
lean_closure_set(v___f_1772_, 1, v_inst_1761_);
lean_closure_set(v___f_1772_, 2, v_toBind_1765_);
lean_closure_set(v___f_1772_, 3, v___f_1770_);
lean_closure_set(v___f_1772_, 4, v___x_1771_);
lean_inc_ref(v_a_1763_);
if (v_isShared_1768_ == 0)
{
lean_ctor_set(v___x_1767_, 1, v_a_1763_);
lean_ctor_set(v___x_1767_, 0, v_a_1763_);
v___x_1774_ = v___x_1767_;
goto v_reusejp_1773_;
}
else
{
lean_object* v_reuseFailAlloc_1777_; 
v_reuseFailAlloc_1777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1777_, 0, v_a_1763_);
lean_ctor_set(v_reuseFailAlloc_1777_, 1, v_a_1763_);
v___x_1774_ = v_reuseFailAlloc_1777_;
goto v_reusejp_1773_;
}
v_reusejp_1773_:
{
lean_object* v___x_1775_; lean_object* v___x_1776_; 
v___x_1775_ = lean_apply_2(v_toPure_1769_, lean_box(0), v___x_1774_);
v___x_1776_ = lean_apply_4(v_toBind_1765_, lean_box(0), lean_box(0), v___x_1775_, v___f_1772_);
return v___x_1776_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___boxed(lean_object* v_inst_1779_, lean_object* v_inst_1780_, lean_object* v_isNat_1781_, lean_object* v_a_1782_){
_start:
{
uint8_t v_isNat_boxed_1783_; lean_object* v_res_1784_; 
v_isNat_boxed_1783_ = lean_unbox(v_isNat_1781_);
v_res_1784_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg(v_inst_1779_, v_inst_1780_, v_isNat_boxed_1783_, v_a_1782_);
return v_res_1784_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne(lean_object* v_m_1785_, lean_object* v_inst_1786_, lean_object* v_inst_1787_, uint8_t v_isNat_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_){
_start:
{
lean_object* v___x_1791_; 
v___x_1791_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg(v_inst_1786_, v_inst_1787_, v_isNat_1788_, v_a_1790_);
return v___x_1791_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___boxed(lean_object* v_m_1792_, lean_object* v_inst_1793_, lean_object* v_inst_1794_, lean_object* v_isNat_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_){
_start:
{
uint8_t v_isNat_boxed_1798_; lean_object* v_res_1799_; 
v_isNat_boxed_1798_ = lean_unbox(v_isNat_1795_);
v_res_1799_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne(v_m_1792_, v_inst_1793_, v_inst_1794_, v_isNat_boxed_1798_, v_a_1796_, v_a_1797_);
lean_dec_ref(v_a_1796_);
return v_res_1799_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__0(lean_object* v_toPure_1800_, lean_object* v_val_1801_, lean_object* v_____x_1802_){
_start:
{
lean_object* v_fst_1803_; lean_object* v_snd_1804_; lean_object* v___x_1806_; uint8_t v_isShared_1807_; uint8_t v_isSharedCheck_1817_; 
v_fst_1803_ = lean_ctor_get(v_____x_1802_, 0);
v_snd_1804_ = lean_ctor_get(v_____x_1802_, 1);
v_isSharedCheck_1817_ = !lean_is_exclusive(v_____x_1802_);
if (v_isSharedCheck_1817_ == 0)
{
v___x_1806_ = v_____x_1802_;
v_isShared_1807_ = v_isSharedCheck_1817_;
goto v_resetjp_1805_;
}
else
{
lean_inc(v_snd_1804_);
lean_inc(v_fst_1803_);
lean_dec(v_____x_1802_);
v___x_1806_ = lean_box(0);
v_isShared_1807_ = v_isSharedCheck_1817_;
goto v_resetjp_1805_;
}
v_resetjp_1805_:
{
lean_object* v___y_1809_; uint8_t v___x_1814_; 
v___x_1814_ = lean_unbox(v_fst_1803_);
lean_dec(v_fst_1803_);
if (v___x_1814_ == 0)
{
lean_object* v___x_1815_; 
lean_dec(v_val_1801_);
v___x_1815_ = lean_box(0);
v___y_1809_ = v___x_1815_;
goto v___jp_1808_;
}
else
{
lean_object* v___x_1816_; 
v___x_1816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1816_, 0, v_val_1801_);
v___y_1809_ = v___x_1816_;
goto v___jp_1808_;
}
v___jp_1808_:
{
lean_object* v___x_1811_; 
if (v_isShared_1807_ == 0)
{
lean_ctor_set(v___x_1806_, 0, v___y_1809_);
v___x_1811_ = v___x_1806_;
goto v_reusejp_1810_;
}
else
{
lean_object* v_reuseFailAlloc_1813_; 
v_reuseFailAlloc_1813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1813_, 0, v___y_1809_);
lean_ctor_set(v_reuseFailAlloc_1813_, 1, v_snd_1804_);
v___x_1811_ = v_reuseFailAlloc_1813_;
goto v_reusejp_1810_;
}
v_reusejp_1810_:
{
lean_object* v___x_1812_; 
v___x_1812_ = lean_apply_2(v_toPure_1800_, lean_box(0), v___x_1811_);
return v___x_1812_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1(lean_object* v_a_1818_, lean_object* v_toPure_1819_, uint8_t v_a_1820_){
_start:
{
lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; 
v___x_1821_ = lean_box(v_a_1820_);
v___x_1822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1822_, 0, v___x_1821_);
lean_ctor_set(v___x_1822_, 1, v_a_1818_);
v___x_1823_ = lean_apply_2(v_toPure_1819_, lean_box(0), v___x_1822_);
return v___x_1823_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1___boxed(lean_object* v_a_1824_, lean_object* v_toPure_1825_, lean_object* v_a_1826_){
_start:
{
uint8_t v_a_boxed_1827_; lean_object* v_res_1828_; 
v_a_boxed_1827_ = lean_unbox(v_a_1826_);
v_res_1828_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1(v_a_1824_, v_toPure_1825_, v_a_boxed_1827_);
return v_res_1828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg(lean_object* v_inst_1832_, lean_object* v_inst_1833_, lean_object* v_e_1834_, lean_object* v_a_1835_){
_start:
{
lean_object* v___y_1837_; lean_object* v___y_1851_; lean_object* v___x_1864_; uint8_t v___x_1865_; 
v___x_1864_ = l_Lean_Expr_cleanupAnnotations(v_e_1834_);
v___x_1865_ = l_Lean_Expr_isApp(v___x_1864_);
if (v___x_1865_ == 0)
{
lean_dec_ref(v___x_1864_);
lean_dec(v_inst_1833_);
v___y_1837_ = v_a_1835_;
goto v___jp_1836_;
}
else
{
lean_object* v___x_1866_; uint8_t v___x_1867_; 
v___x_1866_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1864_);
v___x_1867_ = l_Lean_Expr_isApp(v___x_1866_);
if (v___x_1867_ == 0)
{
lean_dec_ref(v___x_1866_);
lean_dec_ref(v___x_1864_);
lean_dec(v_inst_1833_);
v___y_1837_ = v_a_1835_;
goto v___jp_1836_;
}
else
{
lean_object* v___x_1868_; uint8_t v___x_1869_; 
v___x_1868_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1866_);
v___x_1869_ = l_Lean_Expr_isApp(v___x_1868_);
if (v___x_1869_ == 0)
{
lean_dec_ref(v___x_1868_);
lean_dec_ref(v___x_1866_);
lean_dec_ref(v___x_1864_);
lean_dec(v_inst_1833_);
v___y_1837_ = v_a_1835_;
goto v___jp_1836_;
}
else
{
lean_object* v___x_1870_; lean_object* v___x_1871_; uint8_t v___x_1872_; 
v___x_1870_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1868_);
v___x_1871_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22));
v___x_1872_ = l_Lean_Expr_isConstOf(v___x_1870_, v___x_1871_);
lean_dec_ref(v___x_1870_);
if (v___x_1872_ == 0)
{
lean_dec_ref(v___x_1868_);
lean_dec_ref(v___x_1866_);
lean_dec_ref(v___x_1864_);
lean_dec(v_inst_1833_);
v___y_1837_ = v_a_1835_;
goto v___jp_1836_;
}
else
{
lean_object* v_arg_1873_; 
v_arg_1873_ = lean_ctor_get(v___x_1866_, 1);
lean_inc_ref(v_arg_1873_);
lean_dec_ref(v___x_1866_);
if (lean_ptr_tag(v_arg_1873_) == 9)
{
lean_object* v_a_1874_; 
v_a_1874_ = lean_ctor_get(v_arg_1873_, 0);
lean_inc_ref(v_a_1874_);
lean_dec_ref_known(v_arg_1873_, 1);
if (lean_ptr_tag(v_a_1874_) == 0)
{
lean_object* v_val_1875_; lean_object* v_arg_1876_; lean_object* v_arg_1877_; lean_object* v___x_1878_; uint8_t v___x_1879_; 
v_val_1875_ = lean_ctor_get(v_a_1874_, 0);
lean_inc(v_val_1875_);
lean_dec_ref_known(v_a_1874_, 1);
v_arg_1876_ = lean_ctor_get(v___x_1864_, 1);
lean_inc_ref(v_arg_1876_);
lean_dec_ref(v___x_1864_);
v_arg_1877_ = lean_ctor_get(v___x_1868_, 1);
lean_inc_ref(v_arg_1877_);
lean_dec_ref(v___x_1868_);
v___x_1878_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_1879_ = l_Lean_Expr_isConstOf(v_arg_1877_, v___x_1878_);
if (v___x_1879_ == 0)
{
lean_object* v___x_1880_; uint8_t v___x_1881_; 
v___x_1880_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5));
v___x_1881_ = l_Lean_Expr_isConstOf(v_arg_1877_, v___x_1880_);
lean_dec_ref(v_arg_1877_);
if (v___x_1881_ == 0)
{
lean_object* v_toApplicative_1882_; lean_object* v___x_1884_; uint8_t v_isShared_1885_; uint8_t v_isSharedCheck_1892_; 
lean_dec_ref(v_arg_1876_);
lean_dec(v_val_1875_);
lean_dec(v_inst_1833_);
v_toApplicative_1882_ = lean_ctor_get(v_inst_1832_, 0);
v_isSharedCheck_1892_ = !lean_is_exclusive(v_inst_1832_);
if (v_isSharedCheck_1892_ == 0)
{
lean_object* v_unused_1893_; 
v_unused_1893_ = lean_ctor_get(v_inst_1832_, 1);
lean_dec(v_unused_1893_);
v___x_1884_ = v_inst_1832_;
v_isShared_1885_ = v_isSharedCheck_1892_;
goto v_resetjp_1883_;
}
else
{
lean_inc(v_toApplicative_1882_);
lean_dec(v_inst_1832_);
v___x_1884_ = lean_box(0);
v_isShared_1885_ = v_isSharedCheck_1892_;
goto v_resetjp_1883_;
}
v_resetjp_1883_:
{
lean_object* v_toPure_1886_; lean_object* v___x_1887_; lean_object* v___x_1889_; 
v_toPure_1886_ = lean_ctor_get(v_toApplicative_1882_, 1);
lean_inc(v_toPure_1886_);
lean_dec_ref(v_toApplicative_1882_);
v___x_1887_ = lean_box(0);
if (v_isShared_1885_ == 0)
{
lean_ctor_set(v___x_1884_, 1, v_a_1835_);
lean_ctor_set(v___x_1884_, 0, v___x_1887_);
v___x_1889_ = v___x_1884_;
goto v_reusejp_1888_;
}
else
{
lean_object* v_reuseFailAlloc_1891_; 
v_reuseFailAlloc_1891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1891_, 0, v___x_1887_);
lean_ctor_set(v_reuseFailAlloc_1891_, 1, v_a_1835_);
v___x_1889_ = v_reuseFailAlloc_1891_;
goto v_reusejp_1888_;
}
v_reusejp_1888_:
{
lean_object* v___x_1890_; 
v___x_1890_ = lean_apply_2(v_toPure_1886_, lean_box(0), v___x_1889_);
return v___x_1890_;
}
}
}
else
{
lean_object* v_toApplicative_1894_; lean_object* v_toBind_1895_; lean_object* v_toPure_1896_; lean_object* v___f_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___f_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; 
v_toApplicative_1894_ = lean_ctor_get(v_inst_1832_, 0);
lean_inc_ref(v_toApplicative_1894_);
v_toBind_1895_ = lean_ctor_get(v_inst_1832_, 1);
lean_inc_n(v_toBind_1895_, 2);
lean_dec_ref(v_inst_1832_);
v_toPure_1896_ = lean_ctor_get(v_toApplicative_1894_, 1);
lean_inc_n(v_toPure_1896_, 2);
lean_dec_ref(v_toApplicative_1894_);
v___f_1897_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1897_, 0, v_toPure_1896_);
lean_closure_set(v___f_1897_, 1, v_val_1875_);
v___x_1898_ = lean_alloc_closure((void*)(l_Lean_Meta_Structural_isInstOfNatInt___boxed), 6, 1);
lean_closure_set(v___x_1898_, 0, v_arg_1876_);
v___x_1899_ = lean_apply_2(v_inst_1833_, lean_box(0), v___x_1898_);
v___f_1900_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_1900_, 0, v_a_1835_);
lean_closure_set(v___f_1900_, 1, v_toPure_1896_);
v___x_1901_ = lean_apply_4(v_toBind_1895_, lean_box(0), lean_box(0), v___x_1899_, v___f_1900_);
v___x_1902_ = lean_apply_4(v_toBind_1895_, lean_box(0), lean_box(0), v___x_1901_, v___f_1897_);
return v___x_1902_;
}
}
else
{
lean_object* v_toApplicative_1903_; lean_object* v_toBind_1904_; lean_object* v_toPure_1905_; lean_object* v___f_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___f_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; 
lean_dec_ref(v_arg_1877_);
v_toApplicative_1903_ = lean_ctor_get(v_inst_1832_, 0);
lean_inc_ref(v_toApplicative_1903_);
v_toBind_1904_ = lean_ctor_get(v_inst_1832_, 1);
lean_inc_n(v_toBind_1904_, 2);
lean_dec_ref(v_inst_1832_);
v_toPure_1905_ = lean_ctor_get(v_toApplicative_1903_, 1);
lean_inc_n(v_toPure_1905_, 2);
lean_dec_ref(v_toApplicative_1903_);
v___f_1906_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1906_, 0, v_toPure_1905_);
lean_closure_set(v___f_1906_, 1, v_val_1875_);
v___x_1907_ = lean_alloc_closure((void*)(l_Lean_Meta_Structural_isInstOfNatNat___boxed), 6, 1);
lean_closure_set(v___x_1907_, 0, v_arg_1876_);
v___x_1908_ = lean_apply_2(v_inst_1833_, lean_box(0), v___x_1907_);
v___f_1909_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_1909_, 0, v_a_1835_);
lean_closure_set(v___f_1909_, 1, v_toPure_1905_);
v___x_1910_ = lean_apply_4(v_toBind_1904_, lean_box(0), lean_box(0), v___x_1908_, v___f_1909_);
v___x_1911_ = lean_apply_4(v_toBind_1904_, lean_box(0), lean_box(0), v___x_1910_, v___f_1906_);
return v___x_1911_;
}
}
else
{
lean_dec_ref(v_a_1874_);
lean_dec_ref(v___x_1868_);
lean_dec_ref(v___x_1864_);
lean_dec(v_inst_1833_);
v___y_1851_ = v_a_1835_;
goto v___jp_1850_;
}
}
else
{
lean_dec_ref(v_arg_1873_);
lean_dec_ref(v___x_1868_);
lean_dec_ref(v___x_1864_);
lean_dec(v_inst_1833_);
v___y_1851_ = v_a_1835_;
goto v___jp_1850_;
}
}
}
}
}
v___jp_1836_:
{
lean_object* v_toApplicative_1838_; lean_object* v___x_1840_; uint8_t v_isShared_1841_; uint8_t v_isSharedCheck_1848_; 
v_toApplicative_1838_ = lean_ctor_get(v_inst_1832_, 0);
v_isSharedCheck_1848_ = !lean_is_exclusive(v_inst_1832_);
if (v_isSharedCheck_1848_ == 0)
{
lean_object* v_unused_1849_; 
v_unused_1849_ = lean_ctor_get(v_inst_1832_, 1);
lean_dec(v_unused_1849_);
v___x_1840_ = v_inst_1832_;
v_isShared_1841_ = v_isSharedCheck_1848_;
goto v_resetjp_1839_;
}
else
{
lean_inc(v_toApplicative_1838_);
lean_dec(v_inst_1832_);
v___x_1840_ = lean_box(0);
v_isShared_1841_ = v_isSharedCheck_1848_;
goto v_resetjp_1839_;
}
v_resetjp_1839_:
{
lean_object* v_toPure_1842_; lean_object* v___x_1843_; lean_object* v___x_1845_; 
v_toPure_1842_ = lean_ctor_get(v_toApplicative_1838_, 1);
lean_inc(v_toPure_1842_);
lean_dec_ref(v_toApplicative_1838_);
v___x_1843_ = lean_box(0);
if (v_isShared_1841_ == 0)
{
lean_ctor_set(v___x_1840_, 1, v___y_1837_);
lean_ctor_set(v___x_1840_, 0, v___x_1843_);
v___x_1845_ = v___x_1840_;
goto v_reusejp_1844_;
}
else
{
lean_object* v_reuseFailAlloc_1847_; 
v_reuseFailAlloc_1847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1847_, 0, v___x_1843_);
lean_ctor_set(v_reuseFailAlloc_1847_, 1, v___y_1837_);
v___x_1845_ = v_reuseFailAlloc_1847_;
goto v_reusejp_1844_;
}
v_reusejp_1844_:
{
lean_object* v___x_1846_; 
v___x_1846_ = lean_apply_2(v_toPure_1842_, lean_box(0), v___x_1845_);
return v___x_1846_;
}
}
}
v___jp_1850_:
{
lean_object* v_toApplicative_1852_; lean_object* v___x_1854_; uint8_t v_isShared_1855_; uint8_t v_isSharedCheck_1862_; 
v_toApplicative_1852_ = lean_ctor_get(v_inst_1832_, 0);
v_isSharedCheck_1862_ = !lean_is_exclusive(v_inst_1832_);
if (v_isSharedCheck_1862_ == 0)
{
lean_object* v_unused_1863_; 
v_unused_1863_ = lean_ctor_get(v_inst_1832_, 1);
lean_dec(v_unused_1863_);
v___x_1854_ = v_inst_1832_;
v_isShared_1855_ = v_isSharedCheck_1862_;
goto v_resetjp_1853_;
}
else
{
lean_inc(v_toApplicative_1852_);
lean_dec(v_inst_1832_);
v___x_1854_ = lean_box(0);
v_isShared_1855_ = v_isSharedCheck_1862_;
goto v_resetjp_1853_;
}
v_resetjp_1853_:
{
lean_object* v_toPure_1856_; lean_object* v___x_1857_; lean_object* v___x_1859_; 
v_toPure_1856_ = lean_ctor_get(v_toApplicative_1852_, 1);
lean_inc(v_toPure_1856_);
lean_dec_ref(v_toApplicative_1852_);
v___x_1857_ = lean_box(0);
if (v_isShared_1855_ == 0)
{
lean_ctor_set(v___x_1854_, 1, v___y_1851_);
lean_ctor_set(v___x_1854_, 0, v___x_1857_);
v___x_1859_ = v___x_1854_;
goto v_reusejp_1858_;
}
else
{
lean_object* v_reuseFailAlloc_1861_; 
v_reuseFailAlloc_1861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1861_, 0, v___x_1857_);
lean_ctor_set(v_reuseFailAlloc_1861_, 1, v___y_1851_);
v___x_1859_ = v_reuseFailAlloc_1861_;
goto v_reusejp_1858_;
}
v_reusejp_1858_:
{
lean_object* v___x_1860_; 
v___x_1860_ = lean_apply_2(v_toPure_1856_, lean_box(0), v___x_1859_);
return v___x_1860_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___boxed(lean_object* v_inst_1912_, lean_object* v_inst_1913_, lean_object* v_e_1914_, lean_object* v_a_1915_){
_start:
{
lean_object* v_res_1916_; 
v_res_1916_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg(v_inst_1912_, v_inst_1913_, v_e_1914_, v_a_1915_);
lean_dec_ref(v_e_1914_);
return v_res_1916_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f(lean_object* v_m_1917_, lean_object* v_inst_1918_, lean_object* v_inst_1919_, lean_object* v_e_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_){
_start:
{
lean_object* v___x_1923_; 
v___x_1923_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg(v_inst_1918_, v_inst_1919_, v_e_1920_, v_a_1922_);
return v___x_1923_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___boxed(lean_object* v_m_1924_, lean_object* v_inst_1925_, lean_object* v_inst_1926_, lean_object* v_e_1927_, lean_object* v_a_1928_, lean_object* v_a_1929_){
_start:
{
lean_object* v_res_1930_; 
v_res_1930_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f(v_m_1924_, v_inst_1925_, v_inst_1926_, v_e_1927_, v_a_1928_, v_a_1929_);
lean_dec_ref(v_a_1928_);
lean_dec_ref(v_e_1927_);
return v_res_1930_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted(lean_object* v_e_1931_){
_start:
{
lean_object* v___x_1932_; lean_object* v___x_1933_; uint8_t v___x_1934_; 
v___x_1932_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31));
v___x_1933_ = lean_unsigned_to_nat(6u);
v___x_1934_ = l_Lean_Expr_isAppOfArity(v_e_1931_, v___x_1932_, v___x_1933_);
if (v___x_1934_ == 0)
{
lean_object* v___x_1935_; uint8_t v___x_1936_; 
v___x_1935_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6));
v___x_1936_ = l_Lean_Expr_isAppOfArity(v_e_1931_, v___x_1935_, v___x_1933_);
if (v___x_1936_ == 0)
{
lean_object* v___x_1937_; lean_object* v___x_1938_; uint8_t v___x_1939_; 
v___x_1937_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_1938_ = lean_unsigned_to_nat(3u);
v___x_1939_ = l_Lean_Expr_isAppOfArity(v_e_1931_, v___x_1937_, v___x_1938_);
if (v___x_1939_ == 0)
{
lean_object* v___x_1940_; uint8_t v___x_1941_; 
v___x_1940_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6));
v___x_1941_ = l_Lean_Expr_isAppOfArity(v_e_1931_, v___x_1940_, v___x_1933_);
if (v___x_1941_ == 0)
{
lean_object* v___x_1942_; uint8_t v___x_1943_; 
v___x_1942_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22));
v___x_1943_ = l_Lean_Expr_isAppOfArity(v_e_1931_, v___x_1942_, v___x_1938_);
if (v___x_1943_ == 0)
{
lean_object* v___x_1944_; lean_object* v___x_1945_; uint8_t v___x_1946_; 
v___x_1944_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__43));
v___x_1945_ = lean_unsigned_to_nat(2u);
v___x_1946_ = l_Lean_Expr_isAppOfArity(v_e_1931_, v___x_1944_, v___x_1945_);
return v___x_1946_;
}
else
{
return v___x_1943_;
}
}
else
{
return v___x_1941_;
}
}
else
{
return v___x_1939_;
}
}
else
{
return v___x_1936_;
}
}
else
{
return v___x_1934_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted___boxed(lean_object* v_e_1947_){
_start:
{
uint8_t v_res_1948_; lean_object* v_r_1949_; 
v_res_1948_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted(v_e_1947_);
lean_dec_ref(v_e_1947_);
v_r_1949_ = lean_box(v_res_1948_);
return v_r_1949_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg(lean_object* v_e_1950_, lean_object* v_fa_1951_, lean_object* v_f_1952_, lean_object* v_a_1953_, lean_object* v_b_1954_, lean_object* v_ra_1955_, lean_object* v_rb_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_){
_start:
{
lean_object* v___x_1964_; 
lean_inc_ref(v_fa_1951_);
v___x_1964_ = l_Lean_Meta_Sym_Simp_mkCongrArg___redArg(v_fa_1951_, v_f_1952_, v_a_1953_, v_ra_1955_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
if (lean_ptr_tag(v___x_1964_) == 0)
{
lean_object* v_a_1965_; lean_object* v___x_1966_; 
v_a_1965_ = lean_ctor_get(v___x_1964_, 0);
lean_inc(v_a_1965_);
lean_dec_ref_known(v___x_1964_, 1);
v___x_1966_ = l_Lean_Meta_Sym_Simp_mkCongr___redArg(v_e_1950_, v_fa_1951_, v_b_1954_, v_a_1965_, v_rb_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
return v___x_1966_;
}
else
{
lean_dec_ref(v_rb_1956_);
lean_dec_ref(v_b_1954_);
lean_dec_ref(v_fa_1951_);
lean_dec_ref(v_e_1950_);
return v___x_1964_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg___boxed(lean_object* v_e_1967_, lean_object* v_fa_1968_, lean_object* v_f_1969_, lean_object* v_a_1970_, lean_object* v_b_1971_, lean_object* v_ra_1972_, lean_object* v_rb_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_){
_start:
{
lean_object* v_res_1981_; 
v_res_1981_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg(v_e_1967_, v_fa_1968_, v_f_1969_, v_a_1970_, v_b_1971_, v_ra_1972_, v_rb_1973_, v_a_1974_, v_a_1975_, v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_);
lean_dec(v_a_1979_);
lean_dec_ref(v_a_1978_);
lean_dec(v_a_1977_);
lean_dec_ref(v_a_1976_);
lean_dec(v_a_1975_);
lean_dec_ref(v_a_1974_);
return v_res_1981_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin(lean_object* v_e_1982_, lean_object* v_fa_1983_, lean_object* v_f_1984_, lean_object* v_a_1985_, lean_object* v_b_1986_, lean_object* v_ra_1987_, lean_object* v_rb_1988_, lean_object* v_h_u2081_1989_, lean_object* v_h_u2082_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_){
_start:
{
lean_object* v___x_1998_; 
v___x_1998_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg(v_e_1982_, v_fa_1983_, v_f_1984_, v_a_1985_, v_b_1986_, v_ra_1987_, v_rb_1988_, v_a_1991_, v_a_1992_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_);
return v___x_1998_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___boxed(lean_object* v_e_1999_, lean_object* v_fa_2000_, lean_object* v_f_2001_, lean_object* v_a_2002_, lean_object* v_b_2003_, lean_object* v_ra_2004_, lean_object* v_rb_2005_, lean_object* v_h_u2081_2006_, lean_object* v_h_u2082_2007_, lean_object* v_a_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_){
_start:
{
lean_object* v_res_2015_; 
v_res_2015_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin(v_e_1999_, v_fa_2000_, v_f_2001_, v_a_2002_, v_b_2003_, v_ra_2004_, v_rb_2005_, v_h_u2081_2006_, v_h_u2082_2007_, v_a_2008_, v_a_2009_, v_a_2010_, v_a_2011_, v_a_2012_, v_a_2013_);
lean_dec(v_a_2013_);
lean_dec_ref(v_a_2012_);
lean_dec(v_a_2011_);
lean_dec_ref(v_a_2010_);
lean_dec(v_a_2009_);
lean_dec_ref(v_a_2008_);
return v_res_2015_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly_go(lean_object* v_mod_2016_, lean_object* v_term_2017_, lean_object* v_a_2018_){
_start:
{
if (!lean_is_scalar(v_a_2018_))
{
lean_object* v_p_2022_; 
v_p_2022_ = lean_ctor_get(v_a_2018_, 2);
if (lean_obj_tag(v_p_2022_) == 0)
{
lean_object* v_k_2023_; lean_object* v_v_2024_; lean_object* v___x_2025_; 
lean_dec_ref(v_mod_2016_);
v_k_2023_ = lean_ctor_get(v_a_2018_, 0);
lean_inc(v_k_2023_);
v_v_2024_ = lean_ctor_get(v_a_2018_, 1);
lean_inc(v_v_2024_);
lean_dec_ref_known(v_a_2018_, 3);
v___x_2025_ = lean_apply_2(v_term_2017_, v_k_2023_, v_v_2024_);
return v___x_2025_;
}
else
{
lean_object* v_k_2026_; lean_object* v_v_2027_; lean_object* v___x_2028_; lean_object* v_fst_2029_; lean_object* v_snd_2030_; lean_object* v___x_2032_; uint8_t v_isShared_2033_; uint8_t v_isSharedCheck_2049_; 
lean_inc(v_p_2022_);
v_k_2026_ = lean_ctor_get(v_a_2018_, 0);
lean_inc(v_k_2026_);
v_v_2027_ = lean_ctor_get(v_a_2018_, 1);
lean_inc(v_v_2027_);
lean_dec_ref_known(v_a_2018_, 3);
lean_inc_ref(v_term_2017_);
v___x_2028_ = lean_apply_2(v_term_2017_, v_k_2026_, v_v_2027_);
v_fst_2029_ = lean_ctor_get(v___x_2028_, 0);
v_snd_2030_ = lean_ctor_get(v___x_2028_, 1);
v_isSharedCheck_2049_ = !lean_is_exclusive(v___x_2028_);
if (v_isSharedCheck_2049_ == 0)
{
v___x_2032_ = v___x_2028_;
v_isShared_2033_ = v_isSharedCheck_2049_;
goto v_resetjp_2031_;
}
else
{
lean_inc(v_snd_2030_);
lean_inc(v_fst_2029_);
lean_dec(v___x_2028_);
v___x_2032_ = lean_box(0);
v_isShared_2033_ = v_isSharedCheck_2049_;
goto v_resetjp_2031_;
}
v_resetjp_2031_:
{
lean_object* v___x_2034_; lean_object* v_fst_2035_; lean_object* v_snd_2036_; lean_object* v___x_2038_; uint8_t v_isShared_2039_; uint8_t v_isSharedCheck_2048_; 
lean_inc_ref(v_mod_2016_);
v___x_2034_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly_go(v_mod_2016_, v_term_2017_, v_p_2022_);
v_fst_2035_ = lean_ctor_get(v___x_2034_, 0);
v_snd_2036_ = lean_ctor_get(v___x_2034_, 1);
v_isSharedCheck_2048_ = !lean_is_exclusive(v___x_2034_);
if (v_isSharedCheck_2048_ == 0)
{
v___x_2038_ = v___x_2034_;
v_isShared_2039_ = v_isSharedCheck_2048_;
goto v_resetjp_2037_;
}
else
{
lean_inc(v_snd_2036_);
lean_inc(v_fst_2035_);
lean_dec(v___x_2034_);
v___x_2038_ = lean_box(0);
v_isShared_2039_ = v_isSharedCheck_2048_;
goto v_resetjp_2037_;
}
v_resetjp_2037_:
{
lean_object* v_addFn_2040_; lean_object* v___x_2042_; 
v_addFn_2040_ = lean_ctor_get(v_mod_2016_, 4);
lean_inc_ref(v_addFn_2040_);
lean_dec_ref(v_mod_2016_);
if (v_isShared_2033_ == 0)
{
lean_ctor_set_tag(v___x_2032_, 2);
lean_ctor_set(v___x_2032_, 1, v_fst_2035_);
v___x_2042_ = v___x_2032_;
goto v_reusejp_2041_;
}
else
{
lean_object* v_reuseFailAlloc_2047_; 
v_reuseFailAlloc_2047_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2047_, 0, v_fst_2029_);
lean_ctor_set(v_reuseFailAlloc_2047_, 1, v_fst_2035_);
v___x_2042_ = v_reuseFailAlloc_2047_;
goto v_reusejp_2041_;
}
v_reusejp_2041_:
{
lean_object* v___x_2043_; lean_object* v___x_2045_; 
v___x_2043_ = l_Lean_mkAppB(v_addFn_2040_, v_snd_2030_, v_snd_2036_);
if (v_isShared_2039_ == 0)
{
lean_ctor_set(v___x_2038_, 1, v___x_2043_);
lean_ctor_set(v___x_2038_, 0, v___x_2042_);
v___x_2045_ = v___x_2038_;
goto v_reusejp_2044_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v___x_2042_);
lean_ctor_set(v_reuseFailAlloc_2046_, 1, v___x_2043_);
v___x_2045_ = v_reuseFailAlloc_2046_;
goto v_reusejp_2044_;
}
v_reusejp_2044_:
{
return v___x_2045_;
}
}
}
}
}
}
else
{
lean_object* v_zeroNum_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; 
lean_dec_ref(v_term_2017_);
v_zeroNum_2019_ = lean_ctor_get(v_mod_2016_, 6);
lean_inc_ref(v_zeroNum_2019_);
lean_dec_ref(v_mod_2016_);
v___x_2020_ = lean_box(0);
v___x_2021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2021_, 0, v___x_2020_);
lean_ctor_set(v___x_2021_, 1, v_zeroNum_2019_);
return v___x_2021_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly___lam__0(lean_object* v_mod_2050_, lean_object* v___x_2051_, lean_object* v_vars_2052_, lean_object* v_one_x3f_2053_, lean_object* v_k_2054_, lean_object* v_x_2055_){
_start:
{
lean_object* v_type_2056_; uint8_t v_integers_2057_; lean_object* v_natSMulFn_2058_; lean_object* v_intSMulFn_x3f_2059_; lean_object* v_a_2060_; lean_object* v___y_2062_; lean_object* v___y_2063_; lean_object* v___y_2064_; lean_object* v___y_2068_; lean_object* v___y_2090_; 
v_type_2056_ = lean_ctor_get(v_mod_2050_, 1);
lean_inc_ref(v_type_2056_);
v_integers_2057_ = lean_ctor_get_uint8(v_mod_2050_, sizeof(void*)*11);
v_natSMulFn_2058_ = lean_ctor_get(v_mod_2050_, 5);
lean_inc_ref(v_natSMulFn_2058_);
v_intSMulFn_x3f_2059_ = lean_ctor_get(v_mod_2050_, 10);
lean_inc(v_intSMulFn_x3f_2059_);
lean_dec_ref(v_mod_2050_);
v_a_2060_ = lean_array_get_borrowed(v___x_2051_, v_vars_2052_, v_x_2055_);
if (v_integers_2057_ == 0)
{
lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; 
v___x_2113_ = lean_nat_abs(v_k_2054_);
lean_inc(v_x_2055_);
v___x_2114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2114_, 0, v_x_2055_);
v___x_2115_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2115_, 0, v___x_2113_);
lean_ctor_set(v___x_2115_, 1, v___x_2114_);
v___y_2090_ = v___x_2115_;
goto v___jp_2089_;
}
else
{
lean_object* v___x_2116_; lean_object* v___x_2117_; 
lean_inc(v_x_2055_);
v___x_2116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2116_, 0, v_x_2055_);
lean_inc(v_k_2054_);
v___x_2117_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_2117_, 0, v_k_2054_);
lean_ctor_set(v___x_2117_, 1, v___x_2116_);
v___y_2090_ = v___x_2117_;
goto v___jp_2089_;
}
v___jp_2061_:
{
lean_object* v___x_2065_; lean_object* v___x_2066_; 
lean_inc(v_a_2060_);
v___x_2065_ = l_Lean_mkAppB(v___y_2063_, v___y_2064_, v_a_2060_);
v___x_2066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2066_, 0, v___y_2062_);
lean_ctor_set(v___x_2066_, 1, v___x_2065_);
return v___x_2066_;
}
v___jp_2067_:
{
lean_object* v___x_2069_; uint8_t v___x_2070_; 
v___x_2069_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_2070_ = lean_int_dec_eq(v_k_2054_, v___x_2069_);
if (v___x_2070_ == 0)
{
lean_dec(v_x_2055_);
if (!lean_is_scalar(v_intSMulFn_x3f_2059_))
{
lean_object* v_val_2075_; lean_object* v___x_2076_; uint8_t v___x_2077_; 
lean_dec_ref(v_natSMulFn_2058_);
v_val_2075_ = lean_ctor_get(v_intSMulFn_x3f_2059_, 0);
lean_inc(v_val_2075_);
lean_dec_ref_known(v_intSMulFn_x3f_2059_, 1);
v___x_2076_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0);
v___x_2077_ = lean_int_dec_le(v___x_2076_, v_k_2054_);
if (v___x_2077_ == 0)
{
lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; 
v___x_2078_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3);
v___x_2079_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6);
v___x_2080_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9);
v___x_2081_ = lean_int_neg(v_k_2054_);
lean_dec(v_k_2054_);
v___x_2082_ = l_Int_toNat(v___x_2081_);
lean_dec(v___x_2081_);
v___x_2083_ = l_Lean_instToExprInt_mkNat(v___x_2082_);
v___x_2084_ = l_Lean_mkApp3(v___x_2078_, v___x_2079_, v___x_2080_, v___x_2083_);
v___y_2062_ = v___y_2068_;
v___y_2063_ = v_val_2075_;
v___y_2064_ = v___x_2084_;
goto v___jp_2061_;
}
else
{
lean_object* v___x_2085_; lean_object* v___x_2086_; 
v___x_2085_ = l_Int_toNat(v_k_2054_);
lean_dec(v_k_2054_);
v___x_2086_ = l_Lean_instToExprInt_mkNat(v___x_2085_);
v___y_2062_ = v___y_2068_;
v___y_2063_ = v_val_2075_;
v___y_2064_ = v___x_2086_;
goto v___jp_2061_;
}
}
else
{
lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; 
v___x_2071_ = lean_nat_abs(v_k_2054_);
lean_dec(v_k_2054_);
v___x_2072_ = l_Lean_mkNatLit(v___x_2071_);
lean_inc(v_a_2060_);
v___x_2073_ = l_Lean_mkAppB(v_natSMulFn_2058_, v___x_2072_, v_a_2060_);
v___x_2074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2074_, 0, v___y_2068_);
lean_ctor_set(v___x_2074_, 1, v___x_2073_);
return v___x_2074_;
}
}
else
{
lean_object* v___x_2087_; lean_object* v___x_2088_; 
lean_dec(v___y_2068_);
lean_dec(v_intSMulFn_x3f_2059_);
lean_dec_ref(v_natSMulFn_2058_);
lean_dec(v_k_2054_);
v___x_2087_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2087_, 0, v_x_2055_);
lean_inc(v_a_2060_);
v___x_2088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2088_, 0, v___x_2087_);
lean_ctor_set(v___x_2088_, 1, v_a_2060_);
return v___x_2088_;
}
}
v___jp_2089_:
{
if (!lean_is_scalar(v_one_x3f_2053_))
{
lean_object* v_val_2091_; size_t v___x_2092_; size_t v___x_2093_; uint8_t v___x_2094_; 
v_val_2091_ = lean_ctor_get(v_one_x3f_2053_, 0);
v___x_2092_ = lean_ptr_addr(v_val_2091_);
v___x_2093_ = lean_ptr_addr(v_a_2060_);
v___x_2094_ = lean_usize_dec_eq(v___x_2092_, v___x_2093_);
if (v___x_2094_ == 0)
{
lean_dec_ref(v_type_2056_);
v___y_2068_ = v___y_2090_;
goto v___jp_2067_;
}
else
{
lean_object* v___x_2095_; uint8_t v___x_2096_; 
lean_dec(v_intSMulFn_x3f_2059_);
lean_dec_ref(v_natSMulFn_2058_);
lean_dec(v_x_2055_);
v___x_2095_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_2096_ = l_Lean_Expr_isConstOf(v_type_2056_, v___x_2095_);
lean_dec_ref(v_type_2056_);
if (v___x_2096_ == 0)
{
lean_object* v___x_2097_; uint8_t v___x_2098_; 
v___x_2097_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0);
v___x_2098_ = lean_int_dec_le(v___x_2097_, v_k_2054_);
if (v___x_2098_ == 0)
{
lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; 
v___x_2099_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3);
v___x_2100_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6);
v___x_2101_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9);
v___x_2102_ = lean_int_neg(v_k_2054_);
lean_dec(v_k_2054_);
v___x_2103_ = l_Int_toNat(v___x_2102_);
lean_dec(v___x_2102_);
v___x_2104_ = l_Lean_instToExprInt_mkNat(v___x_2103_);
v___x_2105_ = l_Lean_mkApp3(v___x_2099_, v___x_2100_, v___x_2101_, v___x_2104_);
v___x_2106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2106_, 0, v___y_2090_);
lean_ctor_set(v___x_2106_, 1, v___x_2105_);
return v___x_2106_;
}
else
{
lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; 
v___x_2107_ = l_Int_toNat(v_k_2054_);
lean_dec(v_k_2054_);
v___x_2108_ = l_Lean_instToExprInt_mkNat(v___x_2107_);
v___x_2109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2109_, 0, v___y_2090_);
lean_ctor_set(v___x_2109_, 1, v___x_2108_);
return v___x_2109_;
}
}
else
{
lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; 
v___x_2110_ = lean_nat_abs(v_k_2054_);
lean_dec(v_k_2054_);
v___x_2111_ = l_Lean_mkNatLit(v___x_2110_);
v___x_2112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2112_, 0, v___y_2090_);
lean_ctor_set(v___x_2112_, 1, v___x_2111_);
return v___x_2112_;
}
}
}
else
{
lean_dec_ref(v_type_2056_);
v___y_2068_ = v___y_2090_;
goto v___jp_2067_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly___lam__0___boxed(lean_object* v_mod_2118_, lean_object* v___x_2119_, lean_object* v_vars_2120_, lean_object* v_one_x3f_2121_, lean_object* v_k_2122_, lean_object* v_x_2123_){
_start:
{
lean_object* v_res_2124_; 
v_res_2124_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly___lam__0(v_mod_2118_, v___x_2119_, v_vars_2120_, v_one_x3f_2121_, v_k_2122_, v_x_2123_);
lean_dec(v_one_x3f_2121_);
lean_dec_ref(v_vars_2120_);
lean_dec_ref(v___x_2119_);
return v_res_2124_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly(lean_object* v_mod_2125_, lean_object* v_vars_2126_, lean_object* v_one_x3f_2127_, lean_object* v_p_2128_){
_start:
{
lean_object* v___x_2129_; lean_object* v_term_2130_; lean_object* v___x_2131_; 
v___x_2129_ = l_Lean_instInhabitedExpr;
lean_inc_ref(v_mod_2125_);
v_term_2130_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly___lam__0___boxed), 6, 4);
lean_closure_set(v_term_2130_, 0, v_mod_2125_);
lean_closure_set(v_term_2130_, 1, v___x_2129_);
lean_closure_set(v_term_2130_, 2, v_vars_2126_);
lean_closure_set(v_term_2130_, 3, v_one_x3f_2127_);
v___x_2131_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly_go(v_mod_2125_, v_term_2130_, v_p_2128_);
return v___x_2131_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__3(void){
_start:
{
lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; 
v___x_2140_ = lean_box(0);
v___x_2141_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__2));
v___x_2142_ = l_Lean_mkConst(v___x_2141_, v___x_2140_);
return v___x_2142_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__6(void){
_start:
{
lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; 
v___x_2150_ = lean_box(0);
v___x_2151_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__5));
v___x_2152_ = l_Lean_mkConst(v___x_2151_, v___x_2150_);
return v___x_2152_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__9(void){
_start:
{
lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; 
v___x_2160_ = lean_box(0);
v___x_2161_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__8));
v___x_2162_ = l_Lean_mkConst(v___x_2161_, v___x_2160_);
return v___x_2162_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__12(void){
_start:
{
lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; 
v___x_2170_ = lean_box(0);
v___x_2171_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__11));
v___x_2172_ = l_Lean_mkConst(v___x_2171_, v___x_2170_);
return v___x_2172_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__14(void){
_start:
{
lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; 
v___x_2179_ = lean_box(0);
v___x_2180_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__13));
v___x_2181_ = l_Lean_mkConst(v___x_2180_, v___x_2179_);
return v___x_2181_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__17(void){
_start:
{
lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; 
v___x_2189_ = lean_box(0);
v___x_2190_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__16));
v___x_2191_ = l_Lean_mkConst(v___x_2190_, v___x_2189_);
return v___x_2191_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__20(void){
_start:
{
lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; 
v___x_2199_ = lean_box(0);
v___x_2200_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__19));
v___x_2201_ = l_Lean_mkConst(v___x_2200_, v___x_2199_);
return v___x_2201_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(lean_object* v_x_2202_){
_start:
{
switch(lean_obj_tag(v_x_2202_))
{
case 0:
{
lean_object* v___x_2203_; 
v___x_2203_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__3);
return v___x_2203_;
}
case 1:
{
lean_object* v_i_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; 
v_i_2204_ = lean_ctor_get(v_x_2202_, 0);
lean_inc(v_i_2204_);
lean_dec_ref_known(v_x_2202_, 1);
v___x_2205_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__6, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__6);
v___x_2206_ = l_Lean_mkRawNatLit(v_i_2204_);
v___x_2207_ = l_Lean_Expr_app___override(v___x_2205_, v___x_2206_);
return v___x_2207_;
}
case 2:
{
lean_object* v_a_2208_; lean_object* v_b_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; 
v_a_2208_ = lean_ctor_get(v_x_2202_, 0);
lean_inc(v_a_2208_);
v_b_2209_ = lean_ctor_get(v_x_2202_, 1);
lean_inc(v_b_2209_);
lean_dec_ref_known(v_x_2202_, 2);
v___x_2210_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__9, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__9_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__9);
v___x_2211_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_2208_);
v___x_2212_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_b_2209_);
v___x_2213_ = l_Lean_mkAppB(v___x_2210_, v___x_2211_, v___x_2212_);
return v___x_2213_;
}
case 3:
{
lean_object* v_a_2214_; lean_object* v_b_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; 
v_a_2214_ = lean_ctor_get(v_x_2202_, 0);
lean_inc(v_a_2214_);
v_b_2215_ = lean_ctor_get(v_x_2202_, 1);
lean_inc(v_b_2215_);
lean_dec_ref_known(v_x_2202_, 2);
v___x_2216_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__12, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__12_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__12);
v___x_2217_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_2214_);
v___x_2218_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_b_2215_);
v___x_2219_ = l_Lean_mkAppB(v___x_2216_, v___x_2217_, v___x_2218_);
return v___x_2219_;
}
case 4:
{
lean_object* v_a_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; 
v_a_2220_ = lean_ctor_get(v_x_2202_, 0);
lean_inc(v_a_2220_);
lean_dec_ref_known(v_x_2202_, 1);
v___x_2221_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__14, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__14_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__14);
v___x_2222_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_2220_);
v___x_2223_ = l_Lean_Expr_app___override(v___x_2221_, v___x_2222_);
return v___x_2223_;
}
case 5:
{
lean_object* v_k_2224_; lean_object* v_a_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; 
v_k_2224_ = lean_ctor_get(v_x_2202_, 0);
lean_inc(v_k_2224_);
v_a_2225_ = lean_ctor_get(v_x_2202_, 1);
lean_inc(v_a_2225_);
lean_dec_ref_known(v_x_2202_, 2);
v___x_2226_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__17, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__17_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__17);
v___x_2227_ = l_Lean_mkRawNatLit(v_k_2224_);
v___x_2228_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_2225_);
v___x_2229_ = l_Lean_mkAppB(v___x_2226_, v___x_2227_, v___x_2228_);
return v___x_2229_;
}
case 6:
{
lean_object* v_k_2230_; lean_object* v_a_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; 
v_k_2230_ = lean_ctor_get(v_x_2202_, 0);
lean_inc(v_k_2230_);
v_a_2231_ = lean_ctor_get(v_x_2202_, 1);
lean_inc(v_a_2231_);
lean_dec_ref_known(v_x_2202_, 2);
v___x_2232_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__20, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__20_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__20);
v___x_2233_ = l_Lean_Meta_Sym_Arith_mkIntLitK(v_k_2230_);
lean_dec(v_k_2230_);
v___x_2234_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_2231_);
v___x_2235_ = l_Lean_mkAppB(v___x_2232_, v___x_2233_, v___x_2234_);
return v___x_2235_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__0(lean_object* v___y_2236_){
_start:
{
lean_inc_ref(v___y_2236_);
return v___y_2236_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__0___boxed(lean_object* v___y_2237_){
_start:
{
lean_object* v_res_2238_; 
v_res_2238_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__0(v___y_2237_);
lean_dec_ref(v___y_2237_);
return v_res_2238_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__1(lean_object* v_vars_2239_, lean_object* v_x_2240_){
_start:
{
lean_object* v___x_2241_; 
v___x_2241_ = lean_array_fget_borrowed(v_vars_2239_, v_x_2240_);
lean_inc(v___x_2241_);
return v___x_2241_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__1___boxed(lean_object* v_vars_2242_, lean_object* v_x_2243_){
_start:
{
lean_object* v_res_2244_; 
v_res_2244_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__1(v_vars_2242_, v_x_2243_);
lean_dec(v_x_2243_);
lean_dec_ref(v_vars_2242_);
return v_res_2244_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate(lean_object* v_mod_2261_, lean_object* v_vars_2262_, lean_object* v_lhs_2263_, lean_object* v_rhs_2264_, lean_object* v_lhsRe_2265_, lean_object* v_rhsRe_2266_, lean_object* v_a_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_){
_start:
{
lean_object* v___y_2273_; lean_object* v___y_2274_; lean_object* v_ctx_2293_; lean_object* v___x_2297_; lean_object* v___x_2298_; uint8_t v___x_2299_; 
v___x_2297_ = lean_unsigned_to_nat(0u);
v___x_2298_ = lean_array_get_size(v_vars_2262_);
v___x_2299_ = lean_nat_dec_lt(v___x_2297_, v___x_2298_);
if (v___x_2299_ == 0)
{
lean_object* v_type_2300_; lean_object* v_zeroNum_2301_; lean_object* v___f_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; 
lean_dec_ref(v_vars_2262_);
v_type_2300_ = lean_ctor_get(v_mod_2261_, 1);
v_zeroNum_2301_ = lean_ctor_get(v_mod_2261_, 6);
v___f_2302_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__6));
lean_inc_ref(v_zeroNum_2301_);
v___x_2303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2303_, 0, v_zeroNum_2301_);
lean_inc_ref(v_type_2300_);
v___x_2304_ = l_Lean_RArray_toExpr___redArg(v_type_2300_, v___f_2302_, v___x_2303_, v_a_2267_, v_a_2268_, v_a_2269_, v_a_2270_);
if (lean_ptr_tag(v___x_2304_) == 0)
{
lean_object* v_a_2305_; 
v_a_2305_ = lean_ctor_get(v___x_2304_, 0);
lean_inc(v_a_2305_);
lean_dec_ref_known(v___x_2304_, 1);
v_ctx_2293_ = v_a_2305_;
goto v___jp_2292_;
}
else
{
lean_dec(v_rhsRe_2266_);
lean_dec(v_lhsRe_2265_);
lean_dec_ref(v_rhs_2264_);
lean_dec_ref(v_lhs_2263_);
lean_dec_ref(v_mod_2261_);
return v___x_2304_;
}
}
else
{
lean_object* v_type_2306_; lean_object* v___f_2307_; lean_object* v___f_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; 
v_type_2306_ = lean_ctor_get(v_mod_2261_, 1);
v___f_2307_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2307_, 0, v_vars_2262_);
v___f_2308_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__6));
v___x_2309_ = l_Lean_RArray_ofFn___redArg(v___x_2298_, v___f_2307_);
lean_inc_ref(v_type_2306_);
v___x_2310_ = l_Lean_RArray_toExpr___redArg(v_type_2306_, v___f_2308_, v___x_2309_, v_a_2267_, v_a_2268_, v_a_2269_, v_a_2270_);
if (lean_ptr_tag(v___x_2310_) == 0)
{
lean_object* v_a_2311_; 
v_a_2311_ = lean_ctor_get(v___x_2310_, 0);
lean_inc(v_a_2311_);
lean_dec_ref_known(v___x_2310_, 1);
v_ctx_2293_ = v_a_2311_;
goto v___jp_2292_;
}
else
{
lean_dec(v_rhsRe_2266_);
lean_dec(v_lhsRe_2265_);
lean_dec_ref(v_rhs_2264_);
lean_dec_ref(v_lhs_2263_);
lean_dec_ref(v_mod_2261_);
return v___x_2310_;
}
}
v___jp_2272_:
{
lean_object* v_type_2275_; lean_object* v_u_2276_; lean_object* v_inst_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v_h_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; 
v_type_2275_ = lean_ctor_get(v_mod_2261_, 1);
lean_inc_ref_n(v_type_2275_, 2);
v_u_2276_ = lean_ctor_get(v_mod_2261_, 2);
lean_inc_n(v_u_2276_, 2);
v_inst_2277_ = lean_ctor_get(v_mod_2261_, 3);
lean_inc_ref(v_inst_2277_);
lean_dec_ref(v_mod_2261_);
v___x_2278_ = lean_box(0);
v___x_2279_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2279_, 0, v_u_2276_);
lean_ctor_set(v___x_2279_, 1, v___x_2278_);
lean_inc(v___y_2274_);
v___x_2280_ = l_Lean_mkConst(v___y_2274_, v___x_2279_);
v___x_2281_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_lhsRe_2265_);
v___x_2282_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_rhsRe_2266_);
v___x_2283_ = l_Lean_eagerReflBoolTrue;
v_h_2284_ = l_Lean_mkApp6(v___x_2280_, v_type_2275_, v_inst_2277_, v___y_2273_, v___x_2281_, v___x_2282_, v___x_2283_);
v___x_2285_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__1));
v___x_2286_ = l_Lean_Level_succ___override(v_u_2276_);
v___x_2287_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2287_, 0, v___x_2286_);
lean_ctor_set(v___x_2287_, 1, v___x_2278_);
v___x_2288_ = l_Lean_mkConst(v___x_2285_, v___x_2287_);
v___x_2289_ = l_Lean_mkApp3(v___x_2288_, v_type_2275_, v_lhs_2263_, v_rhs_2264_);
v___x_2290_ = l_Lean_Meta_mkExpectedPropHint(v_h_2284_, v___x_2289_);
v___x_2291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2291_, 0, v___x_2290_);
return v___x_2291_;
}
v___jp_2292_:
{
uint8_t v_integers_2294_; 
v_integers_2294_ = lean_ctor_get_uint8(v_mod_2261_, sizeof(void*)*11);
if (v_integers_2294_ == 0)
{
lean_object* v___x_2295_; 
v___x_2295_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__3));
v___y_2273_ = v_ctx_2293_;
v___y_2274_ = v___x_2295_;
goto v___jp_2272_;
}
else
{
lean_object* v___x_2296_; 
v___x_2296_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__5));
v___y_2273_ = v_ctx_2293_;
v___y_2274_ = v___x_2296_;
goto v___jp_2272_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___boxed(lean_object* v_mod_2312_, lean_object* v_vars_2313_, lean_object* v_lhs_2314_, lean_object* v_rhs_2315_, lean_object* v_lhsRe_2316_, lean_object* v_rhsRe_2317_, lean_object* v_a_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_, lean_object* v_a_2321_, lean_object* v_a_2322_){
_start:
{
lean_object* v_res_2323_; 
v_res_2323_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate(v_mod_2312_, v_vars_2313_, v_lhs_2314_, v_rhs_2315_, v_lhsRe_2316_, v_rhsRe_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_);
lean_dec(v_a_2321_);
lean_dec_ref(v_a_2320_);
lean_dec(v_a_2319_);
lean_dec_ref(v_a_2318_);
return v_res_2323_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__0(lean_object* v_x1_2324_, lean_object* v_x2_2325_, lean_object* v_x3_2326_){
_start:
{
lean_object* v___x_2327_; 
v___x_2327_ = lean_array_push(v_x1_2324_, v_x2_2325_);
return v___x_2327_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__1(lean_object* v___x_2328_, lean_object* v_vars_2329_, lean_object* v_i_2330_, lean_object* v_j_2331_){
_start:
{
lean_object* v___x_2332_; lean_object* v___x_2333_; uint8_t v___x_2334_; 
v___x_2332_ = lean_array_get_borrowed(v___x_2328_, v_vars_2329_, v_j_2331_);
v___x_2333_ = lean_array_get_borrowed(v___x_2328_, v_vars_2329_, v_i_2330_);
v___x_2334_ = lean_expr_lt(v___x_2332_, v___x_2333_);
return v___x_2334_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__1___boxed(lean_object* v___x_2335_, lean_object* v_vars_2336_, lean_object* v_i_2337_, lean_object* v_j_2338_){
_start:
{
uint8_t v_res_2339_; lean_object* v_r_2340_; 
v_res_2339_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__1(v___x_2335_, v_vars_2336_, v_i_2337_, v_j_2338_);
lean_dec(v_j_2338_);
lean_dec(v_i_2337_);
lean_dec_ref(v_vars_2336_);
lean_dec_ref(v___x_2335_);
v_r_2340_ = lean_box(v_res_2339_);
return v_r_2340_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__2(lean_object* v___x_2341_, lean_object* v_vars_2342_, lean_object* v_x_2343_){
_start:
{
lean_object* v___x_2344_; 
v___x_2344_ = lean_array_get_borrowed(v___x_2341_, v_vars_2342_, v_x_2343_);
lean_inc(v___x_2344_);
return v___x_2344_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__2___boxed(lean_object* v___x_2345_, lean_object* v_vars_2346_, lean_object* v_x_2347_){
_start:
{
lean_object* v_res_2348_; 
v_res_2348_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__2(v___x_2345_, v_vars_2346_, v_x_2347_);
lean_dec(v_x_2347_);
lean_dec_ref(v_vars_2346_);
lean_dec_ref(v___x_2345_);
return v_res_2348_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__3(lean_object* v___x_2349_, lean_object* v___f_2350_, lean_object* v_acc_2351_, lean_object* v_l_2352_){
_start:
{
lean_object* v___x_2353_; 
v___x_2353_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_2349_, v___f_2350_, v_acc_2351_, v_l_2352_);
return v___x_2353_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__0(void){
_start:
{
lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; 
v___x_2354_ = lean_box(0);
v___x_2355_ = lean_unsigned_to_nat(16u);
v___x_2356_ = lean_mk_array(v___x_2355_, v___x_2354_);
return v___x_2356_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__1(void){
_start:
{
lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; 
v___x_2357_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__0);
v___x_2358_ = lean_unsigned_to_nat(0u);
v___x_2359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2359_, 0, v___x_2358_);
lean_ctor_set(v___x_2359_, 1, v___x_2357_);
return v___x_2359_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4(lean_object* v_re_2379_, lean_object* v___x_2380_, lean_object* v_toPure_2381_, lean_object* v___f_2382_, lean_object* v_____x_2383_){
_start:
{
lean_object* v_fst_2384_; lean_object* v_snd_2385_; lean_object* v___x_2387_; uint8_t v_isShared_2388_; uint8_t v_isSharedCheck_2448_; 
v_fst_2384_ = lean_ctor_get(v_____x_2383_, 0);
v_snd_2385_ = lean_ctor_get(v_____x_2383_, 1);
v_isSharedCheck_2448_ = !lean_is_exclusive(v_____x_2383_);
if (v_isSharedCheck_2448_ == 0)
{
v___x_2387_ = v_____x_2383_;
v_isShared_2388_ = v_isSharedCheck_2448_;
goto v_resetjp_2386_;
}
else
{
lean_inc(v_snd_2385_);
lean_inc(v_fst_2384_);
lean_dec(v_____x_2383_);
v___x_2387_ = lean_box(0);
v_isShared_2388_ = v_isSharedCheck_2448_;
goto v_resetjp_2386_;
}
v_resetjp_2386_:
{
lean_object* v_vars_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v_size_2393_; lean_object* v_buckets_2394_; lean_object* v___x_2396_; uint8_t v_isShared_2397_; uint8_t v_isSharedCheck_2447_; 
v_vars_2389_ = lean_ctor_get(v_fst_2384_, 0);
lean_inc_ref(v_vars_2389_);
lean_dec(v_fst_2384_);
v___x_2390_ = lean_unsigned_to_nat(0u);
v___x_2391_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__1, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__1);
v___x_2392_ = l_Lean_Grind_Linarith_Expr_collectVars(v_re_2379_, v___x_2391_);
v_size_2393_ = lean_ctor_get(v___x_2392_, 0);
v_buckets_2394_ = lean_ctor_get(v___x_2392_, 1);
v_isSharedCheck_2447_ = !lean_is_exclusive(v___x_2392_);
if (v_isSharedCheck_2447_ == 0)
{
v___x_2396_ = v___x_2392_;
v_isShared_2397_ = v_isSharedCheck_2447_;
goto v_resetjp_2395_;
}
else
{
lean_inc(v_buckets_2394_);
lean_inc(v_size_2393_);
lean_dec(v___x_2392_);
v___x_2396_ = lean_box(0);
v_isShared_2397_ = v_isSharedCheck_2447_;
goto v_resetjp_2395_;
}
v_resetjp_2395_:
{
lean_object* v___f_2398_; lean_object* v___f_2399_; lean_object* v___y_2401_; lean_object* v___y_2415_; lean_object* v___y_2416_; lean_object* v___y_2417_; lean_object* v___y_2418_; lean_object* v___y_2427_; lean_object* v___y_2428_; lean_object* v___y_2429_; lean_object* v___y_2430_; lean_object* v___y_2433_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; uint8_t v___x_2442_; 
lean_inc_ref(v_vars_2389_);
lean_inc_ref(v___x_2380_);
v___f_2398_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2398_, 0, v___x_2380_);
lean_closure_set(v___f_2398_, 1, v_vars_2389_);
v___f_2399_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_2399_, 0, v___x_2380_);
lean_closure_set(v___f_2399_, 1, v_vars_2389_);
v___x_2439_ = lean_mk_empty_array_with_capacity(v_size_2393_);
lean_dec(v_size_2393_);
v___x_2440_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__11));
v___x_2441_ = lean_array_get_size(v_buckets_2394_);
v___x_2442_ = lean_nat_dec_lt(v___x_2390_, v___x_2441_);
if (v___x_2442_ == 0)
{
lean_dec_ref(v_buckets_2394_);
lean_dec_ref(v___f_2382_);
v___y_2433_ = v___x_2439_;
goto v___jp_2432_;
}
else
{
lean_object* v___f_2443_; size_t v___x_2444_; size_t v___x_2445_; lean_object* v___x_2446_; 
v___f_2443_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__3), 4, 2);
lean_closure_set(v___f_2443_, 0, v___x_2440_);
lean_closure_set(v___f_2443_, 1, v___f_2382_);
v___x_2444_ = ((size_t)0ULL);
v___x_2445_ = lean_usize_of_nat(v___x_2441_);
v___x_2446_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2440_, v___f_2443_, v_buckets_2394_, v___x_2444_, v___x_2445_, v___x_2439_);
v___y_2433_ = v___x_2446_;
goto v___jp_2432_;
}
v___jp_2400_:
{
lean_object* v___x_2402_; lean_object* v___x_2403_; size_t v_sz_2404_; size_t v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2408_; 
v___x_2402_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__11));
v___x_2403_ = l_Lean_Meta_Grind_mkVarRename(v___y_2401_);
v_sz_2404_ = lean_array_size(v___y_2401_);
v___x_2405_ = ((size_t)0ULL);
v___x_2406_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2402_, v___f_2399_, v_sz_2404_, v___x_2405_, v___y_2401_);
if (v_isShared_2388_ == 0)
{
lean_ctor_set(v___x_2387_, 1, v___x_2406_);
lean_ctor_set(v___x_2387_, 0, v___x_2403_);
v___x_2408_ = v___x_2387_;
goto v_reusejp_2407_;
}
else
{
lean_object* v_reuseFailAlloc_2413_; 
v_reuseFailAlloc_2413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2413_, 0, v___x_2403_);
lean_ctor_set(v_reuseFailAlloc_2413_, 1, v___x_2406_);
v___x_2408_ = v_reuseFailAlloc_2413_;
goto v_reusejp_2407_;
}
v_reusejp_2407_:
{
lean_object* v___x_2410_; 
if (v_isShared_2397_ == 0)
{
lean_ctor_set(v___x_2396_, 1, v_snd_2385_);
lean_ctor_set(v___x_2396_, 0, v___x_2408_);
v___x_2410_ = v___x_2396_;
goto v_reusejp_2409_;
}
else
{
lean_object* v_reuseFailAlloc_2412_; 
v_reuseFailAlloc_2412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2412_, 0, v___x_2408_);
lean_ctor_set(v_reuseFailAlloc_2412_, 1, v_snd_2385_);
v___x_2410_ = v_reuseFailAlloc_2412_;
goto v_reusejp_2409_;
}
v_reusejp_2409_:
{
lean_object* v___x_2411_; 
v___x_2411_ = lean_apply_2(v_toPure_2381_, lean_box(0), v___x_2410_);
return v___x_2411_;
}
}
}
v___jp_2414_:
{
size_t v___x_2419_; lean_object* v___x_2420_; uint8_t v___x_2421_; 
v___x_2419_ = lean_usize_of_nat(v___y_2416_);
v___x_2420_ = lean_usize_to_nat(v___x_2419_);
v___x_2421_ = lean_nat_dec_eq(v___x_2420_, v___y_2416_);
lean_dec(v___x_2420_);
if (v___x_2421_ == 0)
{
lean_object* v___x_2422_; 
v___x_2422_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2398_, v___y_2416_, v___y_2415_, v___y_2417_, v___y_2418_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2418_);
lean_dec(v___y_2416_);
v___y_2401_ = v___x_2422_;
goto v___jp_2400_;
}
else
{
size_t v_lo_2423_; size_t v_hi_2424_; lean_object* v___x_2425_; 
v_lo_2423_ = lean_usize_of_nat(v___y_2417_);
lean_dec(v___y_2417_);
v_hi_2424_ = lean_usize_of_nat(v___y_2418_);
lean_dec(v___y_2418_);
v___x_2425_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_2398_, v___y_2416_, v___y_2415_, v_lo_2423_, v_hi_2424_, v_lo_2423_, v_lo_2423_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2416_);
v___y_2401_ = v___x_2425_;
goto v___jp_2400_;
}
}
v___jp_2426_:
{
uint8_t v___x_2431_; 
v___x_2431_ = lean_nat_dec_le(v___y_2430_, v___y_2427_);
if (v___x_2431_ == 0)
{
lean_dec(v___y_2427_);
lean_inc(v___y_2430_);
v___y_2415_ = v___y_2428_;
v___y_2416_ = v___y_2429_;
v___y_2417_ = v___y_2430_;
v___y_2418_ = v___y_2430_;
goto v___jp_2414_;
}
else
{
v___y_2415_ = v___y_2428_;
v___y_2416_ = v___y_2429_;
v___y_2417_ = v___y_2430_;
v___y_2418_ = v___y_2427_;
goto v___jp_2414_;
}
}
v___jp_2432_:
{
lean_object* v___x_2434_; uint8_t v___x_2435_; 
v___x_2434_ = lean_array_get_size(v___y_2433_);
v___x_2435_ = lean_nat_dec_eq(v___x_2434_, v___x_2390_);
if (v___x_2435_ == 0)
{
lean_object* v___x_2436_; lean_object* v___x_2437_; uint8_t v___x_2438_; 
v___x_2436_ = lean_unsigned_to_nat(1u);
v___x_2437_ = lean_nat_sub(v___x_2434_, v___x_2436_);
v___x_2438_ = lean_nat_dec_le(v___x_2390_, v___x_2437_);
if (v___x_2438_ == 0)
{
lean_inc(v___x_2437_);
v___y_2427_ = v___x_2437_;
v___y_2428_ = v___y_2433_;
v___y_2429_ = v___x_2434_;
v___y_2430_ = v___x_2437_;
goto v___jp_2426_;
}
else
{
v___y_2427_ = v___x_2437_;
v___y_2428_ = v___y_2433_;
v___y_2429_ = v___x_2434_;
v___y_2430_ = v___x_2390_;
goto v___jp_2426_;
}
}
else
{
lean_dec_ref(v___f_2398_);
v___y_2401_ = v___y_2433_;
goto v___jp_2400_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg(lean_object* v_inst_2450_, lean_object* v_re_2451_, lean_object* v_a_2452_){
_start:
{
lean_object* v_toApplicative_2453_; lean_object* v_toBind_2454_; lean_object* v___x_2456_; uint8_t v_isShared_2457_; uint8_t v_isSharedCheck_2467_; 
v_toApplicative_2453_ = lean_ctor_get(v_inst_2450_, 0);
v_toBind_2454_ = lean_ctor_get(v_inst_2450_, 1);
v_isSharedCheck_2467_ = !lean_is_exclusive(v_inst_2450_);
if (v_isSharedCheck_2467_ == 0)
{
v___x_2456_ = v_inst_2450_;
v_isShared_2457_ = v_isSharedCheck_2467_;
goto v_resetjp_2455_;
}
else
{
lean_inc(v_toBind_2454_);
lean_inc(v_toApplicative_2453_);
lean_dec(v_inst_2450_);
v___x_2456_ = lean_box(0);
v_isShared_2457_ = v_isSharedCheck_2467_;
goto v_resetjp_2455_;
}
v_resetjp_2455_:
{
lean_object* v_toPure_2458_; lean_object* v___f_2459_; lean_object* v___x_2460_; lean_object* v___f_2461_; lean_object* v___x_2463_; 
v_toPure_2458_ = lean_ctor_get(v_toApplicative_2453_, 1);
lean_inc_n(v_toPure_2458_, 2);
lean_dec_ref(v_toApplicative_2453_);
v___f_2459_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___closed__0));
v___x_2460_ = l_Lean_instInhabitedExpr;
v___f_2461_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4), 5, 4);
lean_closure_set(v___f_2461_, 0, v_re_2451_);
lean_closure_set(v___f_2461_, 1, v___x_2460_);
lean_closure_set(v___f_2461_, 2, v_toPure_2458_);
lean_closure_set(v___f_2461_, 3, v___f_2459_);
lean_inc_ref(v_a_2452_);
if (v_isShared_2457_ == 0)
{
lean_ctor_set(v___x_2456_, 1, v_a_2452_);
lean_ctor_set(v___x_2456_, 0, v_a_2452_);
v___x_2463_ = v___x_2456_;
goto v_reusejp_2462_;
}
else
{
lean_object* v_reuseFailAlloc_2466_; 
v_reuseFailAlloc_2466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2466_, 0, v_a_2452_);
lean_ctor_set(v_reuseFailAlloc_2466_, 1, v_a_2452_);
v___x_2463_ = v_reuseFailAlloc_2466_;
goto v_reusejp_2462_;
}
v_reusejp_2462_:
{
lean_object* v___x_2464_; lean_object* v___x_2465_; 
v___x_2464_ = lean_apply_2(v_toPure_2458_, lean_box(0), v___x_2463_);
v___x_2465_ = lean_apply_4(v_toBind_2454_, lean_box(0), lean_box(0), v___x_2464_, v___f_2461_);
return v___x_2465_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars(lean_object* v_m_2468_, lean_object* v_inst_2469_, lean_object* v_re_2470_, lean_object* v_a_2471_, lean_object* v_a_2472_){
_start:
{
lean_object* v___x_2473_; 
v___x_2473_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg(v_inst_2469_, v_re_2470_, v_a_2472_);
return v___x_2473_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___boxed(lean_object* v_m_2474_, lean_object* v_inst_2475_, lean_object* v_re_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_){
_start:
{
lean_object* v_res_2479_; 
v_res_2479_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars(v_m_2474_, v_inst_2475_, v_re_2476_, v_a_2477_, v_a_2478_);
lean_dec_ref(v_a_2477_);
return v_res_2479_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg(lean_object* v_a_2480_, lean_object* v_x_2481_){
_start:
{
if (!lean_is_scalar(v_x_2481_))
{
lean_object* v_key_2483_; lean_object* v_value_2484_; lean_object* v_tail_2485_; uint8_t v___x_2486_; 
v_key_2483_ = lean_ctor_get(v_x_2481_, 0);
v_value_2484_ = lean_ctor_get(v_x_2481_, 1);
v_tail_2485_ = lean_ctor_get(v_x_2481_, 2);
v___x_2486_ = lean_nat_dec_eq(v_key_2483_, v_a_2480_);
if (v___x_2486_ == 0)
{
v_x_2481_ = v_tail_2485_;
goto _start;
}
else
{
lean_object* v___x_2488_; 
lean_inc(v_value_2484_);
v___x_2488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2488_, 0, v_value_2484_);
return v___x_2488_;
}
}
else
{
lean_object* v___x_2482_; 
v___x_2482_ = lean_box(0);
return v___x_2482_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg___boxed(lean_object* v_a_2489_, lean_object* v_x_2490_){
_start:
{
lean_object* v_res_2491_; 
v_res_2491_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg(v_a_2489_, v_x_2490_);
lean_dec(v_x_2490_);
lean_dec(v_a_2489_);
return v_res_2491_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg(lean_object* v_m_2492_, lean_object* v_a_2493_){
_start:
{
lean_object* v_buckets_2494_; lean_object* v___x_2495_; uint64_t v___x_2496_; uint64_t v___x_2497_; uint64_t v___x_2498_; uint64_t v_fold_2499_; uint64_t v___x_2500_; uint64_t v___x_2501_; uint64_t v___x_2502_; size_t v___x_2503_; size_t v___x_2504_; size_t v___x_2505_; size_t v___x_2506_; size_t v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; 
v_buckets_2494_ = lean_ctor_get(v_m_2492_, 1);
v___x_2495_ = lean_array_get_size(v_buckets_2494_);
v___x_2496_ = lean_uint64_of_nat(v_a_2493_);
v___x_2497_ = 32ULL;
v___x_2498_ = lean_uint64_shift_right(v___x_2496_, v___x_2497_);
v_fold_2499_ = lean_uint64_xor(v___x_2496_, v___x_2498_);
v___x_2500_ = 16ULL;
v___x_2501_ = lean_uint64_shift_right(v_fold_2499_, v___x_2500_);
v___x_2502_ = lean_uint64_xor(v_fold_2499_, v___x_2501_);
v___x_2503_ = lean_uint64_to_usize(v___x_2502_);
v___x_2504_ = lean_usize_of_nat(v___x_2495_);
v___x_2505_ = ((size_t)1ULL);
v___x_2506_ = lean_usize_sub(v___x_2504_, v___x_2505_);
v___x_2507_ = lean_usize_land(v___x_2503_, v___x_2506_);
v___x_2508_ = lean_array_uget_borrowed(v_buckets_2494_, v___x_2507_);
v___x_2509_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg(v_a_2493_, v___x_2508_);
return v___x_2509_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg___boxed(lean_object* v_m_2510_, lean_object* v_a_2511_){
_start:
{
lean_object* v_res_2512_; 
v_res_2512_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg(v_m_2510_, v_a_2511_);
lean_dec(v_a_2511_);
lean_dec_ref(v_m_2510_);
return v_res_2512_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms(lean_object* v_f_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_){
_start:
{
if (!lean_is_scalar(v_a_2514_))
{
lean_object* v_k_2516_; lean_object* v_v_2517_; lean_object* v_p_2518_; lean_object* v___y_2520_; lean_object* v___x_2524_; 
v_k_2516_ = lean_ctor_get(v_a_2514_, 0);
v_v_2517_ = lean_ctor_get(v_a_2514_, 1);
v_p_2518_ = lean_ctor_get(v_a_2514_, 2);
v___x_2524_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg(v_f_2513_, v_v_2517_);
if (!lean_is_scalar(v___x_2524_))
{
lean_object* v_val_2526_; 
v_val_2526_ = lean_ctor_get(v___x_2524_, 0);
lean_inc(v_val_2526_);
lean_dec_ref_known(v___x_2524_, 1);
v___y_2520_ = v_val_2526_;
goto v___jp_2519_;
}
else
{
lean_object* v___x_2525_; 
v___x_2525_ = lean_unsigned_to_nat(0u);
v___y_2520_ = v___x_2525_;
goto v___jp_2519_;
}
v___jp_2519_:
{
lean_object* v___x_2521_; lean_object* v___x_2522_; 
lean_inc(v_k_2516_);
v___x_2521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2521_, 0, v_k_2516_);
lean_ctor_set(v___x_2521_, 1, v___y_2520_);
v___x_2522_ = lean_array_push(v_a_2515_, v___x_2521_);
v_a_2514_ = v_p_2518_;
v_a_2515_ = v___x_2522_;
goto _start;
}
}
else
{
return v_a_2515_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms___boxed(lean_object* v_f_2527_, lean_object* v_a_2528_, lean_object* v_a_2529_){
_start:
{
lean_object* v_res_2530_; 
v_res_2530_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms(v_f_2527_, v_a_2528_, v_a_2529_);
lean_dec(v_a_2528_);
lean_dec_ref(v_f_2527_);
return v_res_2530_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0(lean_object* v_00_u03b2_2531_, lean_object* v_m_2532_, lean_object* v_a_2533_){
_start:
{
lean_object* v___x_2534_; 
v___x_2534_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg(v_m_2532_, v_a_2533_);
return v___x_2534_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___boxed(lean_object* v_00_u03b2_2535_, lean_object* v_m_2536_, lean_object* v_a_2537_){
_start:
{
lean_object* v_res_2538_; 
v_res_2538_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0(v_00_u03b2_2535_, v_m_2536_, v_a_2537_);
lean_dec(v_a_2537_);
lean_dec_ref(v_m_2536_);
return v_res_2538_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0(lean_object* v_00_u03b2_2539_, lean_object* v_a_2540_, lean_object* v_x_2541_){
_start:
{
lean_object* v___x_2542_; 
v___x_2542_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg(v_a_2540_, v_x_2541_);
return v___x_2542_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2543_, lean_object* v_a_2544_, lean_object* v_x_2545_){
_start:
{
lean_object* v_res_2546_; 
v_res_2546_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0(v_00_u03b2_2543_, v_a_2544_, v_x_2545_);
lean_dec(v_x_2545_);
lean_dec(v_a_2544_);
return v_res_2546_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___lam__0(lean_object* v_a_2547_, lean_object* v_b_2548_){
_start:
{
lean_object* v_snd_2549_; lean_object* v_snd_2550_; uint8_t v___x_2551_; 
v_snd_2549_ = lean_ctor_get(v_a_2547_, 1);
v_snd_2550_ = lean_ctor_get(v_b_2548_, 1);
v___x_2551_ = lean_nat_dec_lt(v_snd_2549_, v_snd_2550_);
return v___x_2551_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___lam__0___boxed(lean_object* v_a_2552_, lean_object* v_b_2553_){
_start:
{
uint8_t v_res_2554_; lean_object* v_r_2555_; 
v_res_2554_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___lam__0(v_a_2552_, v_b_2553_);
lean_dec_ref(v_b_2553_);
lean_dec_ref(v_a_2552_);
v_r_2555_ = lean_box(v_res_2554_);
return v_r_2555_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0(lean_object* v_as_2556_, size_t v_i_2557_, size_t v_stop_2558_, lean_object* v_b_2559_){
_start:
{
uint8_t v___x_2560_; 
v___x_2560_ = lean_usize_dec_eq(v_i_2557_, v_stop_2558_);
if (v___x_2560_ == 0)
{
lean_object* v___x_2561_; lean_object* v_fst_2562_; lean_object* v_snd_2563_; lean_object* v___x_2564_; size_t v___x_2565_; size_t v___x_2566_; 
v___x_2561_ = lean_array_uget_borrowed(v_as_2556_, v_i_2557_);
v_fst_2562_ = lean_ctor_get(v___x_2561_, 0);
v_snd_2563_ = lean_ctor_get(v___x_2561_, 1);
lean_inc(v_snd_2563_);
lean_inc(v_fst_2562_);
v___x_2564_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2564_, 0, v_fst_2562_);
lean_ctor_set(v___x_2564_, 1, v_snd_2563_);
lean_ctor_set(v___x_2564_, 2, v_b_2559_);
v___x_2565_ = ((size_t)1ULL);
v___x_2566_ = lean_usize_add(v_i_2557_, v___x_2565_);
v_i_2557_ = v___x_2566_;
v_b_2559_ = v___x_2564_;
goto _start;
}
else
{
return v_b_2559_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0___boxed(lean_object* v_as_2568_, lean_object* v_i_2569_, lean_object* v_stop_2570_, lean_object* v_b_2571_){
_start:
{
size_t v_i_boxed_2572_; size_t v_stop_boxed_2573_; lean_object* v_res_2574_; 
v_i_boxed_2572_ = lean_unbox_usize(v_i_2569_);
lean_dec(v_i_2569_);
v_stop_boxed_2573_ = lean_unbox_usize(v_stop_2570_);
lean_dec(v_stop_2570_);
v_res_2574_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0(v_as_2568_, v_i_boxed_2572_, v_stop_boxed_2573_, v_b_2571_);
lean_dec_ref(v_as_2568_);
return v_res_2574_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(lean_object* v_as_2575_, size_t v_lo_2576_, size_t v_hi_2577_, size_t v_i_2578_, size_t v_k_2579_){
_start:
{
uint8_t v___x_2580_; 
v___x_2580_ = lean_usize_dec_lt(v_k_2579_, v_hi_2577_);
if (v___x_2580_ == 0)
{
uint8_t v___x_2581_; 
v___x_2581_ = lean_usize_dec_eq(v_lo_2576_, v_hi_2577_);
if (v___x_2581_ == 0)
{
lean_object* v_as_2582_; uint8_t v___x_2583_; 
v_as_2582_ = lean_array_uswap(v_as_2575_, v_i_2578_, v_hi_2577_);
v___x_2583_ = lean_usize_dec_le(v_hi_2577_, v_i_2578_);
if (v___x_2583_ == 0)
{
lean_object* v___x_2584_; size_t v___x_2585_; size_t v___x_2586_; 
v___x_2584_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(v_as_2582_, v_lo_2576_, v_i_2578_, v_lo_2576_, v_lo_2576_);
v___x_2585_ = ((size_t)1ULL);
v___x_2586_ = lean_usize_add(v_i_2578_, v___x_2585_);
v_as_2575_ = v___x_2584_;
v_lo_2576_ = v___x_2586_;
v_i_2578_ = v___x_2586_;
v_k_2579_ = v___x_2586_;
goto _start;
}
else
{
return v_as_2582_;
}
}
else
{
return v_as_2575_;
}
}
else
{
lean_object* v___y_2589_; uint8_t v___x_2601_; 
v___x_2601_ = lean_usize_dec_eq(v_k_2579_, v_lo_2576_);
if (v___x_2601_ == 0)
{
v___y_2589_ = v_as_2575_;
goto v___jp_2588_;
}
else
{
size_t v___x_2602_; size_t v___x_2603_; size_t v___x_2604_; size_t v_mid_2605_; lean_object* v___y_2607_; lean_object* v___y_2613_; lean_object* v___x_2618_; lean_object* v___x_2619_; uint8_t v___x_2620_; 
v___x_2602_ = lean_usize_sub(v_hi_2577_, v_lo_2576_);
v___x_2603_ = ((size_t)1ULL);
v___x_2604_ = lean_usize_shift_right(v___x_2602_, v___x_2603_);
v_mid_2605_ = lean_usize_add(v_lo_2576_, v___x_2604_);
v___x_2618_ = lean_array_uget_borrowed(v_as_2575_, v_mid_2605_);
v___x_2619_ = lean_array_uget_borrowed(v_as_2575_, v_lo_2576_);
v___x_2620_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___lam__0(v___x_2618_, v___x_2619_);
if (v___x_2620_ == 0)
{
v___y_2613_ = v_as_2575_;
goto v___jp_2612_;
}
else
{
lean_object* v___x_2621_; 
v___x_2621_ = lean_array_uswap(v_as_2575_, v_lo_2576_, v_mid_2605_);
v___y_2613_ = v___x_2621_;
goto v___jp_2612_;
}
v___jp_2606_:
{
lean_object* v___x_2608_; lean_object* v___x_2609_; uint8_t v___x_2610_; 
v___x_2608_ = lean_array_uget_borrowed(v___y_2607_, v_mid_2605_);
v___x_2609_ = lean_array_uget_borrowed(v___y_2607_, v_hi_2577_);
v___x_2610_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___lam__0(v___x_2608_, v___x_2609_);
if (v___x_2610_ == 0)
{
v___y_2589_ = v___y_2607_;
goto v___jp_2588_;
}
else
{
lean_object* v___x_2611_; 
v___x_2611_ = lean_array_uswap(v___y_2607_, v_mid_2605_, v_hi_2577_);
v___y_2589_ = v___x_2611_;
goto v___jp_2588_;
}
}
v___jp_2612_:
{
lean_object* v___x_2614_; lean_object* v___x_2615_; uint8_t v___x_2616_; 
v___x_2614_ = lean_array_uget_borrowed(v___y_2613_, v_hi_2577_);
v___x_2615_ = lean_array_uget_borrowed(v___y_2613_, v_lo_2576_);
v___x_2616_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___lam__0(v___x_2614_, v___x_2615_);
if (v___x_2616_ == 0)
{
v___y_2607_ = v___y_2613_;
goto v___jp_2606_;
}
else
{
lean_object* v___x_2617_; 
v___x_2617_ = lean_array_uswap(v___y_2613_, v_lo_2576_, v_hi_2577_);
v___y_2607_ = v___x_2617_;
goto v___jp_2606_;
}
}
}
v___jp_2588_:
{
lean_object* v___x_2590_; lean_object* v___x_2591_; uint8_t v___x_2592_; 
v___x_2590_ = lean_array_uget_borrowed(v___y_2589_, v_k_2579_);
v___x_2591_ = lean_array_uget_borrowed(v___y_2589_, v_hi_2577_);
v___x_2592_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___lam__0(v___x_2590_, v___x_2591_);
if (v___x_2592_ == 0)
{
size_t v___x_2593_; size_t v___x_2594_; 
v___x_2593_ = ((size_t)1ULL);
v___x_2594_ = lean_usize_add(v_k_2579_, v___x_2593_);
v_as_2575_ = v___y_2589_;
v_k_2579_ = v___x_2594_;
goto _start;
}
else
{
lean_object* v___x_2596_; size_t v___x_2597_; size_t v___x_2598_; size_t v___x_2599_; 
v___x_2596_ = lean_array_uswap(v___y_2589_, v_i_2578_, v_k_2579_);
v___x_2597_ = ((size_t)1ULL);
v___x_2598_ = lean_usize_add(v_i_2578_, v___x_2597_);
v___x_2599_ = lean_usize_add(v_k_2579_, v___x_2597_);
v_as_2575_ = v___x_2596_;
v_i_2578_ = v___x_2598_;
v_k_2579_ = v___x_2599_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___boxed(lean_object* v_as_2622_, lean_object* v_lo_2623_, lean_object* v_hi_2624_, lean_object* v_i_2625_, lean_object* v_k_2626_){
_start:
{
size_t v_lo_boxed_2627_; size_t v_hi_boxed_2628_; size_t v_i_boxed_2629_; size_t v_k_boxed_2630_; lean_object* v_res_2631_; 
v_lo_boxed_2627_ = lean_unbox_usize(v_lo_2623_);
lean_dec(v_lo_2623_);
v_hi_boxed_2628_ = lean_unbox_usize(v_hi_2624_);
lean_dec(v_hi_2624_);
v_i_boxed_2629_ = lean_unbox_usize(v_i_2625_);
lean_dec(v_i_2625_);
v_k_boxed_2630_ = lean_unbox_usize(v_k_2626_);
lean_dec(v_k_2626_);
v_res_2631_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(v_as_2622_, v_lo_boxed_2627_, v_hi_boxed_2628_, v_i_boxed_2629_, v_k_boxed_2630_);
return v_res_2631_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(lean_object* v_p_2635_, lean_object* v_f_2636_){
_start:
{
lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___y_2640_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; uint8_t v___x_2649_; 
v___x_2637_ = lean_box(0);
v___x_2638_ = lean_unsigned_to_nat(0u);
v___x_2646_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___closed__0));
v___x_2647_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms(v_f_2636_, v_p_2635_, v___x_2646_);
v___x_2648_ = lean_array_get_size(v___x_2647_);
v___x_2649_ = lean_nat_dec_eq(v___x_2648_, v___x_2638_);
if (v___x_2649_ == 0)
{
lean_object* v___f_2650_; lean_object* v___y_2652_; lean_object* v___y_2653_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___y_2664_; uint8_t v___x_2666_; 
v___f_2650_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___closed__1));
v___x_2661_ = lean_unsigned_to_nat(1u);
v___x_2662_ = lean_nat_sub(v___x_2648_, v___x_2661_);
v___x_2666_ = lean_nat_dec_le(v___x_2638_, v___x_2662_);
if (v___x_2666_ == 0)
{
lean_inc(v___x_2662_);
v___y_2664_ = v___x_2662_;
goto v___jp_2663_;
}
else
{
v___y_2664_ = v___x_2638_;
goto v___jp_2663_;
}
v___jp_2651_:
{
size_t v___x_2654_; lean_object* v___x_2655_; uint8_t v___x_2656_; 
v___x_2654_ = lean_usize_of_nat(v___x_2648_);
v___x_2655_ = lean_usize_to_nat(v___x_2654_);
v___x_2656_ = lean_nat_dec_eq(v___x_2655_, v___x_2648_);
lean_dec(v___x_2655_);
if (v___x_2656_ == 0)
{
lean_object* v___x_2657_; 
v___x_2657_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2650_, v___x_2648_, v___x_2647_, v___y_2652_, v___y_2653_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2653_);
v___y_2640_ = v___x_2657_;
goto v___jp_2639_;
}
else
{
size_t v_lo_2658_; size_t v_hi_2659_; lean_object* v___x_2660_; 
v_lo_2658_ = lean_usize_of_nat(v___y_2652_);
lean_dec(v___y_2652_);
v_hi_2659_ = lean_usize_of_nat(v___y_2653_);
lean_dec(v___y_2653_);
v___x_2660_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(v___x_2647_, v_lo_2658_, v_hi_2659_, v_lo_2658_, v_lo_2658_);
v___y_2640_ = v___x_2660_;
goto v___jp_2639_;
}
}
v___jp_2663_:
{
uint8_t v___x_2665_; 
v___x_2665_ = lean_nat_dec_le(v___y_2664_, v___x_2662_);
if (v___x_2665_ == 0)
{
lean_dec(v___x_2662_);
lean_inc(v___y_2664_);
v___y_2652_ = v___y_2664_;
v___y_2653_ = v___y_2664_;
goto v___jp_2651_;
}
else
{
v___y_2652_ = v___y_2664_;
v___y_2653_ = v___x_2662_;
goto v___jp_2651_;
}
}
}
else
{
v___y_2640_ = v___x_2647_;
goto v___jp_2639_;
}
v___jp_2639_:
{
lean_object* v___x_2641_; uint8_t v___x_2642_; 
v___x_2641_ = lean_array_get_size(v___y_2640_);
v___x_2642_ = lean_nat_dec_lt(v___x_2638_, v___x_2641_);
if (v___x_2642_ == 0)
{
lean_dec_ref(v___y_2640_);
return v___x_2637_;
}
else
{
size_t v___x_2643_; size_t v___x_2644_; lean_object* v___x_2645_; 
v___x_2643_ = ((size_t)0ULL);
v___x_2644_ = lean_usize_of_nat(v___x_2641_);
v___x_2645_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0(v___y_2640_, v___x_2643_, v___x_2644_, v___x_2637_);
lean_dec_ref(v___y_2640_);
return v___x_2645_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___boxed(lean_object* v_p_2667_, lean_object* v_f_2668_){
_start:
{
lean_object* v_res_2669_; 
v_res_2669_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(v_p_2667_, v_f_2668_);
lean_dec_ref(v_f_2668_);
lean_dec(v_p_2667_);
return v_res_2669_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1(lean_object* v_n_2670_, lean_object* v_as_2671_, size_t v_lo_2672_, size_t v_hi_2673_, size_t v_i_2674_, size_t v_k_2675_, lean_object* v_hli_2676_, lean_object* v_hik_2677_, lean_object* v_hkh_2678_, lean_object* v_hhn_2679_){
_start:
{
lean_object* v___x_2680_; 
v___x_2680_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(v_as_2671_, v_lo_2672_, v_hi_2673_, v_i_2674_, v_k_2675_);
return v___x_2680_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___boxed(lean_object* v_n_2681_, lean_object* v_as_2682_, lean_object* v_lo_2683_, lean_object* v_hi_2684_, lean_object* v_i_2685_, lean_object* v_k_2686_, lean_object* v_hli_2687_, lean_object* v_hik_2688_, lean_object* v_hkh_2689_, lean_object* v_hhn_2690_){
_start:
{
size_t v_lo_boxed_2691_; size_t v_hi_boxed_2692_; size_t v_i_boxed_2693_; size_t v_k_boxed_2694_; lean_object* v_res_2695_; 
v_lo_boxed_2691_ = lean_unbox_usize(v_lo_2683_);
lean_dec(v_lo_2683_);
v_hi_boxed_2692_ = lean_unbox_usize(v_hi_2684_);
lean_dec(v_hi_2684_);
v_i_boxed_2693_ = lean_unbox_usize(v_i_2685_);
lean_dec(v_i_2685_);
v_k_boxed_2694_ = lean_unbox_usize(v_k_2686_);
lean_dec(v_k_2686_);
v_res_2695_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1(v_n_2681_, v_as_2682_, v_lo_boxed_2691_, v_hi_boxed_2692_, v_i_boxed_2693_, v_k_boxed_2694_, v_hli_2687_, v_hik_2688_, v_hkh_2689_, v_hhn_2690_);
lean_dec(v_n_2681_);
return v_res_2695_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__0(lean_object* v_fst_2696_, uint8_t v___x_2697_, uint8_t v___x_2698_, lean_object* v_toPure_2699_, lean_object* v_____x_2700_){
_start:
{
lean_object* v_fst_2701_; lean_object* v_snd_2702_; lean_object* v___x_2704_; uint8_t v_isShared_2705_; uint8_t v_isSharedCheck_2711_; 
v_fst_2701_ = lean_ctor_get(v_____x_2700_, 0);
v_snd_2702_ = lean_ctor_get(v_____x_2700_, 1);
v_isSharedCheck_2711_ = !lean_is_exclusive(v_____x_2700_);
if (v_isSharedCheck_2711_ == 0)
{
v___x_2704_ = v_____x_2700_;
v_isShared_2705_ = v_isSharedCheck_2711_;
goto v_resetjp_2703_;
}
else
{
lean_inc(v_snd_2702_);
lean_inc(v_fst_2701_);
lean_dec(v_____x_2700_);
v___x_2704_ = lean_box(0);
v_isShared_2705_ = v_isSharedCheck_2711_;
goto v_resetjp_2703_;
}
v_resetjp_2703_:
{
lean_object* v___x_2706_; lean_object* v___x_2708_; 
v___x_2706_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2706_, 0, v_fst_2696_);
lean_ctor_set(v___x_2706_, 1, v_fst_2701_);
lean_ctor_set_uint8(v___x_2706_, sizeof(void*)*2, v___x_2697_);
lean_ctor_set_uint8(v___x_2706_, sizeof(void*)*2 + 1, v___x_2698_);
if (v_isShared_2705_ == 0)
{
lean_ctor_set(v___x_2704_, 0, v___x_2706_);
v___x_2708_ = v___x_2704_;
goto v_reusejp_2707_;
}
else
{
lean_object* v_reuseFailAlloc_2710_; 
v_reuseFailAlloc_2710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2710_, 0, v___x_2706_);
lean_ctor_set(v_reuseFailAlloc_2710_, 1, v_snd_2702_);
v___x_2708_ = v_reuseFailAlloc_2710_;
goto v_reusejp_2707_;
}
v_reusejp_2707_:
{
lean_object* v___x_2709_; 
v___x_2709_ = lean_apply_2(v_toPure_2699_, lean_box(0), v___x_2708_);
return v___x_2709_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__0___boxed(lean_object* v_fst_2712_, lean_object* v___x_2713_, lean_object* v___x_2714_, lean_object* v_toPure_2715_, lean_object* v_____x_2716_){
_start:
{
uint8_t v___x_2449__boxed_2717_; uint8_t v___x_2450__boxed_2718_; lean_object* v_res_2719_; 
v___x_2449__boxed_2717_ = lean_unbox(v___x_2713_);
v___x_2450__boxed_2718_ = lean_unbox(v___x_2714_);
v_res_2719_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__0(v_fst_2712_, v___x_2449__boxed_2717_, v___x_2450__boxed_2718_, v_toPure_2715_, v_____x_2716_);
return v_res_2719_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__2(lean_object* v_e_u2081_2720_, uint8_t v___x_2721_, lean_object* v_toPure_2722_, lean_object* v_re_2723_, lean_object* v_fst_2724_, lean_object* v_fst_2725_, lean_object* v_snd_2726_, lean_object* v_fst_2727_, lean_object* v_inst_2728_, lean_object* v_toBind_2729_, uint8_t v___x_2730_, lean_object* v_____x_2731_){
_start:
{
lean_object* v_fst_2732_; lean_object* v_snd_2733_; lean_object* v___x_2735_; uint8_t v_isShared_2736_; uint8_t v_isSharedCheck_2754_; 
v_fst_2732_ = lean_ctor_get(v_____x_2731_, 0);
v_snd_2733_ = lean_ctor_get(v_____x_2731_, 1);
v_isSharedCheck_2754_ = !lean_is_exclusive(v_____x_2731_);
if (v_isSharedCheck_2754_ == 0)
{
v___x_2735_ = v_____x_2731_;
v_isShared_2736_ = v_isSharedCheck_2754_;
goto v_resetjp_2734_;
}
else
{
lean_inc(v_snd_2733_);
lean_inc(v_fst_2732_);
lean_dec(v_____x_2731_);
v___x_2735_ = lean_box(0);
v_isShared_2736_ = v_isSharedCheck_2754_;
goto v_resetjp_2734_;
}
v_resetjp_2734_:
{
size_t v___x_2737_; size_t v___x_2738_; uint8_t v___x_2739_; 
v___x_2737_ = lean_ptr_addr(v_e_u2081_2720_);
v___x_2738_ = lean_ptr_addr(v_fst_2732_);
v___x_2739_ = lean_usize_dec_eq(v___x_2737_, v___x_2738_);
if (v___x_2739_ == 0)
{
lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___f_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v___f_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; 
lean_del_object(v___x_2735_);
v___x_2740_ = lean_box(v___x_2721_);
v___x_2741_ = lean_box(v___x_2739_);
lean_inc(v_toPure_2722_);
lean_inc(v_fst_2732_);
v___f_2742_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2742_, 0, v_fst_2732_);
lean_closure_set(v___f_2742_, 1, v___x_2740_);
lean_closure_set(v___f_2742_, 2, v___x_2741_);
lean_closure_set(v___f_2742_, 3, v_toPure_2722_);
v___x_2743_ = l_Lean_Grind_Linarith_Expr_renameVars(v_re_2723_, v_fst_2724_);
v___x_2744_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___boxed), 11, 6);
lean_closure_set(v___x_2744_, 0, v_fst_2725_);
lean_closure_set(v___x_2744_, 1, v_snd_2726_);
lean_closure_set(v___x_2744_, 2, v_e_u2081_2720_);
lean_closure_set(v___x_2744_, 3, v_fst_2732_);
lean_closure_set(v___x_2744_, 4, v___x_2743_);
lean_closure_set(v___x_2744_, 5, v_fst_2727_);
v___x_2745_ = lean_apply_2(v_inst_2728_, lean_box(0), v___x_2744_);
v___f_2746_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2746_, 0, v_snd_2733_);
lean_closure_set(v___f_2746_, 1, v_toPure_2722_);
lean_inc(v_toBind_2729_);
v___x_2747_ = lean_apply_4(v_toBind_2729_, lean_box(0), lean_box(0), v___x_2745_, v___f_2746_);
v___x_2748_ = lean_apply_4(v_toBind_2729_, lean_box(0), lean_box(0), v___x_2747_, v___f_2742_);
return v___x_2748_;
}
else
{
lean_object* v___x_2749_; lean_object* v___x_2751_; 
lean_dec(v_fst_2732_);
lean_dec(v_toBind_2729_);
lean_dec(v_inst_2728_);
lean_dec(v_fst_2727_);
lean_dec_ref(v_snd_2726_);
lean_dec_ref(v_fst_2725_);
lean_dec(v_re_2723_);
lean_dec_ref(v_e_u2081_2720_);
v___x_2749_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2749_, 0, v___x_2721_);
lean_ctor_set_uint8(v___x_2749_, 1, v___x_2730_);
if (v_isShared_2736_ == 0)
{
lean_ctor_set(v___x_2735_, 0, v___x_2749_);
v___x_2751_ = v___x_2735_;
goto v_reusejp_2750_;
}
else
{
lean_object* v_reuseFailAlloc_2753_; 
v_reuseFailAlloc_2753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2753_, 0, v___x_2749_);
lean_ctor_set(v_reuseFailAlloc_2753_, 1, v_snd_2733_);
v___x_2751_ = v_reuseFailAlloc_2753_;
goto v_reusejp_2750_;
}
v_reusejp_2750_:
{
lean_object* v___x_2752_; 
v___x_2752_ = lean_apply_2(v_toPure_2722_, lean_box(0), v___x_2751_);
return v___x_2752_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__2___boxed(lean_object* v_e_u2081_2755_, lean_object* v___x_2756_, lean_object* v_toPure_2757_, lean_object* v_re_2758_, lean_object* v_fst_2759_, lean_object* v_fst_2760_, lean_object* v_snd_2761_, lean_object* v_fst_2762_, lean_object* v_inst_2763_, lean_object* v_toBind_2764_, lean_object* v___x_2765_, lean_object* v_____x_2766_){
_start:
{
uint8_t v___x_2482__boxed_2767_; uint8_t v___x_2488__boxed_2768_; lean_object* v_res_2769_; 
v___x_2482__boxed_2767_ = lean_unbox(v___x_2756_);
v___x_2488__boxed_2768_ = lean_unbox(v___x_2765_);
v_res_2769_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__2(v_e_u2081_2755_, v___x_2482__boxed_2767_, v_toPure_2757_, v_re_2758_, v_fst_2759_, v_fst_2760_, v_snd_2761_, v_fst_2762_, v_inst_2763_, v_toBind_2764_, v___x_2488__boxed_2768_, v_____x_2766_);
lean_dec_ref(v_fst_2759_);
return v_res_2769_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__3(lean_object* v_p_2770_, lean_object* v_fst_2771_, lean_object* v_fst_2772_, lean_object* v_snd_2773_, lean_object* v_e_u2081_2774_, uint8_t v___x_2775_, lean_object* v_toPure_2776_, lean_object* v_re_2777_, lean_object* v_inst_2778_, lean_object* v_toBind_2779_, uint8_t v___x_2780_, lean_object* v_inst_2781_, lean_object* v_____x_2782_){
_start:
{
lean_object* v_fst_2783_; lean_object* v_snd_2784_; lean_object* v_one_x3f_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v_fst_2788_; lean_object* v_snd_2789_; lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___f_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___f_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; 
v_fst_2783_ = lean_ctor_get(v_____x_2782_, 0);
lean_inc(v_fst_2783_);
v_snd_2784_ = lean_ctor_get(v_____x_2782_, 1);
lean_inc(v_snd_2784_);
lean_dec_ref(v_____x_2782_);
v_one_x3f_2785_ = lean_ctor_get(v_fst_2783_, 2);
lean_inc(v_one_x3f_2785_);
lean_dec(v_fst_2783_);
v___x_2786_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(v_p_2770_, v_fst_2771_);
lean_inc_ref(v_snd_2773_);
lean_inc_ref(v_fst_2772_);
v___x_2787_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly(v_fst_2772_, v_snd_2773_, v_one_x3f_2785_, v___x_2786_);
v_fst_2788_ = lean_ctor_get(v___x_2787_, 0);
lean_inc(v_fst_2788_);
v_snd_2789_ = lean_ctor_get(v___x_2787_, 1);
lean_inc(v_snd_2789_);
lean_dec_ref(v___x_2787_);
v___x_2790_ = lean_box(v___x_2775_);
v___x_2791_ = lean_box(v___x_2780_);
lean_inc_n(v_toBind_2779_, 2);
lean_inc(v_toPure_2776_);
v___f_2792_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__2___boxed), 12, 11);
lean_closure_set(v___f_2792_, 0, v_e_u2081_2774_);
lean_closure_set(v___f_2792_, 1, v___x_2790_);
lean_closure_set(v___f_2792_, 2, v_toPure_2776_);
lean_closure_set(v___f_2792_, 3, v_re_2777_);
lean_closure_set(v___f_2792_, 4, v_fst_2771_);
lean_closure_set(v___f_2792_, 5, v_fst_2772_);
lean_closure_set(v___f_2792_, 6, v_snd_2773_);
lean_closure_set(v___f_2792_, 7, v_fst_2788_);
lean_closure_set(v___f_2792_, 8, v_inst_2778_);
lean_closure_set(v___f_2792_, 9, v_toBind_2779_);
lean_closure_set(v___f_2792_, 10, v___x_2791_);
v___x_2793_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_shareCommon___boxed), 8, 1);
lean_closure_set(v___x_2793_, 0, v_snd_2789_);
v___x_2794_ = lean_apply_2(v_inst_2781_, lean_box(0), v___x_2793_);
v___f_2795_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2795_, 0, v_snd_2784_);
lean_closure_set(v___f_2795_, 1, v_toPure_2776_);
v___x_2796_ = lean_apply_4(v_toBind_2779_, lean_box(0), lean_box(0), v___x_2794_, v___f_2795_);
v___x_2797_ = lean_apply_4(v_toBind_2779_, lean_box(0), lean_box(0), v___x_2796_, v___f_2792_);
return v___x_2797_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__3___boxed(lean_object* v_p_2798_, lean_object* v_fst_2799_, lean_object* v_fst_2800_, lean_object* v_snd_2801_, lean_object* v_e_u2081_2802_, lean_object* v___x_2803_, lean_object* v_toPure_2804_, lean_object* v_re_2805_, lean_object* v_inst_2806_, lean_object* v_toBind_2807_, lean_object* v___x_2808_, lean_object* v_inst_2809_, lean_object* v_____x_2810_){
_start:
{
uint8_t v___x_2555__boxed_2811_; uint8_t v___x_2557__boxed_2812_; lean_object* v_res_2813_; 
v___x_2555__boxed_2811_ = lean_unbox(v___x_2803_);
v___x_2557__boxed_2812_ = lean_unbox(v___x_2808_);
v_res_2813_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__3(v_p_2798_, v_fst_2799_, v_fst_2800_, v_snd_2801_, v_e_u2081_2802_, v___x_2555__boxed_2811_, v_toPure_2804_, v_re_2805_, v_inst_2806_, v_toBind_2807_, v___x_2557__boxed_2812_, v_inst_2809_, v_____x_2810_);
lean_dec(v_p_2798_);
return v_res_2813_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__1(lean_object* v_p_2814_, lean_object* v_fst_2815_, lean_object* v_e_u2081_2816_, uint8_t v___x_2817_, lean_object* v_toPure_2818_, lean_object* v_re_2819_, lean_object* v_inst_2820_, lean_object* v_toBind_2821_, uint8_t v___x_2822_, lean_object* v_inst_2823_, lean_object* v_____x_2824_){
_start:
{
lean_object* v_fst_2825_; lean_object* v_snd_2826_; lean_object* v_fst_2827_; lean_object* v_snd_2828_; lean_object* v___x_2830_; uint8_t v_isShared_2831_; uint8_t v_isSharedCheck_2840_; 
v_fst_2825_ = lean_ctor_get(v_____x_2824_, 0);
lean_inc(v_fst_2825_);
v_snd_2826_ = lean_ctor_get(v_____x_2824_, 1);
lean_inc(v_snd_2826_);
lean_dec_ref(v_____x_2824_);
v_fst_2827_ = lean_ctor_get(v_fst_2825_, 0);
v_snd_2828_ = lean_ctor_get(v_fst_2825_, 1);
v_isSharedCheck_2840_ = !lean_is_exclusive(v_fst_2825_);
if (v_isSharedCheck_2840_ == 0)
{
v___x_2830_ = v_fst_2825_;
v_isShared_2831_ = v_isSharedCheck_2840_;
goto v_resetjp_2829_;
}
else
{
lean_inc(v_snd_2828_);
lean_inc(v_fst_2827_);
lean_dec(v_fst_2825_);
v___x_2830_ = lean_box(0);
v_isShared_2831_ = v_isSharedCheck_2840_;
goto v_resetjp_2829_;
}
v_resetjp_2829_:
{
lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___f_2834_; lean_object* v___x_2836_; 
v___x_2832_ = lean_box(v___x_2817_);
v___x_2833_ = lean_box(v___x_2822_);
lean_inc(v_toBind_2821_);
lean_inc(v_toPure_2818_);
v___f_2834_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__3___boxed), 13, 12);
lean_closure_set(v___f_2834_, 0, v_p_2814_);
lean_closure_set(v___f_2834_, 1, v_fst_2827_);
lean_closure_set(v___f_2834_, 2, v_fst_2815_);
lean_closure_set(v___f_2834_, 3, v_snd_2828_);
lean_closure_set(v___f_2834_, 4, v_e_u2081_2816_);
lean_closure_set(v___f_2834_, 5, v___x_2832_);
lean_closure_set(v___f_2834_, 6, v_toPure_2818_);
lean_closure_set(v___f_2834_, 7, v_re_2819_);
lean_closure_set(v___f_2834_, 8, v_inst_2820_);
lean_closure_set(v___f_2834_, 9, v_toBind_2821_);
lean_closure_set(v___f_2834_, 10, v___x_2833_);
lean_closure_set(v___f_2834_, 11, v_inst_2823_);
lean_inc(v_snd_2826_);
if (v_isShared_2831_ == 0)
{
lean_ctor_set(v___x_2830_, 1, v_snd_2826_);
lean_ctor_set(v___x_2830_, 0, v_snd_2826_);
v___x_2836_ = v___x_2830_;
goto v_reusejp_2835_;
}
else
{
lean_object* v_reuseFailAlloc_2839_; 
v_reuseFailAlloc_2839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2839_, 0, v_snd_2826_);
lean_ctor_set(v_reuseFailAlloc_2839_, 1, v_snd_2826_);
v___x_2836_ = v_reuseFailAlloc_2839_;
goto v_reusejp_2835_;
}
v_reusejp_2835_:
{
lean_object* v___x_2837_; lean_object* v___x_2838_; 
v___x_2837_ = lean_apply_2(v_toPure_2818_, lean_box(0), v___x_2836_);
v___x_2838_ = lean_apply_4(v_toBind_2821_, lean_box(0), lean_box(0), v___x_2837_, v___f_2834_);
return v___x_2838_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__1___boxed(lean_object* v_p_2841_, lean_object* v_fst_2842_, lean_object* v_e_u2081_2843_, lean_object* v___x_2844_, lean_object* v_toPure_2845_, lean_object* v_re_2846_, lean_object* v_inst_2847_, lean_object* v_toBind_2848_, lean_object* v___x_2849_, lean_object* v_inst_2850_, lean_object* v_____x_2851_){
_start:
{
uint8_t v___x_2605__boxed_2852_; uint8_t v___x_2607__boxed_2853_; lean_object* v_res_2854_; 
v___x_2605__boxed_2852_ = lean_unbox(v___x_2844_);
v___x_2607__boxed_2853_ = lean_unbox(v___x_2849_);
v_res_2854_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__1(v_p_2841_, v_fst_2842_, v_e_u2081_2843_, v___x_2605__boxed_2852_, v_toPure_2845_, v_re_2846_, v_inst_2847_, v_toBind_2848_, v___x_2607__boxed_2853_, v_inst_2850_, v_____x_2851_);
return v_res_2854_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__4(lean_object* v_p_2855_, lean_object* v_e_u2081_2856_, uint8_t v___x_2857_, lean_object* v_toPure_2858_, lean_object* v_re_2859_, lean_object* v_inst_2860_, lean_object* v_toBind_2861_, uint8_t v___x_2862_, lean_object* v_inst_2863_, lean_object* v_inst_2864_, lean_object* v_____x_2865_){
_start:
{
lean_object* v_fst_2866_; lean_object* v_snd_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___f_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; 
v_fst_2866_ = lean_ctor_get(v_____x_2865_, 0);
lean_inc(v_fst_2866_);
v_snd_2867_ = lean_ctor_get(v_____x_2865_, 1);
lean_inc(v_snd_2867_);
lean_dec_ref(v_____x_2865_);
v___x_2868_ = lean_box(v___x_2857_);
v___x_2869_ = lean_box(v___x_2862_);
lean_inc(v_toBind_2861_);
lean_inc(v_re_2859_);
v___f_2870_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__1___boxed), 11, 10);
lean_closure_set(v___f_2870_, 0, v_p_2855_);
lean_closure_set(v___f_2870_, 1, v_fst_2866_);
lean_closure_set(v___f_2870_, 2, v_e_u2081_2856_);
lean_closure_set(v___f_2870_, 3, v___x_2868_);
lean_closure_set(v___f_2870_, 4, v_toPure_2858_);
lean_closure_set(v___f_2870_, 5, v_re_2859_);
lean_closure_set(v___f_2870_, 6, v_inst_2860_);
lean_closure_set(v___f_2870_, 7, v_toBind_2861_);
lean_closure_set(v___f_2870_, 8, v___x_2869_);
lean_closure_set(v___f_2870_, 9, v_inst_2863_);
v___x_2871_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg(v_inst_2864_, v_re_2859_, v_snd_2867_);
v___x_2872_ = lean_apply_4(v_toBind_2861_, lean_box(0), lean_box(0), v___x_2871_, v___f_2870_);
return v___x_2872_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__4___boxed(lean_object* v_p_2873_, lean_object* v_e_u2081_2874_, lean_object* v___x_2875_, lean_object* v_toPure_2876_, lean_object* v_re_2877_, lean_object* v_inst_2878_, lean_object* v_toBind_2879_, lean_object* v___x_2880_, lean_object* v_inst_2881_, lean_object* v_inst_2882_, lean_object* v_____x_2883_){
_start:
{
uint8_t v___x_2654__boxed_2884_; uint8_t v___x_2656__boxed_2885_; lean_object* v_res_2886_; 
v___x_2654__boxed_2884_ = lean_unbox(v___x_2875_);
v___x_2656__boxed_2885_ = lean_unbox(v___x_2880_);
v_res_2886_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__4(v_p_2873_, v_e_u2081_2874_, v___x_2654__boxed_2884_, v_toPure_2876_, v_re_2877_, v_inst_2878_, v_toBind_2879_, v___x_2656__boxed_2885_, v_inst_2881_, v_inst_2882_, v_____x_2883_);
return v_res_2886_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg(lean_object* v_inst_2887_, lean_object* v_inst_2888_, lean_object* v_inst_2889_, lean_object* v_e_u2081_2890_, lean_object* v_n_2891_, lean_object* v_a_2892_, lean_object* v_a_2893_){
_start:
{
lean_object* v_re_2894_; 
v_re_2894_ = lean_ctor_get(v_n_2891_, 1);
if (lean_obj_tag(v_re_2894_) == 1)
{
lean_object* v_toApplicative_2895_; lean_object* v___x_2897_; uint8_t v_isShared_2898_; uint8_t v_isSharedCheck_2907_; 
lean_dec_ref(v_e_u2081_2890_);
lean_dec(v_inst_2889_);
lean_dec(v_inst_2888_);
v_toApplicative_2895_ = lean_ctor_get(v_inst_2887_, 0);
v_isSharedCheck_2907_ = !lean_is_exclusive(v_inst_2887_);
if (v_isSharedCheck_2907_ == 0)
{
lean_object* v_unused_2908_; 
v_unused_2908_ = lean_ctor_get(v_inst_2887_, 1);
lean_dec(v_unused_2908_);
v___x_2897_ = v_inst_2887_;
v_isShared_2898_ = v_isSharedCheck_2907_;
goto v_resetjp_2896_;
}
else
{
lean_inc(v_toApplicative_2895_);
lean_dec(v_inst_2887_);
v___x_2897_ = lean_box(0);
v_isShared_2898_ = v_isSharedCheck_2907_;
goto v_resetjp_2896_;
}
v_resetjp_2896_:
{
uint8_t v_kept_2899_; lean_object* v_toPure_2900_; uint8_t v___x_2901_; lean_object* v___x_2902_; lean_object* v___x_2904_; 
v_kept_2899_ = lean_ctor_get_uint8(v_n_2891_, sizeof(void*)*3);
lean_dec_ref(v_n_2891_);
v_toPure_2900_ = lean_ctor_get(v_toApplicative_2895_, 1);
lean_inc(v_toPure_2900_);
lean_dec_ref(v_toApplicative_2895_);
v___x_2901_ = 0;
v___x_2902_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2902_, 0, v_kept_2899_);
lean_ctor_set_uint8(v___x_2902_, 1, v___x_2901_);
if (v_isShared_2898_ == 0)
{
lean_ctor_set(v___x_2897_, 1, v_a_2893_);
lean_ctor_set(v___x_2897_, 0, v___x_2902_);
v___x_2904_ = v___x_2897_;
goto v_reusejp_2903_;
}
else
{
lean_object* v_reuseFailAlloc_2906_; 
v_reuseFailAlloc_2906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2906_, 0, v___x_2902_);
lean_ctor_set(v_reuseFailAlloc_2906_, 1, v_a_2893_);
v___x_2904_ = v_reuseFailAlloc_2906_;
goto v_reusejp_2903_;
}
v_reusejp_2903_:
{
lean_object* v___x_2905_; 
v___x_2905_ = lean_apply_2(v_toPure_2900_, lean_box(0), v___x_2904_);
return v___x_2905_;
}
}
}
else
{
lean_object* v_toApplicative_2909_; lean_object* v_p_2910_; lean_object* v_toBind_2911_; lean_object* v_toPure_2912_; uint8_t v___x_2913_; uint8_t v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___f_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; 
lean_inc(v_re_2894_);
v_toApplicative_2909_ = lean_ctor_get(v_inst_2887_, 0);
v_p_2910_ = lean_ctor_get(v_n_2891_, 2);
lean_inc(v_p_2910_);
lean_dec_ref(v_n_2891_);
v_toBind_2911_ = lean_ctor_get(v_inst_2887_, 1);
lean_inc_n(v_toBind_2911_, 2);
v_toPure_2912_ = lean_ctor_get(v_toApplicative_2909_, 1);
lean_inc_n(v_toPure_2912_, 2);
v___x_2913_ = 0;
v___x_2914_ = 1;
v___x_2915_ = lean_box(v___x_2914_);
v___x_2916_ = lean_box(v___x_2913_);
v___f_2917_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__4___boxed), 11, 10);
lean_closure_set(v___f_2917_, 0, v_p_2910_);
lean_closure_set(v___f_2917_, 1, v_e_u2081_2890_);
lean_closure_set(v___f_2917_, 2, v___x_2915_);
lean_closure_set(v___f_2917_, 3, v_toPure_2912_);
lean_closure_set(v___f_2917_, 4, v_re_2894_);
lean_closure_set(v___f_2917_, 5, v_inst_2889_);
lean_closure_set(v___f_2917_, 6, v_toBind_2911_);
lean_closure_set(v___f_2917_, 7, v___x_2916_);
lean_closure_set(v___f_2917_, 8, v_inst_2888_);
lean_closure_set(v___f_2917_, 9, v_inst_2887_);
lean_inc_ref(v_a_2892_);
v___x_2918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2918_, 0, v_a_2892_);
lean_ctor_set(v___x_2918_, 1, v_a_2893_);
v___x_2919_ = lean_apply_2(v_toPure_2912_, lean_box(0), v___x_2918_);
v___x_2920_ = lean_apply_4(v_toBind_2911_, lean_box(0), lean_box(0), v___x_2919_, v___f_2917_);
return v___x_2920_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___boxed(lean_object* v_inst_2921_, lean_object* v_inst_2922_, lean_object* v_inst_2923_, lean_object* v_e_u2081_2924_, lean_object* v_n_2925_, lean_object* v_a_2926_, lean_object* v_a_2927_){
_start:
{
lean_object* v_res_2928_; 
v_res_2928_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg(v_inst_2921_, v_inst_2922_, v_inst_2923_, v_e_u2081_2924_, v_n_2925_, v_a_2926_, v_a_2927_);
lean_dec_ref(v_a_2926_);
return v_res_2928_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify(lean_object* v_m_2929_, lean_object* v_inst_2930_, lean_object* v_inst_2931_, lean_object* v_inst_2932_, lean_object* v_e_u2081_2933_, lean_object* v_n_2934_, lean_object* v_a_2935_, lean_object* v_a_2936_){
_start:
{
lean_object* v___x_2937_; 
v___x_2937_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg(v_inst_2930_, v_inst_2931_, v_inst_2932_, v_e_u2081_2933_, v_n_2934_, v_a_2935_, v_a_2936_);
return v___x_2937_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___boxed(lean_object* v_m_2938_, lean_object* v_inst_2939_, lean_object* v_inst_2940_, lean_object* v_inst_2941_, lean_object* v_e_u2081_2942_, lean_object* v_n_2943_, lean_object* v_a_2944_, lean_object* v_a_2945_){
_start:
{
lean_object* v_res_2946_; 
v_res_2946_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify(v_m_2938_, v_inst_2939_, v_inst_2940_, v_inst_2941_, v_e_u2081_2942_, v_n_2943_, v_a_2944_, v_a_2945_);
lean_dec_ref(v_a_2944_);
return v_res_2946_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___lam__0(lean_object* v_snd_2947_, lean_object* v_toPure_2948_, lean_object* v_a_2949_){
_start:
{
lean_object* v___x_2950_; lean_object* v___x_2951_; 
v___x_2950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2950_, 0, v_a_2949_);
lean_ctor_set(v___x_2950_, 1, v_snd_2947_);
v___x_2951_ = lean_apply_2(v_toPure_2948_, lean_box(0), v___x_2950_);
return v___x_2951_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___lam__1(lean_object* v_toApplicative_2952_, lean_object* v_e_2953_, lean_object* v_e_u2081_2954_, lean_object* v_r_2955_, lean_object* v_inst_2956_, lean_object* v_toBind_2957_, lean_object* v_____x_2958_){
_start:
{
lean_object* v_fst_2959_; lean_object* v_snd_2960_; lean_object* v_toPure_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___f_2964_; lean_object* v___x_2965_; 
v_fst_2959_ = lean_ctor_get(v_____x_2958_, 0);
lean_inc(v_fst_2959_);
v_snd_2960_ = lean_ctor_get(v_____x_2958_, 1);
lean_inc(v_snd_2960_);
lean_dec_ref(v_____x_2958_);
v_toPure_2961_ = lean_ctor_get(v_toApplicative_2952_, 1);
lean_inc(v_toPure_2961_);
lean_dec_ref(v_toApplicative_2952_);
v___x_2962_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults___boxed), 11, 4);
lean_closure_set(v___x_2962_, 0, v_e_2953_);
lean_closure_set(v___x_2962_, 1, v_e_u2081_2954_);
lean_closure_set(v___x_2962_, 2, v_r_2955_);
lean_closure_set(v___x_2962_, 3, v_fst_2959_);
v___x_2963_ = lean_apply_2(v_inst_2956_, lean_box(0), v___x_2962_);
v___f_2964_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2964_, 0, v_snd_2960_);
lean_closure_set(v___f_2964_, 1, v_toPure_2961_);
v___x_2965_ = lean_apply_4(v_toBind_2957_, lean_box(0), lean_box(0), v___x_2963_, v___f_2964_);
return v___x_2965_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(lean_object* v_inst_2966_, lean_object* v_inst_2967_, lean_object* v_inst_2968_, lean_object* v_e_2969_, lean_object* v_n_2970_, lean_object* v_a_2971_, lean_object* v_a_2972_){
_start:
{
lean_object* v_r_2973_; lean_object* v_toApplicative_2974_; lean_object* v_toBind_2975_; lean_object* v_e_u2081_2976_; lean_object* v___f_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; 
v_r_2973_ = lean_ctor_get(v_n_2970_, 0);
v_toApplicative_2974_ = lean_ctor_get(v_inst_2966_, 0);
v_toBind_2975_ = lean_ctor_get(v_inst_2966_, 1);
lean_inc_n(v_toBind_2975_, 2);
v_e_u2081_2976_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_e_2969_, v_r_2973_);
lean_inc(v_inst_2967_);
lean_inc_ref(v_r_2973_);
lean_inc_ref(v_e_u2081_2976_);
lean_inc_ref(v_toApplicative_2974_);
v___f_2977_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___lam__1), 7, 6);
lean_closure_set(v___f_2977_, 0, v_toApplicative_2974_);
lean_closure_set(v___f_2977_, 1, v_e_2969_);
lean_closure_set(v___f_2977_, 2, v_e_u2081_2976_);
lean_closure_set(v___f_2977_, 3, v_r_2973_);
lean_closure_set(v___f_2977_, 4, v_inst_2967_);
lean_closure_set(v___f_2977_, 5, v_toBind_2975_);
v___x_2978_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg(v_inst_2966_, v_inst_2967_, v_inst_2968_, v_e_u2081_2976_, v_n_2970_, v_a_2971_, v_a_2972_);
v___x_2979_ = lean_apply_4(v_toBind_2975_, lean_box(0), lean_box(0), v___x_2978_, v___f_2977_);
return v___x_2979_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___boxed(lean_object* v_inst_2980_, lean_object* v_inst_2981_, lean_object* v_inst_2982_, lean_object* v_e_2983_, lean_object* v_n_2984_, lean_object* v_a_2985_, lean_object* v_a_2986_){
_start:
{
lean_object* v_res_2987_; 
v_res_2987_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_2980_, v_inst_2981_, v_inst_2982_, v_e_2983_, v_n_2984_, v_a_2985_, v_a_2986_);
lean_dec_ref(v_a_2985_);
return v_res_2987_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode(lean_object* v_m_2988_, lean_object* v_inst_2989_, lean_object* v_inst_2990_, lean_object* v_inst_2991_, lean_object* v_e_2992_, lean_object* v_n_2993_, lean_object* v_a_2994_, lean_object* v_a_2995_){
_start:
{
lean_object* v___x_2996_; 
v___x_2996_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_2989_, v_inst_2990_, v_inst_2991_, v_e_2992_, v_n_2993_, v_a_2994_, v_a_2995_);
return v___x_2996_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___boxed(lean_object* v_m_2997_, lean_object* v_inst_2998_, lean_object* v_inst_2999_, lean_object* v_inst_3000_, lean_object* v_e_3001_, lean_object* v_n_3002_, lean_object* v_a_3003_, lean_object* v_a_3004_){
_start:
{
lean_object* v_res_3005_; 
v_res_3005_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode(v_m_2997_, v_inst_2998_, v_inst_2999_, v_inst_3000_, v_e_3001_, v_n_3002_, v_a_3003_, v_a_3004_);
lean_dec_ref(v_a_3003_);
return v_res_3005_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__0(lean_object* v_re_3006_, lean_object* v_p_3007_, uint8_t v_kept_3008_, lean_object* v_toPure_3009_, lean_object* v_____x_3010_){
_start:
{
lean_object* v_fst_3011_; lean_object* v_snd_3012_; lean_object* v___x_3014_; uint8_t v_isShared_3015_; uint8_t v_isSharedCheck_3021_; 
v_fst_3011_ = lean_ctor_get(v_____x_3010_, 0);
v_snd_3012_ = lean_ctor_get(v_____x_3010_, 1);
v_isSharedCheck_3021_ = !lean_is_exclusive(v_____x_3010_);
if (v_isSharedCheck_3021_ == 0)
{
v___x_3014_ = v_____x_3010_;
v_isShared_3015_ = v_isSharedCheck_3021_;
goto v_resetjp_3013_;
}
else
{
lean_inc(v_snd_3012_);
lean_inc(v_fst_3011_);
lean_dec(v_____x_3010_);
v___x_3014_ = lean_box(0);
v_isShared_3015_ = v_isSharedCheck_3021_;
goto v_resetjp_3013_;
}
v_resetjp_3013_:
{
lean_object* v___x_3016_; lean_object* v___x_3018_; 
v___x_3016_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3016_, 0, v_fst_3011_);
lean_ctor_set(v___x_3016_, 1, v_re_3006_);
lean_ctor_set(v___x_3016_, 2, v_p_3007_);
lean_ctor_set_uint8(v___x_3016_, sizeof(void*)*3, v_kept_3008_);
if (v_isShared_3015_ == 0)
{
lean_ctor_set(v___x_3014_, 0, v___x_3016_);
v___x_3018_ = v___x_3014_;
goto v_reusejp_3017_;
}
else
{
lean_object* v_reuseFailAlloc_3020_; 
v_reuseFailAlloc_3020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3020_, 0, v___x_3016_);
lean_ctor_set(v_reuseFailAlloc_3020_, 1, v_snd_3012_);
v___x_3018_ = v_reuseFailAlloc_3020_;
goto v_reusejp_3017_;
}
v_reusejp_3017_:
{
lean_object* v___x_3019_; 
v___x_3019_ = lean_apply_2(v_toPure_3009_, lean_box(0), v___x_3018_);
return v___x_3019_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__0___boxed(lean_object* v_re_3022_, lean_object* v_p_3023_, lean_object* v_kept_3024_, lean_object* v_toPure_3025_, lean_object* v_____x_3026_){
_start:
{
uint8_t v_kept_boxed_3027_; lean_object* v_res_3028_; 
v_kept_boxed_3027_ = lean_unbox(v_kept_3024_);
v_res_3028_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__0(v_re_3022_, v_p_3023_, v_kept_boxed_3027_, v_toPure_3025_, v_____x_3026_);
return v_res_3028_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__1(lean_object* v_a_3029_, lean_object* v_toPure_3030_, lean_object* v_a_3031_){
_start:
{
lean_object* v___x_3032_; lean_object* v___x_3033_; 
v___x_3032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3032_, 0, v_a_3031_);
lean_ctor_set(v___x_3032_, 1, v_a_3029_);
v___x_3033_ = lean_apply_2(v_toPure_3030_, lean_box(0), v___x_3032_);
return v___x_3033_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(lean_object* v_inst_3034_, lean_object* v_inst_3035_, lean_object* v_e_3036_, lean_object* v_e_u2082_3037_, lean_object* v_r_u2081_3038_, lean_object* v_n_3039_, lean_object* v_a_3040_){
_start:
{
lean_object* v_toApplicative_3041_; lean_object* v_r_3042_; lean_object* v_re_3043_; lean_object* v_p_3044_; uint8_t v_kept_3045_; lean_object* v_toBind_3046_; lean_object* v_toPure_3047_; lean_object* v___x_3048_; lean_object* v___f_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v___f_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; 
v_toApplicative_3041_ = lean_ctor_get(v_inst_3034_, 0);
lean_inc_ref(v_toApplicative_3041_);
v_r_3042_ = lean_ctor_get(v_n_3039_, 0);
lean_inc_ref(v_r_3042_);
v_re_3043_ = lean_ctor_get(v_n_3039_, 1);
lean_inc(v_re_3043_);
v_p_3044_ = lean_ctor_get(v_n_3039_, 2);
lean_inc(v_p_3044_);
v_kept_3045_ = lean_ctor_get_uint8(v_n_3039_, sizeof(void*)*3);
lean_dec_ref(v_n_3039_);
v_toBind_3046_ = lean_ctor_get(v_inst_3034_, 1);
lean_inc_n(v_toBind_3046_, 2);
lean_dec_ref(v_inst_3034_);
v_toPure_3047_ = lean_ctor_get(v_toApplicative_3041_, 1);
lean_inc_n(v_toPure_3047_, 2);
lean_dec_ref(v_toApplicative_3041_);
v___x_3048_ = lean_box(v_kept_3045_);
v___f_3049_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_3049_, 0, v_re_3043_);
lean_closure_set(v___f_3049_, 1, v_p_3044_);
lean_closure_set(v___f_3049_, 2, v___x_3048_);
lean_closure_set(v___f_3049_, 3, v_toPure_3047_);
v___x_3050_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults___boxed), 11, 4);
lean_closure_set(v___x_3050_, 0, v_e_3036_);
lean_closure_set(v___x_3050_, 1, v_e_u2082_3037_);
lean_closure_set(v___x_3050_, 2, v_r_u2081_3038_);
lean_closure_set(v___x_3050_, 3, v_r_3042_);
v___x_3051_ = lean_apply_2(v_inst_3035_, lean_box(0), v___x_3050_);
v___f_3052_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3052_, 0, v_a_3040_);
lean_closure_set(v___f_3052_, 1, v_toPure_3047_);
v___x_3053_ = lean_apply_4(v_toBind_3046_, lean_box(0), lean_box(0), v___x_3051_, v___f_3052_);
v___x_3054_ = lean_apply_4(v_toBind_3046_, lean_box(0), lean_box(0), v___x_3053_, v___f_3049_);
return v___x_3054_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode(lean_object* v_m_3055_, lean_object* v_inst_3056_, lean_object* v_inst_3057_, lean_object* v_e_3058_, lean_object* v_e_u2082_3059_, lean_object* v_r_u2081_3060_, lean_object* v_n_3061_, lean_object* v_a_3062_, lean_object* v_a_3063_){
_start:
{
lean_object* v___x_3064_; 
v___x_3064_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(v_inst_3056_, v_inst_3057_, v_e_3058_, v_e_u2082_3059_, v_r_u2081_3060_, v_n_3061_, v_a_3063_);
return v___x_3064_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___boxed(lean_object* v_m_3065_, lean_object* v_inst_3066_, lean_object* v_inst_3067_, lean_object* v_e_3068_, lean_object* v_e_u2082_3069_, lean_object* v_r_u2081_3070_, lean_object* v_n_3071_, lean_object* v_a_3072_, lean_object* v_a_3073_){
_start:
{
lean_object* v_res_3074_; 
v_res_3074_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode(v_m_3065_, v_inst_3066_, v_inst_3067_, v_e_3068_, v_e_u2082_3069_, v_r_u2081_3070_, v_n_3071_, v_a_3072_, v_a_3073_);
lean_dec_ref(v_a_3072_);
return v_res_3074_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__0(lean_object* v_k_3075_, lean_object* v_toPure_3076_, uint8_t v_integers_3077_, lean_object* v_____x_3078_){
_start:
{
lean_object* v_fst_3079_; lean_object* v_snd_3080_; lean_object* v___x_3082_; uint8_t v_isShared_3083_; uint8_t v_isSharedCheck_3101_; 
v_fst_3079_ = lean_ctor_get(v_____x_3078_, 0);
v_snd_3080_ = lean_ctor_get(v_____x_3078_, 1);
v_isSharedCheck_3101_ = !lean_is_exclusive(v_____x_3078_);
if (v_isSharedCheck_3101_ == 0)
{
v___x_3082_ = v_____x_3078_;
v_isShared_3083_ = v_isSharedCheck_3101_;
goto v_resetjp_3081_;
}
else
{
lean_inc(v_snd_3080_);
lean_inc(v_fst_3079_);
lean_dec(v_____x_3078_);
v___x_3082_ = lean_box(0);
v_isShared_3083_ = v_isSharedCheck_3101_;
goto v_resetjp_3081_;
}
v_resetjp_3081_:
{
lean_object* v___y_3085_; 
if (v_integers_3077_ == 0)
{
lean_object* v___x_3096_; lean_object* v___x_3097_; 
lean_inc(v_fst_3079_);
v___x_3096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3096_, 0, v_fst_3079_);
lean_inc(v_k_3075_);
v___x_3097_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3097_, 0, v_k_3075_);
lean_ctor_set(v___x_3097_, 1, v___x_3096_);
v___y_3085_ = v___x_3097_;
goto v___jp_3084_;
}
else
{
lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; 
lean_inc(v_k_3075_);
v___x_3098_ = lean_nat_to_int(v_k_3075_);
lean_inc(v_fst_3079_);
v___x_3099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3099_, 0, v_fst_3079_);
v___x_3100_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_3100_, 0, v___x_3098_);
lean_ctor_set(v___x_3100_, 1, v___x_3099_);
v___y_3085_ = v___x_3100_;
goto v___jp_3084_;
}
v___jp_3084_:
{
uint8_t v___x_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; lean_object* v___x_3093_; 
v___x_3086_ = 0;
v___x_3087_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__0));
v___x_3088_ = lean_nat_to_int(v_k_3075_);
v___x_3089_ = lean_box(0);
v___x_3090_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3090_, 0, v___x_3088_);
lean_ctor_set(v___x_3090_, 1, v_fst_3079_);
lean_ctor_set(v___x_3090_, 2, v___x_3089_);
v___x_3091_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3091_, 0, v___x_3087_);
lean_ctor_set(v___x_3091_, 1, v___y_3085_);
lean_ctor_set(v___x_3091_, 2, v___x_3090_);
lean_ctor_set_uint8(v___x_3091_, sizeof(void*)*3, v___x_3086_);
if (v_isShared_3083_ == 0)
{
lean_ctor_set(v___x_3082_, 0, v___x_3091_);
v___x_3093_ = v___x_3082_;
goto v_reusejp_3092_;
}
else
{
lean_object* v_reuseFailAlloc_3095_; 
v_reuseFailAlloc_3095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3095_, 0, v___x_3091_);
lean_ctor_set(v_reuseFailAlloc_3095_, 1, v_snd_3080_);
v___x_3093_ = v_reuseFailAlloc_3095_;
goto v_reusejp_3092_;
}
v_reusejp_3092_:
{
lean_object* v___x_3094_; 
v___x_3094_ = lean_apply_2(v_toPure_3076_, lean_box(0), v___x_3093_);
return v___x_3094_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__0___boxed(lean_object* v_k_3102_, lean_object* v_toPure_3103_, lean_object* v_integers_3104_, lean_object* v_____x_3105_){
_start:
{
uint8_t v_integers_boxed_3106_; lean_object* v_res_3107_; 
v_integers_boxed_3106_ = lean_unbox(v_integers_3104_);
v_res_3107_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__0(v_k_3102_, v_toPure_3103_, v_integers_boxed_3106_, v_____x_3105_);
return v_res_3107_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__1(lean_object* v_inst_3108_, lean_object* v_toBind_3109_, lean_object* v___f_3110_, lean_object* v_____x_3111_){
_start:
{
lean_object* v_fst_3112_; lean_object* v_snd_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; 
v_fst_3112_ = lean_ctor_get(v_____x_3111_, 0);
lean_inc(v_fst_3112_);
v_snd_3113_ = lean_ctor_get(v_____x_3111_, 1);
lean_inc(v_snd_3113_);
lean_dec_ref(v_____x_3111_);
v___x_3114_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg(v_inst_3108_, v_fst_3112_, v_snd_3113_);
v___x_3115_ = lean_apply_4(v_toBind_3109_, lean_box(0), lean_box(0), v___x_3114_, v___f_3110_);
return v___x_3115_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__2(lean_object* v_k_3116_, lean_object* v_toPure_3117_, lean_object* v_inst_3118_, lean_object* v_toBind_3119_, lean_object* v_inst_3120_, lean_object* v_____x_3121_){
_start:
{
lean_object* v_fst_3122_; lean_object* v_snd_3123_; lean_object* v_type_3124_; uint8_t v_integers_3125_; lean_object* v___x_3126_; lean_object* v___f_3127_; lean_object* v___f_3128_; lean_object* v___x_3129_; uint8_t v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; 
v_fst_3122_ = lean_ctor_get(v_____x_3121_, 0);
lean_inc(v_fst_3122_);
v_snd_3123_ = lean_ctor_get(v_____x_3121_, 1);
lean_inc(v_snd_3123_);
lean_dec_ref(v_____x_3121_);
v_type_3124_ = lean_ctor_get(v_fst_3122_, 1);
lean_inc_ref(v_type_3124_);
v_integers_3125_ = lean_ctor_get_uint8(v_fst_3122_, sizeof(void*)*11);
lean_dec(v_fst_3122_);
v___x_3126_ = lean_box(v_integers_3125_);
v___f_3127_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3127_, 0, v_k_3116_);
lean_closure_set(v___f_3127_, 1, v_toPure_3117_);
lean_closure_set(v___f_3127_, 2, v___x_3126_);
lean_inc(v_toBind_3119_);
lean_inc_ref(v_inst_3118_);
v___f_3128_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__1), 4, 3);
lean_closure_set(v___f_3128_, 0, v_inst_3118_);
lean_closure_set(v___f_3128_, 1, v_toBind_3119_);
lean_closure_set(v___f_3128_, 2, v___f_3127_);
v___x_3129_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_3130_ = l_Lean_Expr_isConstOf(v_type_3124_, v___x_3129_);
lean_dec_ref(v_type_3124_);
v___x_3131_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg(v_inst_3118_, v_inst_3120_, v___x_3130_, v_snd_3123_);
v___x_3132_ = lean_apply_4(v_toBind_3119_, lean_box(0), lean_box(0), v___x_3131_, v___f_3128_);
return v___x_3132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg(lean_object* v_inst_3133_, lean_object* v_inst_3134_, lean_object* v_k_3135_, lean_object* v_a_3136_, lean_object* v_a_3137_){
_start:
{
lean_object* v_toApplicative_3138_; lean_object* v_toBind_3139_; lean_object* v_toPure_3140_; lean_object* v___f_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; 
v_toApplicative_3138_ = lean_ctor_get(v_inst_3133_, 0);
v_toBind_3139_ = lean_ctor_get(v_inst_3133_, 1);
lean_inc_n(v_toBind_3139_, 2);
v_toPure_3140_ = lean_ctor_get(v_toApplicative_3138_, 1);
lean_inc_n(v_toPure_3140_, 2);
v___f_3141_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__2), 6, 5);
lean_closure_set(v___f_3141_, 0, v_k_3135_);
lean_closure_set(v___f_3141_, 1, v_toPure_3140_);
lean_closure_set(v___f_3141_, 2, v_inst_3133_);
lean_closure_set(v___f_3141_, 3, v_toBind_3139_);
lean_closure_set(v___f_3141_, 4, v_inst_3134_);
lean_inc_ref(v_a_3136_);
v___x_3142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3142_, 0, v_a_3136_);
lean_ctor_set(v___x_3142_, 1, v_a_3137_);
v___x_3143_ = lean_apply_2(v_toPure_3140_, lean_box(0), v___x_3142_);
v___x_3144_ = lean_apply_4(v_toBind_3139_, lean_box(0), lean_box(0), v___x_3143_, v___f_3141_);
return v___x_3144_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___boxed(lean_object* v_inst_3145_, lean_object* v_inst_3146_, lean_object* v_k_3147_, lean_object* v_a_3148_, lean_object* v_a_3149_){
_start:
{
lean_object* v_res_3150_; 
v_res_3150_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg(v_inst_3145_, v_inst_3146_, v_k_3147_, v_a_3148_, v_a_3149_);
lean_dec_ref(v_a_3148_);
return v_res_3150_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode(lean_object* v_m_3151_, lean_object* v_inst_3152_, lean_object* v_inst_3153_, lean_object* v_k_3154_, lean_object* v_a_3155_, lean_object* v_a_3156_){
_start:
{
lean_object* v___x_3157_; 
v___x_3157_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg(v_inst_3152_, v_inst_3153_, v_k_3154_, v_a_3155_, v_a_3156_);
return v___x_3157_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___boxed(lean_object* v_m_3158_, lean_object* v_inst_3159_, lean_object* v_inst_3160_, lean_object* v_k_3161_, lean_object* v_a_3162_, lean_object* v_a_3163_){
_start:
{
lean_object* v_res_3164_; 
v_res_3164_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode(v_m_3158_, v_inst_3159_, v_inst_3160_, v_k_3161_, v_a_3162_, v_a_3163_);
lean_dec_ref(v_a_3162_);
return v_res_3164_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__0(lean_object* v_inst_3165_, lean_object* v_inst_3166_, lean_object* v_e_3167_, lean_object* v___x_3168_, lean_object* v_r_3169_, lean_object* v_____x_3170_){
_start:
{
lean_object* v_fst_3171_; lean_object* v_snd_3172_; lean_object* v___x_3173_; 
v_fst_3171_ = lean_ctor_get(v_____x_3170_, 0);
lean_inc(v_fst_3171_);
v_snd_3172_ = lean_ctor_get(v_____x_3170_, 1);
lean_inc(v_snd_3172_);
lean_dec_ref(v_____x_3170_);
v___x_3173_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(v_inst_3165_, v_inst_3166_, v_e_3167_, v___x_3168_, v_r_3169_, v_fst_3171_, v_snd_3172_);
return v___x_3173_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__11(lean_object* v_a_3174_, lean_object* v_b_3175_){
_start:
{
lean_object* v___x_3176_; 
v___x_3176_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3176_, 0, v_a_3174_);
lean_ctor_set(v___x_3176_, 1, v_b_3175_);
return v___x_3176_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__8(lean_object* v_pa_3177_, lean_object* v_pb_3178_){
_start:
{
lean_object* v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; 
v___x_3179_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10);
v___x_3180_ = l_Lean_Grind_Linarith_Poly_mul(v_pb_3178_, v___x_3179_);
v___x_3181_ = l_Lean_Grind_Linarith_Poly_combine(v_pa_3177_, v___x_3180_);
return v___x_3181_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__5(lean_object* v_k_3182_, lean_object* v_re_3183_){
_start:
{
lean_object* v___x_3184_; lean_object* v___x_3185_; 
v___x_3184_ = l_Int_toNat(v_k_3182_);
v___x_3185_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3185_, 0, v___x_3184_);
lean_ctor_set(v___x_3185_, 1, v_re_3183_);
return v___x_3185_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__5___boxed(lean_object* v_k_3186_, lean_object* v_re_3187_){
_start:
{
lean_object* v_res_3188_; 
v_res_3188_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__5(v_k_3186_, v_re_3187_);
lean_dec(v_k_3186_);
return v_res_3188_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__10(lean_object* v_e_3189_, lean_object* v_inst_3190_, lean_object* v_____x_3191_){
_start:
{
lean_object* v_fst_3192_; lean_object* v_snd_3193_; lean_object* v___x_3194_; uint8_t v___x_3195_; lean_object* v___x_3196_; 
v_fst_3192_ = lean_ctor_get(v_____x_3191_, 0);
lean_inc(v_fst_3192_);
v_snd_3193_ = lean_ctor_get(v_____x_3191_, 1);
lean_inc(v_snd_3193_);
lean_dec_ref(v_____x_3191_);
v___x_3194_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_e_3189_, v_fst_3192_);
v___x_3195_ = 1;
v___x_3196_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_3190_, v___x_3194_, v_fst_3192_, v___x_3195_, v_snd_3193_);
return v___x_3196_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__10___boxed(lean_object* v_e_3197_, lean_object* v_inst_3198_, lean_object* v_____x_3199_){
_start:
{
lean_object* v_res_3200_; 
v_res_3200_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__10(v_e_3197_, v_inst_3198_, v_____x_3199_);
lean_dec_ref(v_e_3197_);
return v_res_3200_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__3(lean_object* v___y_3201_, lean_object* v_toPure_3202_, lean_object* v_a_3203_){
_start:
{
lean_object* v___x_3204_; lean_object* v___x_3205_; 
v___x_3204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3204_, 0, v_a_3203_);
lean_ctor_set(v___x_3204_, 1, v___y_3201_);
v___x_3205_ = lean_apply_2(v_toPure_3202_, lean_box(0), v___x_3204_);
return v___x_3205_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__4(lean_object* v_e_3206_, lean_object* v_inst_3207_, lean_object* v_toPure_3208_, lean_object* v_toBind_3209_, lean_object* v___f_3210_, lean_object* v_fa_3211_, lean_object* v_f_3212_, lean_object* v_a_3213_, lean_object* v_b_3214_, lean_object* v_ra_3215_, lean_object* v_rb_3216_, lean_object* v_h_u2081_3217_, lean_object* v_h_u2082_3218_, lean_object* v___y_3219_, lean_object* v___y_3220_){
_start:
{
lean_object* v___x_3221_; lean_object* v___x_3222_; lean_object* v___f_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; 
v___x_3221_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___boxed), 16, 9);
lean_closure_set(v___x_3221_, 0, v_e_3206_);
lean_closure_set(v___x_3221_, 1, v_fa_3211_);
lean_closure_set(v___x_3221_, 2, v_f_3212_);
lean_closure_set(v___x_3221_, 3, v_a_3213_);
lean_closure_set(v___x_3221_, 4, v_b_3214_);
lean_closure_set(v___x_3221_, 5, v_ra_3215_);
lean_closure_set(v___x_3221_, 6, v_rb_3216_);
lean_closure_set(v___x_3221_, 7, lean_box(0));
lean_closure_set(v___x_3221_, 8, lean_box(0));
v___x_3222_ = lean_apply_2(v_inst_3207_, lean_box(0), v___x_3221_);
v___f_3223_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__3), 3, 2);
lean_closure_set(v___f_3223_, 0, v___y_3220_);
lean_closure_set(v___f_3223_, 1, v_toPure_3208_);
lean_inc(v_toBind_3209_);
v___x_3224_ = lean_apply_4(v_toBind_3209_, lean_box(0), lean_box(0), v___x_3222_, v___f_3223_);
v___x_3225_ = lean_apply_4(v_toBind_3209_, lean_box(0), lean_box(0), v___x_3224_, v___f_3210_);
return v___x_3225_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__4___boxed(lean_object* v_e_3226_, lean_object* v_inst_3227_, lean_object* v_toPure_3228_, lean_object* v_toBind_3229_, lean_object* v___f_3230_, lean_object* v_fa_3231_, lean_object* v_f_3232_, lean_object* v_a_3233_, lean_object* v_b_3234_, lean_object* v_ra_3235_, lean_object* v_rb_3236_, lean_object* v_h_u2081_3237_, lean_object* v_h_u2082_3238_, lean_object* v___y_3239_, lean_object* v___y_3240_){
_start:
{
lean_object* v_res_3241_; 
v_res_3241_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__4(v_e_3226_, v_inst_3227_, v_toPure_3228_, v_toBind_3229_, v___f_3230_, v_fa_3231_, v_f_3232_, v_a_3233_, v_b_3234_, v_ra_3235_, v_rb_3236_, v_h_u2081_3237_, v_h_u2082_3238_, v___y_3239_, v___y_3240_);
lean_dec_ref(v___y_3239_);
return v_res_3241_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__9(lean_object* v_a_3242_, lean_object* v_b_3243_){
_start:
{
lean_object* v___x_3244_; 
v___x_3244_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_3244_, 0, v_a_3242_);
lean_ctor_set(v___x_3244_, 1, v_b_3243_);
return v___x_3244_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__25(lean_object* v_toPure_3245_, lean_object* v_toBind_3246_, lean_object* v___x_3247_, lean_object* v___y_3248_, lean_object* v___y_3249_){
_start:
{
lean_object* v___f_3250_; lean_object* v___x_3251_; 
v___f_3250_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__3), 3, 2);
lean_closure_set(v___f_3250_, 0, v___y_3249_);
lean_closure_set(v___f_3250_, 1, v_toPure_3245_);
v___x_3251_ = lean_apply_4(v_toBind_3246_, lean_box(0), lean_box(0), v___x_3247_, v___f_3250_);
return v___x_3251_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__25___boxed(lean_object* v_toPure_3252_, lean_object* v_toBind_3253_, lean_object* v___x_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_){
_start:
{
lean_object* v_res_3257_; 
v_res_3257_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__25(v_toPure_3252_, v_toBind_3253_, v___x_3254_, v___y_3255_, v___y_3256_);
lean_dec_ref(v___y_3255_);
return v_res_3257_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17(lean_object* v_snd_3258_, lean_object* v_toPure_3259_, lean_object* v_a_3260_){
_start:
{
lean_object* v___x_3261_; lean_object* v___x_3262_; 
v___x_3261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3261_, 0, v_a_3260_);
lean_ctor_set(v___x_3261_, 1, v_snd_3258_);
v___x_3262_ = lean_apply_2(v_toPure_3259_, lean_box(0), v___x_3261_);
return v___x_3262_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__38(lean_object* v_e_3263_, lean_object* v_fn_3264_, lean_object* v_arg_3265_, lean_object* v_inst_3266_, lean_object* v_toPure_3267_, lean_object* v_toBind_3268_, lean_object* v___f_3269_, lean_object* v_____x_3270_){
_start:
{
lean_object* v_fst_3271_; lean_object* v_snd_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___f_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; 
v_fst_3271_ = lean_ctor_get(v_____x_3270_, 0);
lean_inc(v_fst_3271_);
v_snd_3272_ = lean_ctor_get(v_____x_3270_, 1);
lean_inc(v_snd_3272_);
lean_dec_ref(v_____x_3270_);
v___x_3273_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkCongrArg___boxed), 12, 5);
lean_closure_set(v___x_3273_, 0, v_e_3263_);
lean_closure_set(v___x_3273_, 1, v_fn_3264_);
lean_closure_set(v___x_3273_, 2, v_arg_3265_);
lean_closure_set(v___x_3273_, 3, v_fst_3271_);
lean_closure_set(v___x_3273_, 4, lean_box(0));
v___x_3274_ = lean_apply_2(v_inst_3266_, lean_box(0), v___x_3273_);
v___f_3275_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_3275_, 0, v_snd_3272_);
lean_closure_set(v___f_3275_, 1, v_toPure_3267_);
lean_inc(v_toBind_3268_);
v___x_3276_ = lean_apply_4(v_toBind_3268_, lean_box(0), lean_box(0), v___x_3274_, v___f_3275_);
v___x_3277_ = lean_apply_4(v_toBind_3268_, lean_box(0), lean_box(0), v___x_3276_, v___f_3269_);
return v___x_3277_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13(lean_object* v_snd_3278_, lean_object* v_toPure_3279_, lean_object* v_a_3280_){
_start:
{
lean_object* v___x_3281_; lean_object* v___x_3282_; 
v___x_3281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3281_, 0, v_a_3280_);
lean_ctor_set(v___x_3281_, 1, v_snd_3278_);
v___x_3282_ = lean_apply_2(v_toPure_3279_, lean_box(0), v___x_3281_);
return v___x_3282_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__44(lean_object* v_inst_3283_, lean_object* v_inst_3284_, lean_object* v_a_3285_, uint8_t v___x_3286_, lean_object* v_toPure_3287_, lean_object* v_e_3288_, lean_object* v_toBind_3289_, lean_object* v___f_3290_, lean_object* v_____x_3291_){
_start:
{
lean_object* v_fst_3292_; 
v_fst_3292_ = lean_ctor_get(v_____x_3291_, 0);
if (lean_obj_tag(v_fst_3292_) == 1)
{
lean_object* v_snd_3293_; lean_object* v___x_3295_; uint8_t v_isShared_3296_; uint8_t v_isSharedCheck_3309_; 
lean_inc_ref(v_fst_3292_);
lean_dec(v___f_3290_);
lean_dec(v_toBind_3289_);
lean_dec_ref(v_e_3288_);
v_snd_3293_ = lean_ctor_get(v_____x_3291_, 1);
v_isSharedCheck_3309_ = !lean_is_exclusive(v_____x_3291_);
if (v_isSharedCheck_3309_ == 0)
{
lean_object* v_unused_3310_; 
v_unused_3310_ = lean_ctor_get(v_____x_3291_, 0);
lean_dec(v_unused_3310_);
v___x_3295_ = v_____x_3291_;
v_isShared_3296_ = v_isSharedCheck_3309_;
goto v_resetjp_3294_;
}
else
{
lean_inc(v_snd_3293_);
lean_dec(v_____x_3291_);
v___x_3295_ = lean_box(0);
v_isShared_3296_ = v_isSharedCheck_3309_;
goto v_resetjp_3294_;
}
v_resetjp_3294_:
{
lean_object* v_val_3297_; lean_object* v___x_3298_; uint8_t v___x_3299_; 
v_val_3297_ = lean_ctor_get(v_fst_3292_, 0);
lean_inc(v_val_3297_);
lean_dec_ref_known(v_fst_3292_, 1);
v___x_3298_ = lean_unsigned_to_nat(0u);
v___x_3299_ = lean_nat_dec_eq(v_val_3297_, v___x_3298_);
if (v___x_3299_ == 0)
{
lean_object* v___x_3300_; 
lean_del_object(v___x_3295_);
lean_dec(v_toPure_3287_);
v___x_3300_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg(v_inst_3283_, v_inst_3284_, v_val_3297_, v_a_3285_, v_snd_3293_);
return v___x_3300_;
}
else
{
lean_object* v___x_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; lean_object* v___x_3304_; lean_object* v___x_3306_; 
lean_dec(v_val_3297_);
lean_dec(v_inst_3284_);
lean_dec_ref(v_inst_3283_);
v___x_3301_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3301_, 0, v___x_3286_);
lean_ctor_set_uint8(v___x_3301_, 1, v___x_3286_);
v___x_3302_ = lean_box(0);
v___x_3303_ = lean_box(0);
v___x_3304_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3304_, 0, v___x_3301_);
lean_ctor_set(v___x_3304_, 1, v___x_3302_);
lean_ctor_set(v___x_3304_, 2, v___x_3303_);
lean_ctor_set_uint8(v___x_3304_, sizeof(void*)*3, v___x_3286_);
if (v_isShared_3296_ == 0)
{
lean_ctor_set(v___x_3295_, 0, v___x_3304_);
v___x_3306_ = v___x_3295_;
goto v_reusejp_3305_;
}
else
{
lean_object* v_reuseFailAlloc_3308_; 
v_reuseFailAlloc_3308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3308_, 0, v___x_3304_);
lean_ctor_set(v_reuseFailAlloc_3308_, 1, v_snd_3293_);
v___x_3306_ = v_reuseFailAlloc_3308_;
goto v_reusejp_3305_;
}
v_reusejp_3305_:
{
lean_object* v___x_3307_; 
v___x_3307_ = lean_apply_2(v_toPure_3287_, lean_box(0), v___x_3306_);
return v___x_3307_;
}
}
}
}
else
{
lean_object* v_snd_3311_; lean_object* v___x_3312_; lean_object* v___x_3313_; lean_object* v___f_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; 
lean_dec_ref(v_inst_3283_);
v_snd_3311_ = lean_ctor_get(v_____x_3291_, 1);
lean_inc(v_snd_3311_);
lean_dec_ref(v_____x_3291_);
v___x_3312_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed), 8, 1);
lean_closure_set(v___x_3312_, 0, v_e_3288_);
v___x_3313_ = lean_apply_2(v_inst_3284_, lean_box(0), v___x_3312_);
v___f_3314_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13), 3, 2);
lean_closure_set(v___f_3314_, 0, v_snd_3311_);
lean_closure_set(v___f_3314_, 1, v_toPure_3287_);
lean_inc(v_toBind_3289_);
v___x_3315_ = lean_apply_4(v_toBind_3289_, lean_box(0), lean_box(0), v___x_3313_, v___f_3314_);
v___x_3316_ = lean_apply_4(v_toBind_3289_, lean_box(0), lean_box(0), v___x_3315_, v___f_3290_);
return v___x_3316_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__44___boxed(lean_object* v_inst_3317_, lean_object* v_inst_3318_, lean_object* v_a_3319_, lean_object* v___x_3320_, lean_object* v_toPure_3321_, lean_object* v_e_3322_, lean_object* v_toBind_3323_, lean_object* v___f_3324_, lean_object* v_____x_3325_){
_start:
{
uint8_t v___x_18966__boxed_3326_; lean_object* v_res_3327_; 
v___x_18966__boxed_3326_ = lean_unbox(v___x_3320_);
v_res_3327_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__44(v_inst_3317_, v_inst_3318_, v_a_3319_, v___x_18966__boxed_3326_, v_toPure_3321_, v_e_3322_, v_toBind_3323_, v___f_3324_, v_____x_3325_);
lean_dec_ref(v_a_3319_);
return v_res_3327_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__0(void){
_start:
{
lean_object* v___x_3328_; lean_object* v___f_3329_; 
v___x_3328_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___f_3329_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3329_, 0, v___x_3328_);
return v___f_3329_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41(lean_object* v___f_3332_, lean_object* v_a_3333_, lean_object* v_toBind_3334_, lean_object* v___f_3335_, lean_object* v_arg_3336_, lean_object* v_fst_3337_, uint8_t v___x_3338_, lean_object* v_toPure_3339_, lean_object* v_____x_3340_){
_start:
{
lean_object* v_fst_3341_; lean_object* v_snd_3342_; lean_object* v___x_3344_; uint8_t v_isShared_3345_; uint8_t v_isSharedCheck_3365_; 
v_fst_3341_ = lean_ctor_get(v_____x_3340_, 0);
v_snd_3342_ = lean_ctor_get(v_____x_3340_, 1);
v_isSharedCheck_3365_ = !lean_is_exclusive(v_____x_3340_);
if (v_isSharedCheck_3365_ == 0)
{
v___x_3344_ = v_____x_3340_;
v_isShared_3345_ = v_isSharedCheck_3365_;
goto v_resetjp_3343_;
}
else
{
lean_inc(v_snd_3342_);
lean_inc(v_fst_3341_);
lean_dec(v_____x_3340_);
v___x_3344_ = lean_box(0);
v_isShared_3345_ = v_isSharedCheck_3365_;
goto v_resetjp_3343_;
}
v_resetjp_3343_:
{
lean_object* v___f_3349_; lean_object* v___x_3350_; lean_object* v___x_3351_; uint8_t v___x_3352_; 
v___f_3349_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__0);
v___x_3350_ = l_Lean_Expr_rawNatLit_x3f(v_arg_3336_);
v___x_3351_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__1));
v___x_3352_ = l_instBEqOption_beq___redArg(v___f_3349_, v___x_3350_, v___x_3351_);
if (v___x_3352_ == 0)
{
lean_del_object(v___x_3344_);
lean_dec(v_fst_3341_);
lean_dec(v_toPure_3339_);
goto v___jp_3346_;
}
else
{
lean_object* v_zeroNum_3353_; size_t v___x_3354_; size_t v___x_3355_; uint8_t v___x_3356_; 
v_zeroNum_3353_ = lean_ctor_get(v_fst_3337_, 6);
v___x_3354_ = lean_ptr_addr(v_zeroNum_3353_);
v___x_3355_ = lean_ptr_addr(v_fst_3341_);
lean_dec(v_fst_3341_);
v___x_3356_ = lean_usize_dec_eq(v___x_3354_, v___x_3355_);
if (v___x_3356_ == 0)
{
lean_del_object(v___x_3344_);
lean_dec(v_toPure_3339_);
goto v___jp_3346_;
}
else
{
lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; lean_object* v___x_3362_; 
lean_dec(v___f_3335_);
lean_dec(v_toBind_3334_);
lean_dec(v___f_3332_);
v___x_3357_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3357_, 0, v___x_3338_);
lean_ctor_set_uint8(v___x_3357_, 1, v___x_3338_);
v___x_3358_ = lean_box(0);
v___x_3359_ = lean_box(0);
v___x_3360_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3360_, 0, v___x_3357_);
lean_ctor_set(v___x_3360_, 1, v___x_3358_);
lean_ctor_set(v___x_3360_, 2, v___x_3359_);
lean_ctor_set_uint8(v___x_3360_, sizeof(void*)*3, v___x_3338_);
if (v_isShared_3345_ == 0)
{
lean_ctor_set(v___x_3344_, 0, v___x_3360_);
v___x_3362_ = v___x_3344_;
goto v_reusejp_3361_;
}
else
{
lean_object* v_reuseFailAlloc_3364_; 
v_reuseFailAlloc_3364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3364_, 0, v___x_3360_);
lean_ctor_set(v_reuseFailAlloc_3364_, 1, v_snd_3342_);
v___x_3362_ = v_reuseFailAlloc_3364_;
goto v_reusejp_3361_;
}
v_reusejp_3361_:
{
lean_object* v___x_3363_; 
v___x_3363_ = lean_apply_2(v_toPure_3339_, lean_box(0), v___x_3362_);
return v___x_3363_;
}
}
}
v___jp_3346_:
{
lean_object* v___x_3347_; lean_object* v___x_3348_; 
lean_inc_ref(v_a_3333_);
v___x_3347_ = lean_apply_2(v___f_3332_, v_a_3333_, v_snd_3342_);
v___x_3348_ = lean_apply_4(v_toBind_3334_, lean_box(0), lean_box(0), v___x_3347_, v___f_3335_);
return v___x_3348_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___boxed(lean_object* v___f_3366_, lean_object* v_a_3367_, lean_object* v_toBind_3368_, lean_object* v___f_3369_, lean_object* v_arg_3370_, lean_object* v_fst_3371_, lean_object* v___x_3372_, lean_object* v_toPure_3373_, lean_object* v_____x_3374_){
_start:
{
uint8_t v___x_19041__boxed_3375_; lean_object* v_res_3376_; 
v___x_19041__boxed_3375_ = lean_unbox(v___x_3372_);
v_res_3376_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41(v___f_3366_, v_a_3367_, v_toBind_3368_, v___f_3369_, v_arg_3370_, v_fst_3371_, v___x_19041__boxed_3375_, v_toPure_3373_, v_____x_3374_);
lean_dec_ref(v_fst_3371_);
lean_dec_ref(v_a_3367_);
return v_res_3376_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__36(lean_object* v_inst_3377_, lean_object* v_e_3378_, uint8_t v___x_3379_, lean_object* v_____x_3380_){
_start:
{
lean_object* v_fst_3381_; lean_object* v_snd_3382_; lean_object* v___x_3383_; 
v_fst_3381_ = lean_ctor_get(v_____x_3380_, 0);
lean_inc(v_fst_3381_);
v_snd_3382_ = lean_ctor_get(v_____x_3380_, 1);
lean_inc(v_snd_3382_);
lean_dec_ref(v_____x_3380_);
v___x_3383_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_3377_, v_e_3378_, v_fst_3381_, v___x_3379_, v_snd_3382_);
return v___x_3383_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__36___boxed(lean_object* v_inst_3384_, lean_object* v_e_3385_, lean_object* v___x_3386_, lean_object* v_____x_3387_){
_start:
{
uint8_t v___x_19108__boxed_3388_; lean_object* v_res_3389_; 
v___x_19108__boxed_3388_ = lean_unbox(v___x_3386_);
v_res_3389_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__36(v_inst_3384_, v_e_3385_, v___x_19108__boxed_3388_, v_____x_3387_);
return v_res_3389_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__35(lean_object* v___f_3390_, lean_object* v___y_3391_, lean_object* v_____x_3392_){
_start:
{
lean_object* v_fst_3393_; lean_object* v_snd_3394_; lean_object* v___x_3395_; 
v_fst_3393_ = lean_ctor_get(v_____x_3392_, 0);
lean_inc(v_fst_3393_);
v_snd_3394_ = lean_ctor_get(v_____x_3392_, 1);
lean_inc(v_snd_3394_);
lean_dec_ref(v_____x_3392_);
lean_inc_ref(v___y_3391_);
v___x_3395_ = lean_apply_3(v___f_3390_, v_fst_3393_, v___y_3391_, v_snd_3394_);
return v___x_3395_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__35___boxed(lean_object* v___f_3396_, lean_object* v___y_3397_, lean_object* v_____x_3398_){
_start:
{
lean_object* v_res_3399_; 
v_res_3399_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__35(v___f_3396_, v___y_3397_, v_____x_3398_);
lean_dec_ref(v___y_3397_);
return v_res_3399_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__37(lean_object* v_fst_3400_, uint8_t v___x_3401_, lean_object* v_toPure_3402_, lean_object* v_____x_3403_){
_start:
{
lean_object* v_fst_3404_; lean_object* v_snd_3405_; lean_object* v___x_3407_; uint8_t v_isShared_3408_; uint8_t v_isSharedCheck_3426_; 
v_fst_3404_ = lean_ctor_get(v_____x_3403_, 0);
v_snd_3405_ = lean_ctor_get(v_____x_3403_, 1);
v_isSharedCheck_3426_ = !lean_is_exclusive(v_____x_3403_);
if (v_isSharedCheck_3426_ == 0)
{
v___x_3407_ = v_____x_3403_;
v_isShared_3408_ = v_isSharedCheck_3426_;
goto v_resetjp_3406_;
}
else
{
lean_inc(v_snd_3405_);
lean_inc(v_fst_3404_);
lean_dec(v_____x_3403_);
v___x_3407_ = lean_box(0);
v_isShared_3408_ = v_isSharedCheck_3426_;
goto v_resetjp_3406_;
}
v_resetjp_3406_:
{
lean_object* v_re_3409_; lean_object* v_p_3410_; lean_object* v___x_3412_; uint8_t v_isShared_3413_; uint8_t v_isSharedCheck_3424_; 
v_re_3409_ = lean_ctor_get(v_fst_3400_, 1);
v_p_3410_ = lean_ctor_get(v_fst_3400_, 2);
v_isSharedCheck_3424_ = !lean_is_exclusive(v_fst_3400_);
if (v_isSharedCheck_3424_ == 0)
{
lean_object* v_unused_3425_; 
v_unused_3425_ = lean_ctor_get(v_fst_3400_, 0);
lean_dec(v_unused_3425_);
v___x_3412_ = v_fst_3400_;
v_isShared_3413_ = v_isSharedCheck_3424_;
goto v_resetjp_3411_;
}
else
{
lean_inc(v_p_3410_);
lean_inc(v_re_3409_);
lean_dec(v_fst_3400_);
v___x_3412_ = lean_box(0);
v_isShared_3413_ = v_isSharedCheck_3424_;
goto v_resetjp_3411_;
}
v_resetjp_3411_:
{
lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3418_; 
v___x_3414_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3414_, 0, v_re_3409_);
v___x_3415_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10);
v___x_3416_ = l_Lean_Grind_Linarith_Poly_mul(v_p_3410_, v___x_3415_);
if (v_isShared_3413_ == 0)
{
lean_ctor_set(v___x_3412_, 2, v___x_3416_);
lean_ctor_set(v___x_3412_, 1, v___x_3414_);
lean_ctor_set(v___x_3412_, 0, v_fst_3404_);
v___x_3418_ = v___x_3412_;
goto v_reusejp_3417_;
}
else
{
lean_object* v_reuseFailAlloc_3423_; 
v_reuseFailAlloc_3423_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3423_, 0, v_fst_3404_);
lean_ctor_set(v_reuseFailAlloc_3423_, 1, v___x_3414_);
lean_ctor_set(v_reuseFailAlloc_3423_, 2, v___x_3416_);
v___x_3418_ = v_reuseFailAlloc_3423_;
goto v_reusejp_3417_;
}
v_reusejp_3417_:
{
lean_object* v___x_3420_; 
lean_ctor_set_uint8(v___x_3418_, sizeof(void*)*3, v___x_3401_);
if (v_isShared_3408_ == 0)
{
lean_ctor_set(v___x_3407_, 0, v___x_3418_);
v___x_3420_ = v___x_3407_;
goto v_reusejp_3419_;
}
else
{
lean_object* v_reuseFailAlloc_3422_; 
v_reuseFailAlloc_3422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3422_, 0, v___x_3418_);
lean_ctor_set(v_reuseFailAlloc_3422_, 1, v_snd_3405_);
v___x_3420_ = v_reuseFailAlloc_3422_;
goto v_reusejp_3419_;
}
v_reusejp_3419_:
{
lean_object* v___x_3421_; 
v___x_3421_ = lean_apply_2(v_toPure_3402_, lean_box(0), v___x_3420_);
return v___x_3421_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__37___boxed(lean_object* v_fst_3427_, lean_object* v___x_3428_, lean_object* v_toPure_3429_, lean_object* v_____x_3430_){
_start:
{
uint8_t v___x_19142__boxed_3431_; lean_object* v_res_3432_; 
v___x_19142__boxed_3431_ = lean_unbox(v___x_3428_);
v_res_3432_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__37(v_fst_3427_, v___x_19142__boxed_3431_, v_toPure_3429_, v_____x_3430_);
return v_res_3432_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__26(lean_object* v_snd_3433_, lean_object* v_toPure_3434_, lean_object* v_a_3435_){
_start:
{
lean_object* v___x_3436_; lean_object* v___x_3437_; 
v___x_3436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3436_, 0, v_a_3435_);
lean_ctor_set(v___x_3436_, 1, v_snd_3433_);
v___x_3437_ = lean_apply_2(v_toPure_3434_, lean_box(0), v___x_3436_);
return v___x_3437_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__42(lean_object* v_toPure_3438_, lean_object* v_toBind_3439_, lean_object* v___x_3440_, lean_object* v___f_3441_, lean_object* v_fst_3442_, lean_object* v_e_3443_, lean_object* v_fn_3444_, lean_object* v_arg_3445_, lean_object* v_inst_3446_, lean_object* v___f_3447_, lean_object* v_____x_3448_){
_start:
{
lean_object* v_fst_3449_; uint8_t v___x_3450_; 
v_fst_3449_ = lean_ctor_get(v_____x_3448_, 0);
v___x_3450_ = lean_unbox(v_fst_3449_);
if (v___x_3450_ == 0)
{
lean_object* v_snd_3451_; lean_object* v___f_3452_; lean_object* v___x_3453_; lean_object* v___x_3454_; 
lean_dec(v___f_3447_);
lean_dec(v_inst_3446_);
lean_dec_ref(v_arg_3445_);
lean_dec_ref(v_fn_3444_);
lean_dec_ref(v_e_3443_);
lean_dec_ref(v_fst_3442_);
v_snd_3451_ = lean_ctor_get(v_____x_3448_, 1);
lean_inc(v_snd_3451_);
lean_dec_ref(v_____x_3448_);
v___f_3452_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__26), 3, 2);
lean_closure_set(v___f_3452_, 0, v_snd_3451_);
lean_closure_set(v___f_3452_, 1, v_toPure_3438_);
lean_inc(v_toBind_3439_);
v___x_3453_ = lean_apply_4(v_toBind_3439_, lean_box(0), lean_box(0), v___x_3440_, v___f_3452_);
v___x_3454_ = lean_apply_4(v_toBind_3439_, lean_box(0), lean_box(0), v___x_3453_, v___f_3441_);
return v___x_3454_;
}
else
{
lean_object* v_snd_3455_; lean_object* v_r_3456_; lean_object* v___x_3457_; lean_object* v___x_3458_; lean_object* v___f_3459_; lean_object* v___x_3460_; lean_object* v___x_3461_; 
lean_dec(v___f_3441_);
lean_dec(v___x_3440_);
v_snd_3455_ = lean_ctor_get(v_____x_3448_, 1);
lean_inc(v_snd_3455_);
lean_dec_ref(v_____x_3448_);
v_r_3456_ = lean_ctor_get(v_fst_3442_, 0);
lean_inc_ref(v_r_3456_);
lean_dec_ref(v_fst_3442_);
v___x_3457_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkCongrArg___boxed), 12, 5);
lean_closure_set(v___x_3457_, 0, v_e_3443_);
lean_closure_set(v___x_3457_, 1, v_fn_3444_);
lean_closure_set(v___x_3457_, 2, v_arg_3445_);
lean_closure_set(v___x_3457_, 3, v_r_3456_);
lean_closure_set(v___x_3457_, 4, lean_box(0));
v___x_3458_ = lean_apply_2(v_inst_3446_, lean_box(0), v___x_3457_);
v___f_3459_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_3459_, 0, v_snd_3455_);
lean_closure_set(v___f_3459_, 1, v_toPure_3438_);
lean_inc(v_toBind_3439_);
v___x_3460_ = lean_apply_4(v_toBind_3439_, lean_box(0), lean_box(0), v___x_3458_, v___f_3459_);
v___x_3461_ = lean_apply_4(v_toBind_3439_, lean_box(0), lean_box(0), v___x_3460_, v___f_3447_);
return v___x_3461_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__39(lean_object* v_inst_3462_, lean_object* v_inst_3463_, lean_object* v_inst_3464_, lean_object* v_arg_3465_, lean_object* v_fst_3466_, lean_object* v_a_3467_, lean_object* v_toBind_3468_, lean_object* v___f_3469_, lean_object* v_____x_3470_){
_start:
{
lean_object* v_snd_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; 
v_snd_3471_ = lean_ctor_get(v_____x_3470_, 1);
lean_inc(v_snd_3471_);
lean_dec_ref(v_____x_3470_);
v___x_3472_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3462_, v_inst_3463_, v_inst_3464_, v_arg_3465_, v_fst_3466_, v_a_3467_, v_snd_3471_);
v___x_3473_ = lean_apply_4(v_toBind_3468_, lean_box(0), lean_box(0), v___x_3472_, v___f_3469_);
return v___x_3473_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__39___boxed(lean_object* v_inst_3474_, lean_object* v_inst_3475_, lean_object* v_inst_3476_, lean_object* v_arg_3477_, lean_object* v_fst_3478_, lean_object* v_a_3479_, lean_object* v_toBind_3480_, lean_object* v___f_3481_, lean_object* v_____x_3482_){
_start:
{
lean_object* v_res_3483_; 
v_res_3483_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__39(v_inst_3474_, v_inst_3475_, v_inst_3476_, v_arg_3477_, v_fst_3478_, v_a_3479_, v_toBind_3480_, v___f_3481_, v_____x_3482_);
lean_dec_ref(v_a_3479_);
return v_res_3483_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__40(uint8_t v___x_3484_, lean_object* v_toPure_3485_, lean_object* v_inst_3486_, lean_object* v_inst_3487_, lean_object* v_inst_3488_, lean_object* v_arg_3489_, lean_object* v_a_3490_, lean_object* v_toBind_3491_, lean_object* v___f_3492_, lean_object* v___x_3493_, lean_object* v_e_3494_, lean_object* v_fn_3495_, lean_object* v_val_3496_, lean_object* v_____x_3497_){
_start:
{
lean_object* v_fst_3498_; lean_object* v_snd_3499_; lean_object* v___x_3500_; lean_object* v___f_3501_; lean_object* v___f_3502_; lean_object* v___f_3503_; lean_object* v___x_3504_; lean_object* v___x_3505_; 
v_fst_3498_ = lean_ctor_get(v_____x_3497_, 0);
lean_inc_n(v_fst_3498_, 3);
v_snd_3499_ = lean_ctor_get(v_____x_3497_, 1);
lean_inc(v_snd_3499_);
lean_dec_ref(v_____x_3497_);
v___x_3500_ = lean_box(v___x_3484_);
lean_inc(v_toPure_3485_);
v___f_3501_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__37___boxed), 4, 3);
lean_closure_set(v___f_3501_, 0, v_fst_3498_);
lean_closure_set(v___f_3501_, 1, v___x_3500_);
lean_closure_set(v___f_3501_, 2, v_toPure_3485_);
lean_inc_n(v_toBind_3491_, 2);
lean_inc_ref(v_a_3490_);
lean_inc_ref(v_arg_3489_);
lean_inc_n(v_inst_3487_, 2);
lean_inc_ref(v_inst_3486_);
v___f_3502_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__39___boxed), 9, 8);
lean_closure_set(v___f_3502_, 0, v_inst_3486_);
lean_closure_set(v___f_3502_, 1, v_inst_3487_);
lean_closure_set(v___f_3502_, 2, v_inst_3488_);
lean_closure_set(v___f_3502_, 3, v_arg_3489_);
lean_closure_set(v___f_3502_, 4, v_fst_3498_);
lean_closure_set(v___f_3502_, 5, v_a_3490_);
lean_closure_set(v___f_3502_, 6, v_toBind_3491_);
lean_closure_set(v___f_3502_, 7, v___f_3492_);
lean_inc_ref(v_fn_3495_);
v___f_3503_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__42), 11, 10);
lean_closure_set(v___f_3503_, 0, v_toPure_3485_);
lean_closure_set(v___f_3503_, 1, v_toBind_3491_);
lean_closure_set(v___f_3503_, 2, v___x_3493_);
lean_closure_set(v___f_3503_, 3, v___f_3502_);
lean_closure_set(v___f_3503_, 4, v_fst_3498_);
lean_closure_set(v___f_3503_, 5, v_e_3494_);
lean_closure_set(v___f_3503_, 6, v_fn_3495_);
lean_closure_set(v___f_3503_, 7, v_arg_3489_);
lean_closure_set(v___f_3503_, 8, v_inst_3487_);
lean_closure_set(v___f_3503_, 9, v___f_3501_);
v___x_3504_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(v_inst_3486_, v_inst_3487_, v_val_3496_, v_fn_3495_, v_snd_3499_);
v___x_3505_ = lean_apply_4(v_toBind_3491_, lean_box(0), lean_box(0), v___x_3504_, v___f_3503_);
return v___x_3505_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__40___boxed(lean_object* v___x_3506_, lean_object* v_toPure_3507_, lean_object* v_inst_3508_, lean_object* v_inst_3509_, lean_object* v_inst_3510_, lean_object* v_arg_3511_, lean_object* v_a_3512_, lean_object* v_toBind_3513_, lean_object* v___f_3514_, lean_object* v___x_3515_, lean_object* v_e_3516_, lean_object* v_fn_3517_, lean_object* v_val_3518_, lean_object* v_____x_3519_){
_start:
{
uint8_t v___x_19268__boxed_3520_; lean_object* v_res_3521_; 
v___x_19268__boxed_3520_ = lean_unbox(v___x_3506_);
v_res_3521_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__40(v___x_19268__boxed_3520_, v_toPure_3507_, v_inst_3508_, v_inst_3509_, v_inst_3510_, v_arg_3511_, v_a_3512_, v_toBind_3513_, v___f_3514_, v___x_3515_, v_e_3516_, v_fn_3517_, v_val_3518_, v_____x_3519_);
lean_dec_ref(v_a_3512_);
return v_res_3521_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__12(lean_object* v_expr_3522_, lean_object* v_inst_3523_, lean_object* v_inst_3524_, lean_object* v_e_3525_, lean_object* v_fst_3526_, lean_object* v_____x_3527_){
_start:
{
lean_object* v_fst_3528_; lean_object* v_snd_3529_; uint8_t v___x_3530_; lean_object* v___x_3531_; lean_object* v___x_3532_; 
v_fst_3528_ = lean_ctor_get(v_____x_3527_, 0);
lean_inc(v_fst_3528_);
v_snd_3529_ = lean_ctor_get(v_____x_3527_, 1);
lean_inc(v_snd_3529_);
lean_dec_ref(v_____x_3527_);
v___x_3530_ = 0;
lean_inc_ref(v_expr_3522_);
v___x_3531_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3531_, 0, v_expr_3522_);
lean_ctor_set(v___x_3531_, 1, v_fst_3528_);
lean_ctor_set_uint8(v___x_3531_, sizeof(void*)*2, v___x_3530_);
lean_ctor_set_uint8(v___x_3531_, sizeof(void*)*2 + 1, v___x_3530_);
v___x_3532_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(v_inst_3523_, v_inst_3524_, v_e_3525_, v_expr_3522_, v___x_3531_, v_fst_3526_, v_snd_3529_);
return v___x_3532_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__14(lean_object* v_expr_3533_, lean_object* v_inst_3534_, lean_object* v_inst_3535_, lean_object* v_e_3536_, lean_object* v_toPure_3537_, lean_object* v_toBind_3538_, lean_object* v_____x_3539_){
_start:
{
lean_object* v_fst_3540_; lean_object* v_snd_3541_; lean_object* v___f_3542_; lean_object* v___x_3543_; lean_object* v___x_3544_; lean_object* v___f_3545_; lean_object* v___x_3546_; lean_object* v___x_3547_; 
v_fst_3540_ = lean_ctor_get(v_____x_3539_, 0);
lean_inc(v_fst_3540_);
v_snd_3541_ = lean_ctor_get(v_____x_3539_, 1);
lean_inc(v_snd_3541_);
lean_dec_ref(v_____x_3539_);
lean_inc(v_inst_3535_);
lean_inc_ref(v_expr_3533_);
v___f_3542_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__12), 6, 5);
lean_closure_set(v___f_3542_, 0, v_expr_3533_);
lean_closure_set(v___f_3542_, 1, v_inst_3534_);
lean_closure_set(v___f_3542_, 2, v_inst_3535_);
lean_closure_set(v___f_3542_, 3, v_e_3536_);
lean_closure_set(v___f_3542_, 4, v_fst_3540_);
v___x_3543_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_mkEqRefl___boxed), 8, 1);
lean_closure_set(v___x_3543_, 0, v_expr_3533_);
v___x_3544_ = lean_apply_2(v_inst_3535_, lean_box(0), v___x_3543_);
v___f_3545_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13), 3, 2);
lean_closure_set(v___f_3545_, 0, v_snd_3541_);
lean_closure_set(v___f_3545_, 1, v_toPure_3537_);
lean_inc(v_toBind_3538_);
v___x_3546_ = lean_apply_4(v_toBind_3538_, lean_box(0), lean_box(0), v___x_3544_, v___f_3545_);
v___x_3547_ = lean_apply_4(v_toBind_3538_, lean_box(0), lean_box(0), v___x_3546_, v___f_3542_);
return v___x_3547_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15(lean_object* v___f_3548_, lean_object* v_fn_3549_, lean_object* v_fn_3550_, lean_object* v_arg_3551_, lean_object* v_arg_3552_, lean_object* v_fst_3553_, lean_object* v___y_3554_, lean_object* v_____x_3555_){
_start:
{
lean_object* v_fst_3556_; lean_object* v_snd_3557_; lean_object* v___x_3558_; 
v_fst_3556_ = lean_ctor_get(v_____x_3555_, 0);
lean_inc(v_fst_3556_);
v_snd_3557_ = lean_ctor_get(v_____x_3555_, 1);
lean_inc(v_snd_3557_);
lean_dec_ref(v_____x_3555_);
lean_inc_ref(v___y_3554_);
v___x_3558_ = lean_apply_10(v___f_3548_, v_fn_3549_, v_fn_3550_, v_arg_3551_, v_arg_3552_, v_fst_3553_, v_fst_3556_, lean_box(0), lean_box(0), v___y_3554_, v_snd_3557_);
return v___x_3558_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15___boxed(lean_object* v___f_3559_, lean_object* v_fn_3560_, lean_object* v_fn_3561_, lean_object* v_arg_3562_, lean_object* v_arg_3563_, lean_object* v_fst_3564_, lean_object* v___y_3565_, lean_object* v_____x_3566_){
_start:
{
lean_object* v_res_3567_; 
v_res_3567_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15(v___f_3559_, v_fn_3560_, v_fn_3561_, v_arg_3562_, v_arg_3563_, v_fst_3564_, v___y_3565_, v_____x_3566_);
lean_dec_ref(v___y_3565_);
return v_res_3567_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__27(lean_object* v___f_3568_, lean_object* v_fn_3569_, lean_object* v_fn_3570_, lean_object* v_arg_3571_, lean_object* v_arg_3572_, lean_object* v___y_3573_, lean_object* v_inst_3574_, lean_object* v_inst_3575_, lean_object* v_inst_3576_, lean_object* v_fst_3577_, lean_object* v_toBind_3578_, lean_object* v_____x_3579_){
_start:
{
lean_object* v_fst_3580_; lean_object* v_snd_3581_; lean_object* v___f_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; 
v_fst_3580_ = lean_ctor_get(v_____x_3579_, 0);
lean_inc(v_fst_3580_);
v_snd_3581_ = lean_ctor_get(v_____x_3579_, 1);
lean_inc(v_snd_3581_);
lean_dec_ref(v_____x_3579_);
lean_inc_ref(v___y_3573_);
lean_inc_ref(v_arg_3572_);
v___f_3582_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15___boxed), 8, 7);
lean_closure_set(v___f_3582_, 0, v___f_3568_);
lean_closure_set(v___f_3582_, 1, v_fn_3569_);
lean_closure_set(v___f_3582_, 2, v_fn_3570_);
lean_closure_set(v___f_3582_, 3, v_arg_3571_);
lean_closure_set(v___f_3582_, 4, v_arg_3572_);
lean_closure_set(v___f_3582_, 5, v_fst_3580_);
lean_closure_set(v___f_3582_, 6, v___y_3573_);
v___x_3583_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3574_, v_inst_3575_, v_inst_3576_, v_arg_3572_, v_fst_3577_, v___y_3573_, v_snd_3581_);
v___x_3584_ = lean_apply_4(v_toBind_3578_, lean_box(0), lean_box(0), v___x_3583_, v___f_3582_);
return v___x_3584_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__27___boxed(lean_object* v___f_3585_, lean_object* v_fn_3586_, lean_object* v_fn_3587_, lean_object* v_arg_3588_, lean_object* v_arg_3589_, lean_object* v___y_3590_, lean_object* v_inst_3591_, lean_object* v_inst_3592_, lean_object* v_inst_3593_, lean_object* v_fst_3594_, lean_object* v_toBind_3595_, lean_object* v_____x_3596_){
_start:
{
lean_object* v_res_3597_; 
v_res_3597_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__27(v___f_3585_, v_fn_3586_, v_fn_3587_, v_arg_3588_, v_arg_3589_, v___y_3590_, v_inst_3591_, v_inst_3592_, v_inst_3593_, v_fst_3594_, v_toBind_3595_, v_____x_3596_);
lean_dec_ref(v___y_3590_);
return v_res_3597_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__28(lean_object* v___x_3598_, lean_object* v___x_3599_, lean_object* v_toPure_3600_, lean_object* v_____x_3601_){
_start:
{
lean_object* v_fst_3602_; lean_object* v_snd_3603_; lean_object* v___x_3605_; uint8_t v_isShared_3606_; uint8_t v_isSharedCheck_3613_; 
v_fst_3602_ = lean_ctor_get(v_____x_3601_, 0);
v_snd_3603_ = lean_ctor_get(v_____x_3601_, 1);
v_isSharedCheck_3613_ = !lean_is_exclusive(v_____x_3601_);
if (v_isSharedCheck_3613_ == 0)
{
v___x_3605_ = v_____x_3601_;
v_isShared_3606_ = v_isSharedCheck_3613_;
goto v_resetjp_3604_;
}
else
{
lean_inc(v_snd_3603_);
lean_inc(v_fst_3602_);
lean_dec(v_____x_3601_);
v___x_3605_ = lean_box(0);
v_isShared_3606_ = v_isSharedCheck_3613_;
goto v_resetjp_3604_;
}
v_resetjp_3604_:
{
uint8_t v___x_3607_; lean_object* v___x_3608_; lean_object* v___x_3610_; 
v___x_3607_ = 0;
v___x_3608_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3608_, 0, v_fst_3602_);
lean_ctor_set(v___x_3608_, 1, v___x_3598_);
lean_ctor_set(v___x_3608_, 2, v___x_3599_);
lean_ctor_set_uint8(v___x_3608_, sizeof(void*)*3, v___x_3607_);
if (v_isShared_3606_ == 0)
{
lean_ctor_set(v___x_3605_, 0, v___x_3608_);
v___x_3610_ = v___x_3605_;
goto v_reusejp_3609_;
}
else
{
lean_object* v_reuseFailAlloc_3612_; 
v_reuseFailAlloc_3612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3612_, 0, v___x_3608_);
lean_ctor_set(v_reuseFailAlloc_3612_, 1, v_snd_3603_);
v___x_3610_ = v_reuseFailAlloc_3612_;
goto v_reusejp_3609_;
}
v_reusejp_3609_:
{
lean_object* v___x_3611_; 
v___x_3611_ = lean_apply_2(v_toPure_3600_, lean_box(0), v___x_3610_);
return v___x_3611_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__31(lean_object* v___x_3614_, lean_object* v_inst_3615_, lean_object* v_inst_3616_, lean_object* v_inst_3617_, lean_object* v_arg_3618_, lean_object* v_fst_3619_, lean_object* v___y_3620_, lean_object* v_toBind_3621_, lean_object* v___f_3622_, lean_object* v_e_3623_, lean_object* v_fn_3624_, lean_object* v_fn_3625_, lean_object* v_arg_3626_, lean_object* v_r_3627_, lean_object* v_r_3628_, lean_object* v_toPure_3629_, lean_object* v___f_3630_, lean_object* v_____x_3631_){
_start:
{
lean_object* v_fst_3632_; lean_object* v_snd_3633_; lean_object* v_maxTerms_3634_; lean_object* v___x_3635_; uint8_t v___x_3636_; 
v_fst_3632_ = lean_ctor_get(v_____x_3631_, 0);
lean_inc(v_fst_3632_);
v_snd_3633_ = lean_ctor_get(v_____x_3631_, 1);
lean_inc(v_snd_3633_);
lean_dec_ref(v_____x_3631_);
v_maxTerms_3634_ = lean_ctor_get(v_fst_3632_, 3);
lean_inc(v_maxTerms_3634_);
lean_dec(v_fst_3632_);
v___x_3635_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength(v___x_3614_);
v___x_3636_ = lean_nat_dec_le(v___x_3635_, v_maxTerms_3634_);
lean_dec(v_maxTerms_3634_);
lean_dec(v___x_3635_);
if (v___x_3636_ == 0)
{
lean_object* v___x_3637_; lean_object* v___x_3638_; 
lean_dec(v___f_3630_);
lean_dec(v_toPure_3629_);
lean_dec_ref(v_r_3628_);
lean_dec_ref(v_r_3627_);
lean_dec_ref(v_arg_3626_);
lean_dec_ref(v_fn_3625_);
lean_dec_ref(v_fn_3624_);
lean_dec_ref(v_e_3623_);
v___x_3637_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3615_, v_inst_3616_, v_inst_3617_, v_arg_3618_, v_fst_3619_, v___y_3620_, v_snd_3633_);
v___x_3638_ = lean_apply_4(v_toBind_3621_, lean_box(0), lean_box(0), v___x_3637_, v___f_3622_);
return v___x_3638_;
}
else
{
lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___f_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; 
lean_dec(v___f_3622_);
lean_dec_ref(v_fst_3619_);
lean_dec(v_inst_3617_);
lean_dec_ref(v_inst_3615_);
v___x_3639_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___boxed), 16, 9);
lean_closure_set(v___x_3639_, 0, v_e_3623_);
lean_closure_set(v___x_3639_, 1, v_fn_3624_);
lean_closure_set(v___x_3639_, 2, v_fn_3625_);
lean_closure_set(v___x_3639_, 3, v_arg_3618_);
lean_closure_set(v___x_3639_, 4, v_arg_3626_);
lean_closure_set(v___x_3639_, 5, v_r_3627_);
lean_closure_set(v___x_3639_, 6, v_r_3628_);
lean_closure_set(v___x_3639_, 7, lean_box(0));
lean_closure_set(v___x_3639_, 8, lean_box(0));
v___x_3640_ = lean_apply_2(v_inst_3616_, lean_box(0), v___x_3639_);
v___f_3641_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_3641_, 0, v_snd_3633_);
lean_closure_set(v___f_3641_, 1, v_toPure_3629_);
lean_inc(v_toBind_3621_);
v___x_3642_ = lean_apply_4(v_toBind_3621_, lean_box(0), lean_box(0), v___x_3640_, v___f_3641_);
v___x_3643_ = lean_apply_4(v_toBind_3621_, lean_box(0), lean_box(0), v___x_3642_, v___f_3630_);
return v___x_3643_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__31___boxed(lean_object** _args){
lean_object* v___x_3644_ = _args[0];
lean_object* v_inst_3645_ = _args[1];
lean_object* v_inst_3646_ = _args[2];
lean_object* v_inst_3647_ = _args[3];
lean_object* v_arg_3648_ = _args[4];
lean_object* v_fst_3649_ = _args[5];
lean_object* v___y_3650_ = _args[6];
lean_object* v_toBind_3651_ = _args[7];
lean_object* v___f_3652_ = _args[8];
lean_object* v_e_3653_ = _args[9];
lean_object* v_fn_3654_ = _args[10];
lean_object* v_fn_3655_ = _args[11];
lean_object* v_arg_3656_ = _args[12];
lean_object* v_r_3657_ = _args[13];
lean_object* v_r_3658_ = _args[14];
lean_object* v_toPure_3659_ = _args[15];
lean_object* v___f_3660_ = _args[16];
lean_object* v_____x_3661_ = _args[17];
_start:
{
lean_object* v_res_3662_; 
v_res_3662_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__31(v___x_3644_, v_inst_3645_, v_inst_3646_, v_inst_3647_, v_arg_3648_, v_fst_3649_, v___y_3650_, v_toBind_3651_, v___f_3652_, v_e_3653_, v_fn_3654_, v_fn_3655_, v_arg_3656_, v_r_3657_, v_r_3658_, v_toPure_3659_, v___f_3660_, v_____x_3661_);
lean_dec_ref(v___y_3650_);
lean_dec(v___x_3644_);
return v_res_3662_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__30(lean_object* v_toPure_3663_, lean_object* v_toBind_3664_, lean_object* v___x_3665_, lean_object* v___f_3666_, lean_object* v_fst_3667_, lean_object* v_fst_3668_, lean_object* v_mk_3669_, lean_object* v_op_3670_, lean_object* v_inst_3671_, lean_object* v_inst_3672_, lean_object* v_inst_3673_, lean_object* v_arg_3674_, lean_object* v___y_3675_, lean_object* v___f_3676_, lean_object* v_e_3677_, lean_object* v_fn_3678_, lean_object* v_fn_3679_, lean_object* v_arg_3680_, lean_object* v_____x_3681_){
_start:
{
lean_object* v_fst_3682_; uint8_t v___x_3683_; 
v_fst_3682_ = lean_ctor_get(v_____x_3681_, 0);
v___x_3683_ = lean_unbox(v_fst_3682_);
if (v___x_3683_ == 0)
{
lean_object* v_snd_3684_; lean_object* v___f_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; 
lean_dec_ref(v_arg_3680_);
lean_dec_ref(v_fn_3679_);
lean_dec_ref(v_fn_3678_);
lean_dec_ref(v_e_3677_);
lean_dec(v___f_3676_);
lean_dec_ref(v_arg_3674_);
lean_dec(v_inst_3673_);
lean_dec(v_inst_3672_);
lean_dec_ref(v_inst_3671_);
lean_dec_ref(v_op_3670_);
lean_dec_ref(v_mk_3669_);
lean_dec_ref(v_fst_3668_);
lean_dec_ref(v_fst_3667_);
v_snd_3684_ = lean_ctor_get(v_____x_3681_, 1);
lean_inc(v_snd_3684_);
lean_dec_ref(v_____x_3681_);
v___f_3685_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__26), 3, 2);
lean_closure_set(v___f_3685_, 0, v_snd_3684_);
lean_closure_set(v___f_3685_, 1, v_toPure_3663_);
lean_inc(v_toBind_3664_);
v___x_3686_ = lean_apply_4(v_toBind_3664_, lean_box(0), lean_box(0), v___x_3665_, v___f_3685_);
v___x_3687_ = lean_apply_4(v_toBind_3664_, lean_box(0), lean_box(0), v___x_3686_, v___f_3666_);
return v___x_3687_;
}
else
{
lean_object* v_snd_3688_; lean_object* v___x_3690_; uint8_t v_isShared_3691_; uint8_t v_isSharedCheck_3707_; 
lean_dec(v___f_3666_);
lean_dec(v___x_3665_);
v_snd_3688_ = lean_ctor_get(v_____x_3681_, 1);
v_isSharedCheck_3707_ = !lean_is_exclusive(v_____x_3681_);
if (v_isSharedCheck_3707_ == 0)
{
lean_object* v_unused_3708_; 
v_unused_3708_ = lean_ctor_get(v_____x_3681_, 0);
lean_dec(v_unused_3708_);
v___x_3690_ = v_____x_3681_;
v_isShared_3691_ = v_isSharedCheck_3707_;
goto v_resetjp_3689_;
}
else
{
lean_inc(v_snd_3688_);
lean_dec(v_____x_3681_);
v___x_3690_ = lean_box(0);
v_isShared_3691_ = v_isSharedCheck_3707_;
goto v_resetjp_3689_;
}
v_resetjp_3689_:
{
lean_object* v_r_3692_; lean_object* v_re_3693_; lean_object* v_p_3694_; lean_object* v_r_3695_; lean_object* v_re_3696_; lean_object* v_p_3697_; lean_object* v___x_3698_; lean_object* v___x_3699_; lean_object* v___f_3700_; lean_object* v___f_3701_; lean_object* v___x_3703_; 
v_r_3692_ = lean_ctor_get(v_fst_3667_, 0);
lean_inc_ref(v_r_3692_);
v_re_3693_ = lean_ctor_get(v_fst_3667_, 1);
v_p_3694_ = lean_ctor_get(v_fst_3667_, 2);
v_r_3695_ = lean_ctor_get(v_fst_3668_, 0);
lean_inc_ref(v_r_3695_);
v_re_3696_ = lean_ctor_get(v_fst_3668_, 1);
lean_inc(v_re_3696_);
v_p_3697_ = lean_ctor_get(v_fst_3668_, 2);
lean_inc(v_p_3697_);
lean_dec_ref(v_fst_3668_);
lean_inc(v_re_3693_);
v___x_3698_ = lean_apply_2(v_mk_3669_, v_re_3693_, v_re_3696_);
lean_inc(v_p_3694_);
v___x_3699_ = lean_apply_2(v_op_3670_, v_p_3694_, v_p_3697_);
lean_inc_n(v_toPure_3663_, 2);
lean_inc(v___x_3699_);
v___f_3700_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__28), 4, 3);
lean_closure_set(v___f_3700_, 0, v___x_3698_);
lean_closure_set(v___f_3700_, 1, v___x_3699_);
lean_closure_set(v___f_3700_, 2, v_toPure_3663_);
lean_inc(v_toBind_3664_);
lean_inc_ref(v___y_3675_);
v___f_3701_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__31___boxed), 18, 17);
lean_closure_set(v___f_3701_, 0, v___x_3699_);
lean_closure_set(v___f_3701_, 1, v_inst_3671_);
lean_closure_set(v___f_3701_, 2, v_inst_3672_);
lean_closure_set(v___f_3701_, 3, v_inst_3673_);
lean_closure_set(v___f_3701_, 4, v_arg_3674_);
lean_closure_set(v___f_3701_, 5, v_fst_3667_);
lean_closure_set(v___f_3701_, 6, v___y_3675_);
lean_closure_set(v___f_3701_, 7, v_toBind_3664_);
lean_closure_set(v___f_3701_, 8, v___f_3676_);
lean_closure_set(v___f_3701_, 9, v_e_3677_);
lean_closure_set(v___f_3701_, 10, v_fn_3678_);
lean_closure_set(v___f_3701_, 11, v_fn_3679_);
lean_closure_set(v___f_3701_, 12, v_arg_3680_);
lean_closure_set(v___f_3701_, 13, v_r_3692_);
lean_closure_set(v___f_3701_, 14, v_r_3695_);
lean_closure_set(v___f_3701_, 15, v_toPure_3663_);
lean_closure_set(v___f_3701_, 16, v___f_3700_);
lean_inc(v_snd_3688_);
if (v_isShared_3691_ == 0)
{
lean_ctor_set(v___x_3690_, 0, v_snd_3688_);
v___x_3703_ = v___x_3690_;
goto v_reusejp_3702_;
}
else
{
lean_object* v_reuseFailAlloc_3706_; 
v_reuseFailAlloc_3706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3706_, 0, v_snd_3688_);
lean_ctor_set(v_reuseFailAlloc_3706_, 1, v_snd_3688_);
v___x_3703_ = v_reuseFailAlloc_3706_;
goto v_reusejp_3702_;
}
v_reusejp_3702_:
{
lean_object* v___x_3704_; lean_object* v___x_3705_; 
v___x_3704_ = lean_apply_2(v_toPure_3663_, lean_box(0), v___x_3703_);
v___x_3705_ = lean_apply_4(v_toBind_3664_, lean_box(0), lean_box(0), v___x_3704_, v___f_3701_);
return v___x_3705_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__30___boxed(lean_object** _args){
lean_object* v_toPure_3709_ = _args[0];
lean_object* v_toBind_3710_ = _args[1];
lean_object* v___x_3711_ = _args[2];
lean_object* v___f_3712_ = _args[3];
lean_object* v_fst_3713_ = _args[4];
lean_object* v_fst_3714_ = _args[5];
lean_object* v_mk_3715_ = _args[6];
lean_object* v_op_3716_ = _args[7];
lean_object* v_inst_3717_ = _args[8];
lean_object* v_inst_3718_ = _args[9];
lean_object* v_inst_3719_ = _args[10];
lean_object* v_arg_3720_ = _args[11];
lean_object* v___y_3721_ = _args[12];
lean_object* v___f_3722_ = _args[13];
lean_object* v_e_3723_ = _args[14];
lean_object* v_fn_3724_ = _args[15];
lean_object* v_fn_3725_ = _args[16];
lean_object* v_arg_3726_ = _args[17];
lean_object* v_____x_3727_ = _args[18];
_start:
{
lean_object* v_res_3728_; 
v_res_3728_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__30(v_toPure_3709_, v_toBind_3710_, v___x_3711_, v___f_3712_, v_fst_3713_, v_fst_3714_, v_mk_3715_, v_op_3716_, v_inst_3717_, v_inst_3718_, v_inst_3719_, v_arg_3720_, v___y_3721_, v___f_3722_, v_e_3723_, v_fn_3724_, v_fn_3725_, v_arg_3726_, v_____x_3727_);
lean_dec_ref(v___y_3721_);
return v_res_3728_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__29(lean_object* v_inst_3729_, lean_object* v_inst_3730_, lean_object* v_inst_3731_, lean_object* v_arg_3732_, lean_object* v_fst_3733_, lean_object* v___y_3734_, lean_object* v_toBind_3735_, lean_object* v___f_3736_, lean_object* v_____x_3737_){
_start:
{
lean_object* v_snd_3738_; lean_object* v___x_3739_; lean_object* v___x_3740_; 
v_snd_3738_ = lean_ctor_get(v_____x_3737_, 1);
lean_inc(v_snd_3738_);
lean_dec_ref(v_____x_3737_);
v___x_3739_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3729_, v_inst_3730_, v_inst_3731_, v_arg_3732_, v_fst_3733_, v___y_3734_, v_snd_3738_);
v___x_3740_ = lean_apply_4(v_toBind_3735_, lean_box(0), lean_box(0), v___x_3739_, v___f_3736_);
return v___x_3740_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__29___boxed(lean_object* v_inst_3741_, lean_object* v_inst_3742_, lean_object* v_inst_3743_, lean_object* v_arg_3744_, lean_object* v_fst_3745_, lean_object* v___y_3746_, lean_object* v_toBind_3747_, lean_object* v___f_3748_, lean_object* v_____x_3749_){
_start:
{
lean_object* v_res_3750_; 
v_res_3750_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__29(v_inst_3741_, v_inst_3742_, v_inst_3743_, v_arg_3744_, v_fst_3745_, v___y_3746_, v_toBind_3747_, v___f_3748_, v_____x_3749_);
lean_dec_ref(v___y_3746_);
return v_res_3750_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__32(lean_object* v___f_3751_, lean_object* v_fn_3752_, lean_object* v_fn_3753_, lean_object* v_arg_3754_, lean_object* v_arg_3755_, lean_object* v___y_3756_, lean_object* v_inst_3757_, lean_object* v_inst_3758_, lean_object* v_inst_3759_, lean_object* v_toBind_3760_, lean_object* v_fst_3761_, lean_object* v_toPure_3762_, lean_object* v___x_3763_, lean_object* v_mk_3764_, lean_object* v_op_3765_, lean_object* v_e_3766_, lean_object* v_fn_3767_, lean_object* v_____x_3768_){
_start:
{
lean_object* v_fst_3769_; lean_object* v_snd_3770_; lean_object* v___f_3771_; lean_object* v___f_3772_; lean_object* v___f_3773_; lean_object* v___x_3774_; lean_object* v___x_3775_; 
v_fst_3769_ = lean_ctor_get(v_____x_3768_, 0);
lean_inc_n(v_fst_3769_, 2);
v_snd_3770_ = lean_ctor_get(v_____x_3768_, 1);
lean_inc(v_snd_3770_);
lean_dec_ref(v_____x_3768_);
lean_inc_n(v_toBind_3760_, 3);
lean_inc_n(v_inst_3759_, 2);
lean_inc_n(v_inst_3758_, 3);
lean_inc_ref_n(v_inst_3757_, 3);
lean_inc_ref_n(v___y_3756_, 3);
lean_inc_ref(v_arg_3755_);
lean_inc_ref_n(v_arg_3754_, 2);
lean_inc_ref_n(v_fn_3753_, 2);
lean_inc_ref(v_fn_3752_);
v___f_3771_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__27___boxed), 12, 11);
lean_closure_set(v___f_3771_, 0, v___f_3751_);
lean_closure_set(v___f_3771_, 1, v_fn_3752_);
lean_closure_set(v___f_3771_, 2, v_fn_3753_);
lean_closure_set(v___f_3771_, 3, v_arg_3754_);
lean_closure_set(v___f_3771_, 4, v_arg_3755_);
lean_closure_set(v___f_3771_, 5, v___y_3756_);
lean_closure_set(v___f_3771_, 6, v_inst_3757_);
lean_closure_set(v___f_3771_, 7, v_inst_3758_);
lean_closure_set(v___f_3771_, 8, v_inst_3759_);
lean_closure_set(v___f_3771_, 9, v_fst_3769_);
lean_closure_set(v___f_3771_, 10, v_toBind_3760_);
lean_inc_ref(v___f_3771_);
lean_inc_ref(v_fst_3761_);
v___f_3772_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__29___boxed), 9, 8);
lean_closure_set(v___f_3772_, 0, v_inst_3757_);
lean_closure_set(v___f_3772_, 1, v_inst_3758_);
lean_closure_set(v___f_3772_, 2, v_inst_3759_);
lean_closure_set(v___f_3772_, 3, v_arg_3754_);
lean_closure_set(v___f_3772_, 4, v_fst_3761_);
lean_closure_set(v___f_3772_, 5, v___y_3756_);
lean_closure_set(v___f_3772_, 6, v_toBind_3760_);
lean_closure_set(v___f_3772_, 7, v___f_3771_);
v___f_3773_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__30___boxed), 19, 18);
lean_closure_set(v___f_3773_, 0, v_toPure_3762_);
lean_closure_set(v___f_3773_, 1, v_toBind_3760_);
lean_closure_set(v___f_3773_, 2, v___x_3763_);
lean_closure_set(v___f_3773_, 3, v___f_3772_);
lean_closure_set(v___f_3773_, 4, v_fst_3761_);
lean_closure_set(v___f_3773_, 5, v_fst_3769_);
lean_closure_set(v___f_3773_, 6, v_mk_3764_);
lean_closure_set(v___f_3773_, 7, v_op_3765_);
lean_closure_set(v___f_3773_, 8, v_inst_3757_);
lean_closure_set(v___f_3773_, 9, v_inst_3758_);
lean_closure_set(v___f_3773_, 10, v_inst_3759_);
lean_closure_set(v___f_3773_, 11, v_arg_3754_);
lean_closure_set(v___f_3773_, 12, v___y_3756_);
lean_closure_set(v___f_3773_, 13, v___f_3771_);
lean_closure_set(v___f_3773_, 14, v_e_3766_);
lean_closure_set(v___f_3773_, 15, v_fn_3752_);
lean_closure_set(v___f_3773_, 16, v_fn_3753_);
lean_closure_set(v___f_3773_, 17, v_arg_3755_);
v___x_3774_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(v_inst_3757_, v_inst_3758_, v_fn_3767_, v_fn_3753_, v_snd_3770_);
v___x_3775_ = lean_apply_4(v_toBind_3760_, lean_box(0), lean_box(0), v___x_3774_, v___f_3773_);
return v___x_3775_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__32___boxed(lean_object** _args){
lean_object* v___f_3776_ = _args[0];
lean_object* v_fn_3777_ = _args[1];
lean_object* v_fn_3778_ = _args[2];
lean_object* v_arg_3779_ = _args[3];
lean_object* v_arg_3780_ = _args[4];
lean_object* v___y_3781_ = _args[5];
lean_object* v_inst_3782_ = _args[6];
lean_object* v_inst_3783_ = _args[7];
lean_object* v_inst_3784_ = _args[8];
lean_object* v_toBind_3785_ = _args[9];
lean_object* v_fst_3786_ = _args[10];
lean_object* v_toPure_3787_ = _args[11];
lean_object* v___x_3788_ = _args[12];
lean_object* v_mk_3789_ = _args[13];
lean_object* v_op_3790_ = _args[14];
lean_object* v_e_3791_ = _args[15];
lean_object* v_fn_3792_ = _args[16];
lean_object* v_____x_3793_ = _args[17];
_start:
{
lean_object* v_res_3794_; 
v_res_3794_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__32(v___f_3776_, v_fn_3777_, v_fn_3778_, v_arg_3779_, v_arg_3780_, v___y_3781_, v_inst_3782_, v_inst_3783_, v_inst_3784_, v_toBind_3785_, v_fst_3786_, v_toPure_3787_, v___x_3788_, v_mk_3789_, v_op_3790_, v_e_3791_, v_fn_3792_, v_____x_3793_);
lean_dec_ref(v___y_3781_);
return v_res_3794_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__20(lean_object* v_inst_3795_, lean_object* v_inst_3796_, lean_object* v_e_3797_, lean_object* v___x_3798_, lean_object* v_fst_3799_, lean_object* v_____x_3800_){
_start:
{
lean_object* v_fst_3801_; lean_object* v_snd_3802_; lean_object* v___x_3803_; 
v_fst_3801_ = lean_ctor_get(v_____x_3800_, 0);
lean_inc(v_fst_3801_);
v_snd_3802_ = lean_ctor_get(v_____x_3800_, 1);
lean_inc(v_snd_3802_);
lean_dec_ref(v_____x_3800_);
v___x_3803_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(v_inst_3795_, v_inst_3796_, v_e_3797_, v___x_3798_, v_fst_3799_, v_fst_3801_, v_snd_3802_);
return v___x_3803_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__16(lean_object* v_mk_3804_, lean_object* v_val_3805_, lean_object* v_re_3806_, lean_object* v_p_3807_, lean_object* v_toPure_3808_, lean_object* v_____x_3809_){
_start:
{
lean_object* v_fst_3810_; lean_object* v_snd_3811_; lean_object* v___x_3813_; uint8_t v_isShared_3814_; uint8_t v_isSharedCheck_3823_; 
v_fst_3810_ = lean_ctor_get(v_____x_3809_, 0);
v_snd_3811_ = lean_ctor_get(v_____x_3809_, 1);
v_isSharedCheck_3823_ = !lean_is_exclusive(v_____x_3809_);
if (v_isSharedCheck_3823_ == 0)
{
v___x_3813_ = v_____x_3809_;
v_isShared_3814_ = v_isSharedCheck_3823_;
goto v_resetjp_3812_;
}
else
{
lean_inc(v_snd_3811_);
lean_inc(v_fst_3810_);
lean_dec(v_____x_3809_);
v___x_3813_ = lean_box(0);
v_isShared_3814_ = v_isSharedCheck_3823_;
goto v_resetjp_3812_;
}
v_resetjp_3812_:
{
lean_object* v___x_3815_; lean_object* v___x_3816_; uint8_t v___x_3817_; lean_object* v___x_3818_; lean_object* v___x_3820_; 
lean_inc(v_val_3805_);
v___x_3815_ = lean_apply_2(v_mk_3804_, v_val_3805_, v_re_3806_);
v___x_3816_ = l_Lean_Grind_Linarith_Poly_mul(v_p_3807_, v_val_3805_);
lean_dec(v_val_3805_);
v___x_3817_ = 0;
v___x_3818_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3818_, 0, v_fst_3810_);
lean_ctor_set(v___x_3818_, 1, v___x_3815_);
lean_ctor_set(v___x_3818_, 2, v___x_3816_);
lean_ctor_set_uint8(v___x_3818_, sizeof(void*)*3, v___x_3817_);
if (v_isShared_3814_ == 0)
{
lean_ctor_set(v___x_3813_, 0, v___x_3818_);
v___x_3820_ = v___x_3813_;
goto v_reusejp_3819_;
}
else
{
lean_object* v_reuseFailAlloc_3822_; 
v_reuseFailAlloc_3822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3822_, 0, v___x_3818_);
lean_ctor_set(v_reuseFailAlloc_3822_, 1, v_snd_3811_);
v___x_3820_ = v_reuseFailAlloc_3822_;
goto v_reusejp_3819_;
}
v_reusejp_3819_:
{
lean_object* v___x_3821_; 
v___x_3821_ = lean_apply_2(v_toPure_3808_, lean_box(0), v___x_3820_);
return v___x_3821_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__18(lean_object* v_arg_3824_, lean_object* v_fst_3825_, lean_object* v_lit_x3f_3826_, lean_object* v_mk_3827_, lean_object* v_toPure_3828_, lean_object* v_e_3829_, lean_object* v_fn_3830_, lean_object* v_fn_3831_, lean_object* v_arg_3832_, lean_object* v_inst_3833_, lean_object* v_toBind_3834_, lean_object* v_inst_3835_, lean_object* v_inst_3836_, lean_object* v___y_3837_, lean_object* v___f_3838_, lean_object* v_____x_3839_){
_start:
{
lean_object* v_fst_3840_; lean_object* v_snd_3841_; lean_object* v___x_3842_; lean_object* v___x_3843_; 
v_fst_3840_ = lean_ctor_get(v_____x_3839_, 0);
lean_inc(v_fst_3840_);
v_snd_3841_ = lean_ctor_get(v_____x_3839_, 1);
lean_inc(v_snd_3841_);
lean_dec_ref(v_____x_3839_);
v___x_3842_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_arg_3824_, v_fst_3825_);
v___x_3843_ = lean_apply_1(v_lit_x3f_3826_, v___x_3842_);
if (lean_obj_tag(v___x_3843_) == 1)
{
lean_object* v_val_3844_; lean_object* v_r_3845_; lean_object* v_re_3846_; lean_object* v_p_3847_; lean_object* v___f_3848_; lean_object* v___x_3849_; lean_object* v___x_3850_; lean_object* v___f_3851_; lean_object* v___x_3852_; lean_object* v___x_3853_; 
lean_dec(v___f_3838_);
lean_dec(v_inst_3836_);
lean_dec_ref(v_inst_3835_);
v_val_3844_ = lean_ctor_get(v___x_3843_, 0);
lean_inc(v_val_3844_);
lean_dec_ref_known(v___x_3843_, 1);
v_r_3845_ = lean_ctor_get(v_fst_3840_, 0);
lean_inc_ref(v_r_3845_);
v_re_3846_ = lean_ctor_get(v_fst_3840_, 1);
lean_inc(v_re_3846_);
v_p_3847_ = lean_ctor_get(v_fst_3840_, 2);
lean_inc(v_p_3847_);
lean_dec(v_fst_3840_);
lean_inc(v_toPure_3828_);
v___f_3848_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__16), 6, 5);
lean_closure_set(v___f_3848_, 0, v_mk_3827_);
lean_closure_set(v___f_3848_, 1, v_val_3844_);
lean_closure_set(v___f_3848_, 2, v_re_3846_);
lean_closure_set(v___f_3848_, 3, v_p_3847_);
lean_closure_set(v___f_3848_, 4, v_toPure_3828_);
v___x_3849_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___boxed), 16, 9);
lean_closure_set(v___x_3849_, 0, v_e_3829_);
lean_closure_set(v___x_3849_, 1, v_fn_3830_);
lean_closure_set(v___x_3849_, 2, v_fn_3831_);
lean_closure_set(v___x_3849_, 3, v_arg_3824_);
lean_closure_set(v___x_3849_, 4, v_arg_3832_);
lean_closure_set(v___x_3849_, 5, v_fst_3825_);
lean_closure_set(v___x_3849_, 6, v_r_3845_);
lean_closure_set(v___x_3849_, 7, lean_box(0));
lean_closure_set(v___x_3849_, 8, lean_box(0));
v___x_3850_ = lean_apply_2(v_inst_3833_, lean_box(0), v___x_3849_);
v___f_3851_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_3851_, 0, v_snd_3841_);
lean_closure_set(v___f_3851_, 1, v_toPure_3828_);
lean_inc(v_toBind_3834_);
v___x_3852_ = lean_apply_4(v_toBind_3834_, lean_box(0), lean_box(0), v___x_3850_, v___f_3851_);
v___x_3853_ = lean_apply_4(v_toBind_3834_, lean_box(0), lean_box(0), v___x_3852_, v___f_3848_);
return v___x_3853_;
}
else
{
lean_object* v___x_3854_; lean_object* v___x_3855_; 
lean_dec(v___x_3843_);
lean_dec_ref(v_fn_3831_);
lean_dec_ref(v_fn_3830_);
lean_dec_ref(v_e_3829_);
lean_dec(v_toPure_3828_);
lean_dec_ref(v_mk_3827_);
lean_dec_ref(v_fst_3825_);
lean_dec_ref(v_arg_3824_);
v___x_3854_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3835_, v_inst_3833_, v_inst_3836_, v_arg_3832_, v_fst_3840_, v___y_3837_, v_snd_3841_);
v___x_3855_ = lean_apply_4(v_toBind_3834_, lean_box(0), lean_box(0), v___x_3854_, v___f_3838_);
return v___x_3855_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__18___boxed(lean_object* v_arg_3856_, lean_object* v_fst_3857_, lean_object* v_lit_x3f_3858_, lean_object* v_mk_3859_, lean_object* v_toPure_3860_, lean_object* v_e_3861_, lean_object* v_fn_3862_, lean_object* v_fn_3863_, lean_object* v_arg_3864_, lean_object* v_inst_3865_, lean_object* v_toBind_3866_, lean_object* v_inst_3867_, lean_object* v_inst_3868_, lean_object* v___y_3869_, lean_object* v___f_3870_, lean_object* v_____x_3871_){
_start:
{
lean_object* v_res_3872_; 
v_res_3872_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__18(v_arg_3856_, v_fst_3857_, v_lit_x3f_3858_, v_mk_3859_, v_toPure_3860_, v_e_3861_, v_fn_3862_, v_fn_3863_, v_arg_3864_, v_inst_3865_, v_toBind_3866_, v_inst_3867_, v_inst_3868_, v___y_3869_, v___f_3870_, v_____x_3871_);
lean_dec_ref(v___y_3869_);
return v_res_3872_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__23(lean_object* v_fst_3873_, lean_object* v___f_3874_, lean_object* v_a_3875_, lean_object* v_toBind_3876_, lean_object* v___f_3877_, lean_object* v_toPure_3878_, lean_object* v_____x_3879_){
_start:
{
lean_object* v_fst_3880_; lean_object* v_snd_3881_; lean_object* v___x_3883_; uint8_t v_isShared_3884_; uint8_t v_isSharedCheck_3896_; 
v_fst_3880_ = lean_ctor_get(v_____x_3879_, 0);
v_snd_3881_ = lean_ctor_get(v_____x_3879_, 1);
v_isSharedCheck_3896_ = !lean_is_exclusive(v_____x_3879_);
if (v_isSharedCheck_3896_ == 0)
{
v___x_3883_ = v_____x_3879_;
v_isShared_3884_ = v_isSharedCheck_3896_;
goto v_resetjp_3882_;
}
else
{
lean_inc(v_snd_3881_);
lean_inc(v_fst_3880_);
lean_dec(v_____x_3879_);
v___x_3883_ = lean_box(0);
v_isShared_3884_ = v_isSharedCheck_3896_;
goto v_resetjp_3882_;
}
v_resetjp_3882_:
{
lean_object* v_zeroFn_3885_; size_t v___x_3886_; size_t v___x_3887_; uint8_t v___x_3888_; 
v_zeroFn_3885_ = lean_ctor_get(v_fst_3873_, 7);
v___x_3886_ = lean_ptr_addr(v_zeroFn_3885_);
v___x_3887_ = lean_ptr_addr(v_fst_3880_);
lean_dec(v_fst_3880_);
v___x_3888_ = lean_usize_dec_eq(v___x_3886_, v___x_3887_);
if (v___x_3888_ == 0)
{
lean_object* v___x_3889_; lean_object* v___x_3890_; 
lean_del_object(v___x_3883_);
lean_dec(v_toPure_3878_);
lean_inc_ref(v_a_3875_);
v___x_3889_ = lean_apply_2(v___f_3874_, v_a_3875_, v_snd_3881_);
v___x_3890_ = lean_apply_4(v_toBind_3876_, lean_box(0), lean_box(0), v___x_3889_, v___f_3877_);
return v___x_3890_;
}
else
{
lean_object* v___x_3891_; lean_object* v___x_3893_; 
lean_dec(v___f_3877_);
lean_dec(v_toBind_3876_);
lean_dec(v___f_3874_);
v___x_3891_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__1));
if (v_isShared_3884_ == 0)
{
lean_ctor_set(v___x_3883_, 0, v___x_3891_);
v___x_3893_ = v___x_3883_;
goto v_reusejp_3892_;
}
else
{
lean_object* v_reuseFailAlloc_3895_; 
v_reuseFailAlloc_3895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3895_, 0, v___x_3891_);
lean_ctor_set(v_reuseFailAlloc_3895_, 1, v_snd_3881_);
v___x_3893_ = v_reuseFailAlloc_3895_;
goto v_reusejp_3892_;
}
v_reusejp_3892_:
{
lean_object* v___x_3894_; 
v___x_3894_ = lean_apply_2(v_toPure_3878_, lean_box(0), v___x_3893_);
return v___x_3894_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__23___boxed(lean_object* v_fst_3897_, lean_object* v___f_3898_, lean_object* v_a_3899_, lean_object* v_toBind_3900_, lean_object* v___f_3901_, lean_object* v_toPure_3902_, lean_object* v_____x_3903_){
_start:
{
lean_object* v_res_3904_; 
v_res_3904_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__23(v_fst_3897_, v___f_3898_, v_a_3899_, v_toBind_3900_, v___f_3901_, v_toPure_3902_, v_____x_3903_);
lean_dec_ref(v_a_3899_);
lean_dec_ref(v_fst_3897_);
return v_res_3904_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__7(lean_object* v_k_3905_, lean_object* v_a_3906_){
_start:
{
lean_object* v___x_3907_; 
v___x_3907_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_3907_, 0, v_k_3905_);
lean_ctor_set(v___x_3907_, 1, v_a_3906_);
return v___x_3907_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__2(lean_object* v___f_3908_, lean_object* v_a_3909_, lean_object* v_____x_3910_){
_start:
{
lean_object* v_fst_3911_; lean_object* v_snd_3912_; lean_object* v___x_3913_; 
v_fst_3911_ = lean_ctor_get(v_____x_3910_, 0);
lean_inc(v_fst_3911_);
v_snd_3912_ = lean_ctor_get(v_____x_3910_, 1);
lean_inc(v_snd_3912_);
lean_dec_ref(v_____x_3910_);
lean_inc_ref(v_a_3909_);
v___x_3913_ = lean_apply_3(v___f_3908_, v_fst_3911_, v_a_3909_, v_snd_3912_);
return v___x_3913_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__2___boxed(lean_object* v___f_3914_, lean_object* v_a_3915_, lean_object* v_____x_3916_){
_start:
{
lean_object* v_res_3917_; 
v_res_3917_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__2(v___f_3914_, v_a_3915_, v_____x_3916_);
lean_dec_ref(v_a_3915_);
return v_res_3917_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__6(lean_object* v_k_3918_){
_start:
{
lean_object* v___x_3919_; 
v___x_3919_ = l_Lean_Meta_Sym_getNatValue_x3f(v_k_3918_);
if (!lean_is_scalar(v___x_3919_))
{
lean_object* v_val_3921_; lean_object* v___x_3923_; uint8_t v_isShared_3924_; uint8_t v_isSharedCheck_3929_; 
v_val_3921_ = lean_ctor_get(v___x_3919_, 0);
v_isSharedCheck_3929_ = !lean_is_exclusive(v___x_3919_);
if (v_isSharedCheck_3929_ == 0)
{
v___x_3923_ = v___x_3919_;
v_isShared_3924_ = v_isSharedCheck_3929_;
goto v_resetjp_3922_;
}
else
{
lean_inc(v_val_3921_);
lean_dec(v___x_3919_);
v___x_3923_ = lean_box(0);
v_isShared_3924_ = v_isSharedCheck_3929_;
goto v_resetjp_3922_;
}
v_resetjp_3922_:
{
lean_object* v___x_3925_; lean_object* v___x_3927_; 
v___x_3925_ = lean_nat_to_int(v_val_3921_);
if (v_isShared_3924_ == 0)
{
lean_ctor_set(v___x_3923_, 0, v___x_3925_);
v___x_3927_ = v___x_3923_;
goto v_reusejp_3926_;
}
else
{
lean_object* v_reuseFailAlloc_3928_; 
v_reuseFailAlloc_3928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3928_, 0, v___x_3925_);
v___x_3927_ = v_reuseFailAlloc_3928_;
goto v_reusejp_3926_;
}
v_reusejp_3926_:
{
return v___x_3927_;
}
}
}
else
{
lean_object* v___x_3920_; 
v___x_3920_ = lean_box(0);
return v___x_3920_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__6___boxed(lean_object* v_k_3930_){
_start:
{
lean_object* v_res_3931_; 
v_res_3931_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__6(v_k_3930_);
lean_dec_ref(v_k_3930_);
return v_res_3931_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__1(lean_object* v_e_3932_, lean_object* v_inst_3933_, lean_object* v_inst_3934_, lean_object* v_inst_3935_, lean_object* v_simpAtom_3936_, lean_object* v_toBind_3937_, lean_object* v_r_3938_, lean_object* v___y_3939_, lean_object* v___y_3940_){
_start:
{
lean_object* v___x_3941_; size_t v___x_3942_; size_t v___x_3943_; uint8_t v___x_3944_; 
v___x_3941_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_e_3932_, v_r_3938_);
v___x_3942_ = lean_ptr_addr(v___x_3941_);
v___x_3943_ = lean_ptr_addr(v_e_3932_);
v___x_3944_ = lean_usize_dec_eq(v___x_3942_, v___x_3943_);
if (v___x_3944_ == 0)
{
uint8_t v___x_3945_; 
v___x_3945_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted(v___x_3941_);
if (v___x_3945_ == 0)
{
lean_object* v___x_3946_; 
lean_dec(v_toBind_3937_);
lean_dec(v_simpAtom_3936_);
lean_dec(v_inst_3935_);
lean_dec(v_inst_3934_);
lean_dec_ref(v_e_3932_);
v___x_3946_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_3933_, v___x_3941_, v_r_3938_, v___x_3945_, v___y_3940_);
return v___x_3946_;
}
else
{
lean_object* v___f_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; 
lean_inc_ref(v___x_3941_);
lean_inc(v_inst_3934_);
lean_inc_ref(v_inst_3933_);
v___f_3947_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__0), 6, 5);
lean_closure_set(v___f_3947_, 0, v_inst_3933_);
lean_closure_set(v___f_3947_, 1, v_inst_3934_);
lean_closure_set(v___f_3947_, 2, v_e_3932_);
lean_closure_set(v___f_3947_, 3, v___x_3941_);
lean_closure_set(v___f_3947_, 4, v_r_3938_);
v___x_3948_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_3933_, v_inst_3934_, v_inst_3935_, v_simpAtom_3936_, v___x_3941_, v___y_3939_, v___y_3940_);
v___x_3949_ = lean_apply_4(v_toBind_3937_, lean_box(0), lean_box(0), v___x_3948_, v___f_3947_);
return v___x_3949_;
}
}
else
{
uint8_t v___x_3950_; lean_object* v___x_3951_; 
lean_dec(v_toBind_3937_);
lean_dec(v_simpAtom_3936_);
lean_dec(v_inst_3935_);
lean_dec(v_inst_3934_);
lean_dec_ref(v_e_3932_);
v___x_3950_ = 0;
v___x_3951_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_3933_, v___x_3941_, v_r_3938_, v___x_3950_, v___y_3940_);
return v___x_3951_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__1___boxed(lean_object* v_e_3952_, lean_object* v_inst_3953_, lean_object* v_inst_3954_, lean_object* v_inst_3955_, lean_object* v_simpAtom_3956_, lean_object* v_toBind_3957_, lean_object* v_r_3958_, lean_object* v___y_3959_, lean_object* v___y_3960_){
_start:
{
lean_object* v_res_3961_; 
v_res_3961_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__1(v_e_3952_, v_inst_3953_, v_inst_3954_, v_inst_3955_, v_simpAtom_3956_, v_toBind_3957_, v_r_3958_, v___y_3959_, v___y_3960_);
lean_dec_ref(v___y_3959_);
return v_res_3961_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___closed__0(void){
_start:
{
lean_object* v___x_3973_; lean_object* v___x_3974_; lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; 
v___x_3973_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__2));
v___x_3974_ = lean_unsigned_to_nat(11u);
v___x_3975_ = lean_unsigned_to_nat(301u);
v___x_3976_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__1));
v___x_3977_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__0));
v___x_3978_ = l_mkPanicMessageWithDecl(v___x_3977_, v___x_3976_, v___x_3975_, v___x_3974_, v___x_3973_);
return v___x_3978_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__19(lean_object* v___f_3979_, lean_object* v_fn_3980_, lean_object* v_fn_3981_, lean_object* v_arg_3982_, lean_object* v_arg_3983_, lean_object* v___y_3984_, lean_object* v_lit_x3f_3985_, lean_object* v_mk_3986_, lean_object* v_toPure_3987_, lean_object* v_e_3988_, lean_object* v_inst_3989_, lean_object* v_toBind_3990_, lean_object* v_inst_3991_, lean_object* v_inst_3992_, lean_object* v_simpAtom_3993_, lean_object* v_____x_3994_){
_start:
{
lean_object* v_fst_3995_; lean_object* v_snd_3996_; lean_object* v___f_3997_; lean_object* v___f_3998_; lean_object* v___x_3999_; lean_object* v___x_4000_; 
v_fst_3995_ = lean_ctor_get(v_____x_3994_, 0);
lean_inc_n(v_fst_3995_, 2);
v_snd_3996_ = lean_ctor_get(v_____x_3994_, 1);
lean_inc(v_snd_3996_);
lean_dec_ref(v_____x_3994_);
lean_inc_ref_n(v___y_3984_, 2);
lean_inc_ref_n(v_arg_3983_, 2);
lean_inc_ref(v_arg_3982_);
lean_inc_ref(v_fn_3981_);
lean_inc_ref(v_fn_3980_);
v___f_3997_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15___boxed), 8, 7);
lean_closure_set(v___f_3997_, 0, v___f_3979_);
lean_closure_set(v___f_3997_, 1, v_fn_3980_);
lean_closure_set(v___f_3997_, 2, v_fn_3981_);
lean_closure_set(v___f_3997_, 3, v_arg_3982_);
lean_closure_set(v___f_3997_, 4, v_arg_3983_);
lean_closure_set(v___f_3997_, 5, v_fst_3995_);
lean_closure_set(v___f_3997_, 6, v___y_3984_);
lean_inc(v_inst_3992_);
lean_inc_ref(v_inst_3991_);
lean_inc(v_toBind_3990_);
lean_inc(v_inst_3989_);
v___f_3998_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__18___boxed), 16, 15);
lean_closure_set(v___f_3998_, 0, v_arg_3982_);
lean_closure_set(v___f_3998_, 1, v_fst_3995_);
lean_closure_set(v___f_3998_, 2, v_lit_x3f_3985_);
lean_closure_set(v___f_3998_, 3, v_mk_3986_);
lean_closure_set(v___f_3998_, 4, v_toPure_3987_);
lean_closure_set(v___f_3998_, 5, v_e_3988_);
lean_closure_set(v___f_3998_, 6, v_fn_3980_);
lean_closure_set(v___f_3998_, 7, v_fn_3981_);
lean_closure_set(v___f_3998_, 8, v_arg_3983_);
lean_closure_set(v___f_3998_, 9, v_inst_3989_);
lean_closure_set(v___f_3998_, 10, v_toBind_3990_);
lean_closure_set(v___f_3998_, 11, v_inst_3991_);
lean_closure_set(v___f_3998_, 12, v_inst_3992_);
lean_closure_set(v___f_3998_, 13, v___y_3984_);
lean_closure_set(v___f_3998_, 14, v___f_3997_);
v___x_3999_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_3991_, v_inst_3989_, v_inst_3992_, v_simpAtom_3993_, v_arg_3983_, v___y_3984_, v_snd_3996_);
v___x_4000_ = lean_apply_4(v_toBind_3990_, lean_box(0), lean_box(0), v___x_3999_, v___f_3998_);
return v___x_4000_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__19___boxed(lean_object* v___f_4001_, lean_object* v_fn_4002_, lean_object* v_fn_4003_, lean_object* v_arg_4004_, lean_object* v_arg_4005_, lean_object* v___y_4006_, lean_object* v_lit_x3f_4007_, lean_object* v_mk_4008_, lean_object* v_toPure_4009_, lean_object* v_e_4010_, lean_object* v_inst_4011_, lean_object* v_toBind_4012_, lean_object* v_inst_4013_, lean_object* v_inst_4014_, lean_object* v_simpAtom_4015_, lean_object* v_____x_4016_){
_start:
{
lean_object* v_res_4017_; 
v_res_4017_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__19(v___f_4001_, v_fn_4002_, v_fn_4003_, v_arg_4004_, v_arg_4005_, v___y_4006_, v_lit_x3f_4007_, v_mk_4008_, v_toPure_4009_, v_e_4010_, v_inst_4011_, v_toBind_4012_, v_inst_4013_, v_inst_4014_, v_simpAtom_4015_, v_____x_4016_);
lean_dec_ref(v___y_4006_);
return v_res_4017_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__21(lean_object* v_e_4018_, lean_object* v_inst_4019_, lean_object* v_inst_4020_, lean_object* v_inst_4021_, lean_object* v_simpAtom_4022_, lean_object* v___y_4023_, lean_object* v_toBind_4024_, uint8_t v_fst_4025_, lean_object* v_____x_4026_){
_start:
{
lean_object* v_fst_4027_; lean_object* v_snd_4028_; lean_object* v___x_4029_; size_t v___x_4030_; size_t v___x_4031_; uint8_t v___x_4032_; 
v_fst_4027_ = lean_ctor_get(v_____x_4026_, 0);
lean_inc(v_fst_4027_);
v_snd_4028_ = lean_ctor_get(v_____x_4026_, 1);
lean_inc(v_snd_4028_);
lean_dec_ref(v_____x_4026_);
v___x_4029_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_e_4018_, v_fst_4027_);
v___x_4030_ = lean_ptr_addr(v___x_4029_);
v___x_4031_ = lean_ptr_addr(v_e_4018_);
v___x_4032_ = lean_usize_dec_eq(v___x_4030_, v___x_4031_);
if (v___x_4032_ == 0)
{
uint8_t v___x_4033_; 
v___x_4033_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted(v___x_4029_);
if (v___x_4033_ == 0)
{
lean_object* v___x_4034_; 
lean_dec(v_toBind_4024_);
lean_dec(v_simpAtom_4022_);
lean_dec(v_inst_4021_);
lean_dec(v_inst_4020_);
lean_dec_ref(v_e_4018_);
v___x_4034_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_4019_, v___x_4029_, v_fst_4027_, v___x_4033_, v_snd_4028_);
return v___x_4034_;
}
else
{
lean_object* v___f_4035_; lean_object* v___x_4036_; lean_object* v___x_4037_; 
lean_inc_ref(v___x_4029_);
lean_inc(v_inst_4020_);
lean_inc_ref(v_inst_4019_);
v___f_4035_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__20), 6, 5);
lean_closure_set(v___f_4035_, 0, v_inst_4019_);
lean_closure_set(v___f_4035_, 1, v_inst_4020_);
lean_closure_set(v___f_4035_, 2, v_e_4018_);
lean_closure_set(v___f_4035_, 3, v___x_4029_);
lean_closure_set(v___f_4035_, 4, v_fst_4027_);
v___x_4036_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4019_, v_inst_4020_, v_inst_4021_, v_simpAtom_4022_, v___x_4029_, v___y_4023_, v_snd_4028_);
v___x_4037_ = lean_apply_4(v_toBind_4024_, lean_box(0), lean_box(0), v___x_4036_, v___f_4035_);
return v___x_4037_;
}
}
else
{
lean_object* v___x_4038_; 
lean_dec(v_toBind_4024_);
lean_dec(v_simpAtom_4022_);
lean_dec(v_inst_4021_);
lean_dec(v_inst_4020_);
lean_dec_ref(v_e_4018_);
v___x_4038_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_4019_, v___x_4029_, v_fst_4027_, v_fst_4025_, v_snd_4028_);
return v___x_4038_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__21___boxed(lean_object* v_e_4039_, lean_object* v_inst_4040_, lean_object* v_inst_4041_, lean_object* v_inst_4042_, lean_object* v_simpAtom_4043_, lean_object* v___y_4044_, lean_object* v_toBind_4045_, lean_object* v_fst_4046_, lean_object* v_____x_4047_){
_start:
{
uint8_t v_fst_20031__boxed_4048_; lean_object* v_res_4049_; 
v_fst_20031__boxed_4048_ = lean_unbox(v_fst_4046_);
v_res_4049_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__21(v_e_4039_, v_inst_4040_, v_inst_4041_, v_inst_4042_, v_simpAtom_4043_, v___y_4044_, v_toBind_4045_, v_fst_20031__boxed_4048_, v_____x_4047_);
lean_dec_ref(v___y_4044_);
return v_res_4049_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__24(lean_object* v_e_4050_, lean_object* v_inst_4051_, lean_object* v_inst_4052_, lean_object* v_inst_4053_, lean_object* v_simpAtom_4054_, lean_object* v___y_4055_, lean_object* v_toBind_4056_, lean_object* v_toPure_4057_, lean_object* v___x_4058_, lean_object* v_arg_4059_, lean_object* v___f_4060_, lean_object* v_____x_4061_){
_start:
{
lean_object* v_fst_4062_; uint8_t v___x_4063_; 
v_fst_4062_ = lean_ctor_get(v_____x_4061_, 0);
v___x_4063_ = lean_unbox(v_fst_4062_);
if (v___x_4063_ == 0)
{
lean_object* v_snd_4064_; lean_object* v___f_4065_; lean_object* v___f_4066_; lean_object* v___x_4067_; lean_object* v___x_4068_; 
lean_inc(v_fst_4062_);
lean_dec(v___f_4060_);
lean_dec_ref(v_arg_4059_);
v_snd_4064_ = lean_ctor_get(v_____x_4061_, 1);
lean_inc(v_snd_4064_);
lean_dec_ref(v_____x_4061_);
lean_inc_n(v_toBind_4056_, 2);
lean_inc_ref(v___y_4055_);
v___f_4065_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__21___boxed), 9, 8);
lean_closure_set(v___f_4065_, 0, v_e_4050_);
lean_closure_set(v___f_4065_, 1, v_inst_4051_);
lean_closure_set(v___f_4065_, 2, v_inst_4052_);
lean_closure_set(v___f_4065_, 3, v_inst_4053_);
lean_closure_set(v___f_4065_, 4, v_simpAtom_4054_);
lean_closure_set(v___f_4065_, 5, v___y_4055_);
lean_closure_set(v___f_4065_, 6, v_toBind_4056_);
lean_closure_set(v___f_4065_, 7, v_fst_4062_);
v___f_4066_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_4066_, 0, v_snd_4064_);
lean_closure_set(v___f_4066_, 1, v_toPure_4057_);
v___x_4067_ = lean_apply_4(v_toBind_4056_, lean_box(0), lean_box(0), v___x_4058_, v___f_4066_);
v___x_4068_ = lean_apply_4(v_toBind_4056_, lean_box(0), lean_box(0), v___x_4067_, v___f_4065_);
return v___x_4068_;
}
else
{
lean_object* v_snd_4069_; lean_object* v___x_4070_; lean_object* v___f_4071_; lean_object* v___x_4072_; lean_object* v___x_4073_; 
lean_dec(v___x_4058_);
lean_dec(v_inst_4053_);
lean_dec(v_inst_4052_);
lean_dec_ref(v_inst_4051_);
lean_dec_ref(v_e_4050_);
v_snd_4069_ = lean_ctor_get(v_____x_4061_, 1);
lean_inc(v_snd_4069_);
lean_dec_ref(v_____x_4061_);
v___x_4070_ = lean_apply_1(v_simpAtom_4054_, v_arg_4059_);
v___f_4071_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_4071_, 0, v_snd_4069_);
lean_closure_set(v___f_4071_, 1, v_toPure_4057_);
lean_inc(v_toBind_4056_);
v___x_4072_ = lean_apply_4(v_toBind_4056_, lean_box(0), lean_box(0), v___x_4070_, v___f_4071_);
v___x_4073_ = lean_apply_4(v_toBind_4056_, lean_box(0), lean_box(0), v___x_4072_, v___f_4060_);
return v___x_4073_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__24___boxed(lean_object* v_e_4074_, lean_object* v_inst_4075_, lean_object* v_inst_4076_, lean_object* v_inst_4077_, lean_object* v_simpAtom_4078_, lean_object* v___y_4079_, lean_object* v_toBind_4080_, lean_object* v_toPure_4081_, lean_object* v___x_4082_, lean_object* v_arg_4083_, lean_object* v___f_4084_, lean_object* v_____x_4085_){
_start:
{
lean_object* v_res_4086_; 
v_res_4086_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__24(v_e_4074_, v_inst_4075_, v_inst_4076_, v_inst_4077_, v_simpAtom_4078_, v___y_4079_, v_toBind_4080_, v_toPure_4081_, v___x_4082_, v_arg_4083_, v___f_4084_, v_____x_4085_);
lean_dec_ref(v___y_4079_);
return v_res_4086_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22(lean_object* v___f_4087_, lean_object* v_e_4088_, lean_object* v___f_4089_, lean_object* v_toPure_4090_, lean_object* v_inst_4091_, lean_object* v_toBind_4092_, lean_object* v_inst_4093_, lean_object* v_inst_4094_, lean_object* v_simpAtom_4095_, lean_object* v___x_4096_, lean_object* v_fn_4097_, lean_object* v_lit_x3f_4098_, lean_object* v_mk_4099_, lean_object* v___y_4100_, lean_object* v___y_4101_){
_start:
{
if (lean_ptr_tag(v_e_4088_) == 5)
{
lean_object* v_fn_4106_; 
v_fn_4106_ = lean_ctor_get(v_e_4088_, 0);
if (lean_ptr_tag(v_fn_4106_) == 5)
{
lean_object* v_arg_4107_; lean_object* v_fn_4108_; lean_object* v_arg_4109_; lean_object* v___f_4110_; lean_object* v___f_4111_; lean_object* v___x_4112_; lean_object* v___x_4113_; 
v_arg_4107_ = lean_ctor_get(v_e_4088_, 1);
v_fn_4108_ = lean_ctor_get(v_fn_4106_, 0);
lean_inc_ref_n(v_fn_4108_, 2);
v_arg_4109_ = lean_ctor_get(v_fn_4106_, 1);
lean_inc_ref_n(v_arg_4109_, 2);
lean_inc(v_simpAtom_4095_);
lean_inc(v_inst_4094_);
lean_inc_ref_n(v_inst_4093_, 2);
lean_inc_n(v_toBind_4092_, 2);
lean_inc_n(v_inst_4091_, 2);
lean_inc_ref(v_e_4088_);
lean_inc(v_toPure_4090_);
lean_inc_ref_n(v___y_4100_, 2);
lean_inc_ref(v_arg_4107_);
lean_inc_ref(v_fn_4106_);
v___f_4110_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__19___boxed), 16, 15);
lean_closure_set(v___f_4110_, 0, v___f_4089_);
lean_closure_set(v___f_4110_, 1, v_fn_4106_);
lean_closure_set(v___f_4110_, 2, v_fn_4108_);
lean_closure_set(v___f_4110_, 3, v_arg_4109_);
lean_closure_set(v___f_4110_, 4, v_arg_4107_);
lean_closure_set(v___f_4110_, 5, v___y_4100_);
lean_closure_set(v___f_4110_, 6, v_lit_x3f_4098_);
lean_closure_set(v___f_4110_, 7, v_mk_4099_);
lean_closure_set(v___f_4110_, 8, v_toPure_4090_);
lean_closure_set(v___f_4110_, 9, v_e_4088_);
lean_closure_set(v___f_4110_, 10, v_inst_4091_);
lean_closure_set(v___f_4110_, 11, v_toBind_4092_);
lean_closure_set(v___f_4110_, 12, v_inst_4093_);
lean_closure_set(v___f_4110_, 13, v_inst_4094_);
lean_closure_set(v___f_4110_, 14, v_simpAtom_4095_);
v___f_4111_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__24___boxed), 12, 11);
lean_closure_set(v___f_4111_, 0, v_e_4088_);
lean_closure_set(v___f_4111_, 1, v_inst_4093_);
lean_closure_set(v___f_4111_, 2, v_inst_4091_);
lean_closure_set(v___f_4111_, 3, v_inst_4094_);
lean_closure_set(v___f_4111_, 4, v_simpAtom_4095_);
lean_closure_set(v___f_4111_, 5, v___y_4100_);
lean_closure_set(v___f_4111_, 6, v_toBind_4092_);
lean_closure_set(v___f_4111_, 7, v_toPure_4090_);
lean_closure_set(v___f_4111_, 8, v___x_4096_);
lean_closure_set(v___f_4111_, 9, v_arg_4109_);
lean_closure_set(v___f_4111_, 10, v___f_4110_);
v___x_4112_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(v_inst_4093_, v_inst_4091_, v_fn_4097_, v_fn_4108_, v___y_4101_);
v___x_4113_ = lean_apply_4(v_toBind_4092_, lean_box(0), lean_box(0), v___x_4112_, v___f_4111_);
return v___x_4113_;
}
else
{
lean_dec_ref_known(v_e_4088_, 2);
lean_dec_ref(v_mk_4099_);
lean_dec_ref(v_lit_x3f_4098_);
lean_dec_ref(v_fn_4097_);
lean_dec(v___x_4096_);
lean_dec(v_simpAtom_4095_);
lean_dec(v_inst_4094_);
lean_dec_ref(v_inst_4093_);
lean_dec(v_toBind_4092_);
lean_dec(v_inst_4091_);
lean_dec(v_toPure_4090_);
lean_dec(v___f_4089_);
goto v___jp_4102_;
}
}
else
{
lean_dec_ref(v_mk_4099_);
lean_dec_ref(v_lit_x3f_4098_);
lean_dec_ref(v_fn_4097_);
lean_dec(v___x_4096_);
lean_dec(v_simpAtom_4095_);
lean_dec(v_inst_4094_);
lean_dec_ref(v_inst_4093_);
lean_dec(v_toBind_4092_);
lean_dec(v_inst_4091_);
lean_dec(v_toPure_4090_);
lean_dec(v___f_4089_);
lean_dec_ref(v_e_4088_);
goto v___jp_4102_;
}
v___jp_4102_:
{
lean_object* v___x_4103_; lean_object* v___x_18285__overap_4104_; lean_object* v___x_4105_; 
v___x_4103_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___closed__0);
v___x_18285__overap_4104_ = l_panic___redArg(v___f_4087_, v___x_4103_);
lean_inc_ref(v___y_4100_);
v___x_4105_ = lean_apply_2(v___x_18285__overap_4104_, v___y_4100_, v___y_4101_);
return v___x_4105_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___boxed(lean_object* v___f_4114_, lean_object* v_e_4115_, lean_object* v___f_4116_, lean_object* v_toPure_4117_, lean_object* v_inst_4118_, lean_object* v_toBind_4119_, lean_object* v_inst_4120_, lean_object* v_inst_4121_, lean_object* v_simpAtom_4122_, lean_object* v___x_4123_, lean_object* v_fn_4124_, lean_object* v_lit_x3f_4125_, lean_object* v_mk_4126_, lean_object* v___y_4127_, lean_object* v___y_4128_){
_start:
{
lean_object* v_res_4129_; 
v_res_4129_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22(v___f_4114_, v_e_4115_, v___f_4116_, v_toPure_4117_, v_inst_4118_, v_toBind_4119_, v_inst_4120_, v_inst_4121_, v_simpAtom_4122_, v___x_4123_, v_fn_4124_, v_lit_x3f_4125_, v_mk_4126_, v___y_4127_, v___y_4128_);
lean_dec_ref(v___y_4127_);
lean_dec(v___f_4114_);
return v_res_4129_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__1(void){
_start:
{
lean_object* v___x_4131_; lean_object* v___x_4132_; 
v___x_4131_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__0));
v___x_4132_ = l_Lean_stringToMessageData(v___x_4131_);
return v___x_4132_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__3(void){
_start:
{
lean_object* v___x_4133_; lean_object* v___x_4134_; lean_object* v___x_4135_; lean_object* v___x_4136_; lean_object* v___x_4137_; lean_object* v___x_4138_; 
v___x_4133_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__2));
v___x_4134_ = lean_unsigned_to_nat(11u);
v___x_4135_ = lean_unsigned_to_nat(290u);
v___x_4136_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__1));
v___x_4137_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__0));
v___x_4138_ = l_mkPanicMessageWithDecl(v___x_4137_, v___x_4136_, v___x_4135_, v___x_4134_, v___x_4133_);
return v___x_4138_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__33___boxed(lean_object** _args){
lean_object* v___f_4139_ = _args[0];
lean_object* v_fn_4140_ = _args[1];
lean_object* v_fn_4141_ = _args[2];
lean_object* v_arg_4142_ = _args[3];
lean_object* v_arg_4143_ = _args[4];
lean_object* v___y_4144_ = _args[5];
lean_object* v_inst_4145_ = _args[6];
lean_object* v_inst_4146_ = _args[7];
lean_object* v_inst_4147_ = _args[8];
lean_object* v_toBind_4148_ = _args[9];
lean_object* v_toPure_4149_ = _args[10];
lean_object* v___x_4150_ = _args[11];
lean_object* v_mk_4151_ = _args[12];
lean_object* v_op_4152_ = _args[13];
lean_object* v_e_4153_ = _args[14];
lean_object* v_fn_4154_ = _args[15];
lean_object* v_simpAtom_4155_ = _args[16];
lean_object* v_____x_4156_ = _args[17];
_start:
{
lean_object* v_res_4157_; 
v_res_4157_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__33(v___f_4139_, v_fn_4140_, v_fn_4141_, v_arg_4142_, v_arg_4143_, v___y_4144_, v_inst_4145_, v_inst_4146_, v_inst_4147_, v_toBind_4148_, v_toPure_4149_, v___x_4150_, v_mk_4151_, v_op_4152_, v_e_4153_, v_fn_4154_, v_simpAtom_4155_, v_____x_4156_);
lean_dec_ref(v___y_4144_);
return v_res_4157_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34(lean_object* v___f_4158_, lean_object* v_e_4159_, lean_object* v___f_4160_, lean_object* v_inst_4161_, lean_object* v_inst_4162_, lean_object* v_inst_4163_, lean_object* v_toBind_4164_, lean_object* v_toPure_4165_, lean_object* v___x_4166_, lean_object* v_simpAtom_4167_, lean_object* v_fn_4168_, lean_object* v_mk_4169_, lean_object* v_op_4170_, lean_object* v___y_4171_, lean_object* v___y_4172_){
_start:
{
if (lean_ptr_tag(v_e_4159_) == 5)
{
lean_object* v_fn_4177_; 
v_fn_4177_ = lean_ctor_get(v_e_4159_, 0);
lean_inc_ref(v_fn_4177_);
if (lean_ptr_tag(v_fn_4177_) == 5)
{
lean_object* v_arg_4178_; lean_object* v_fn_4179_; lean_object* v_arg_4180_; lean_object* v___f_4181_; lean_object* v___x_4182_; lean_object* v___x_4183_; 
v_arg_4178_ = lean_ctor_get(v_e_4159_, 1);
lean_inc_ref(v_arg_4178_);
v_fn_4179_ = lean_ctor_get(v_fn_4177_, 0);
lean_inc_ref(v_fn_4179_);
v_arg_4180_ = lean_ctor_get(v_fn_4177_, 1);
lean_inc_ref_n(v_arg_4180_, 2);
lean_inc(v_simpAtom_4167_);
lean_inc(v_toBind_4164_);
lean_inc(v_inst_4163_);
lean_inc(v_inst_4162_);
lean_inc_ref(v_inst_4161_);
lean_inc_ref(v___y_4171_);
v___f_4181_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__33___boxed), 18, 17);
lean_closure_set(v___f_4181_, 0, v___f_4160_);
lean_closure_set(v___f_4181_, 1, v_fn_4177_);
lean_closure_set(v___f_4181_, 2, v_fn_4179_);
lean_closure_set(v___f_4181_, 3, v_arg_4180_);
lean_closure_set(v___f_4181_, 4, v_arg_4178_);
lean_closure_set(v___f_4181_, 5, v___y_4171_);
lean_closure_set(v___f_4181_, 6, v_inst_4161_);
lean_closure_set(v___f_4181_, 7, v_inst_4162_);
lean_closure_set(v___f_4181_, 8, v_inst_4163_);
lean_closure_set(v___f_4181_, 9, v_toBind_4164_);
lean_closure_set(v___f_4181_, 10, v_toPure_4165_);
lean_closure_set(v___f_4181_, 11, v___x_4166_);
lean_closure_set(v___f_4181_, 12, v_mk_4169_);
lean_closure_set(v___f_4181_, 13, v_op_4170_);
lean_closure_set(v___f_4181_, 14, v_e_4159_);
lean_closure_set(v___f_4181_, 15, v_fn_4168_);
lean_closure_set(v___f_4181_, 16, v_simpAtom_4167_);
v___x_4182_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4161_, v_inst_4162_, v_inst_4163_, v_simpAtom_4167_, v_arg_4180_, v___y_4171_, v___y_4172_);
v___x_4183_ = lean_apply_4(v_toBind_4164_, lean_box(0), lean_box(0), v___x_4182_, v___f_4181_);
return v___x_4183_;
}
else
{
lean_dec_ref_known(v_e_4159_, 2);
lean_dec_ref(v_fn_4177_);
lean_dec_ref(v_op_4170_);
lean_dec_ref(v_mk_4169_);
lean_dec_ref(v_fn_4168_);
lean_dec(v_simpAtom_4167_);
lean_dec(v___x_4166_);
lean_dec(v_toPure_4165_);
lean_dec(v_toBind_4164_);
lean_dec(v_inst_4163_);
lean_dec(v_inst_4162_);
lean_dec_ref(v_inst_4161_);
lean_dec(v___f_4160_);
goto v___jp_4173_;
}
}
else
{
lean_dec_ref(v_op_4170_);
lean_dec_ref(v_mk_4169_);
lean_dec_ref(v_fn_4168_);
lean_dec(v_simpAtom_4167_);
lean_dec(v___x_4166_);
lean_dec(v_toPure_4165_);
lean_dec(v_toBind_4164_);
lean_dec(v_inst_4163_);
lean_dec(v_inst_4162_);
lean_dec_ref(v_inst_4161_);
lean_dec(v___f_4160_);
lean_dec_ref(v_e_4159_);
goto v___jp_4173_;
}
v___jp_4173_:
{
lean_object* v___x_4174_; lean_object* v___x_18502__overap_4175_; lean_object* v___x_4176_; 
v___x_4174_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__3);
v___x_18502__overap_4175_ = l_panic___redArg(v___f_4158_, v___x_4174_);
lean_inc_ref(v___y_4171_);
v___x_4176_ = lean_apply_2(v___x_18502__overap_4175_, v___y_4171_, v___y_4172_);
return v___x_4176_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___boxed(lean_object* v___f_4184_, lean_object* v_e_4185_, lean_object* v___f_4186_, lean_object* v_inst_4187_, lean_object* v_inst_4188_, lean_object* v_inst_4189_, lean_object* v_toBind_4190_, lean_object* v_toPure_4191_, lean_object* v___x_4192_, lean_object* v_simpAtom_4193_, lean_object* v_fn_4194_, lean_object* v_mk_4195_, lean_object* v_op_4196_, lean_object* v___y_4197_, lean_object* v___y_4198_){
_start:
{
lean_object* v_res_4199_; 
v_res_4199_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34(v___f_4184_, v_e_4185_, v___f_4186_, v_inst_4187_, v_inst_4188_, v_inst_4189_, v_toBind_4190_, v_toPure_4191_, v___x_4192_, v_simpAtom_4193_, v_fn_4194_, v_mk_4195_, v_op_4196_, v___y_4197_, v___y_4198_);
lean_dec_ref(v___y_4197_);
lean_dec(v___f_4184_);
return v_res_4199_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___closed__0(void){
_start:
{
lean_object* v___x_4200_; lean_object* v___x_4201_; lean_object* v___x_4202_; lean_object* v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; 
v___x_4200_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__2));
v___x_4201_ = lean_unsigned_to_nat(11u);
v___x_4202_ = lean_unsigned_to_nat(322u);
v___x_4203_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__1));
v___x_4204_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__0));
v___x_4205_ = l_mkPanicMessageWithDecl(v___x_4204_, v___x_4203_, v___x_4202_, v___x_4201_, v___x_4200_);
return v___x_4205_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45(lean_object* v___f_4206_, lean_object* v___f_4207_, lean_object* v_toBind_4208_, lean_object* v_a_4209_, lean_object* v___f_4210_, lean_object* v_fst_4211_, lean_object* v___f_4212_, lean_object* v___f_4213_, lean_object* v___f_4214_, lean_object* v___f_4215_, lean_object* v___f_4216_, lean_object* v___f_4217_, lean_object* v___f_4218_, lean_object* v___f_4219_, lean_object* v___f_4220_, lean_object* v___f_4221_, lean_object* v___f_4222_, lean_object* v___f_4223_, lean_object* v___f_4224_, lean_object* v___f_4225_, lean_object* v_e_4226_, lean_object* v_inst_4227_, lean_object* v_inst_4228_, lean_object* v_toPure_4229_, lean_object* v_inst_4230_, lean_object* v___x_4231_, lean_object* v_simpAtom_4232_, lean_object* v___f_4233_, lean_object* v___f_4234_, lean_object* v___f_4235_, lean_object* v___f_4236_, lean_object* v_____x_4237_){
_start:
{
lean_object* v_fst_4238_; lean_object* v_snd_4239_; lean_object* v___y_4241_; lean_object* v___x_4245_; uint8_t v___x_4246_; 
v_fst_4238_ = lean_ctor_get(v_____x_4237_, 0);
lean_inc(v_fst_4238_);
v_snd_4239_ = lean_ctor_get(v_____x_4237_, 1);
lean_inc(v_snd_4239_);
lean_dec_ref(v_____x_4237_);
v___x_4245_ = l_Lean_Expr_cleanupAnnotations(v_fst_4238_);
lean_dec(v_fst_4238_);
v___x_4246_ = l_Lean_Expr_isApp(v___x_4245_);
if (v___x_4246_ == 0)
{
lean_dec_ref(v___x_4245_);
lean_dec(v___f_4236_);
lean_dec(v___f_4235_);
lean_dec(v___f_4234_);
lean_dec(v_simpAtom_4232_);
lean_dec(v___x_4231_);
lean_dec(v_inst_4230_);
lean_dec(v_toPure_4229_);
lean_dec(v_inst_4228_);
lean_dec_ref(v_inst_4227_);
lean_dec_ref(v_e_4226_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec_ref(v___f_4222_);
lean_dec_ref(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v___f_4214_);
lean_dec_ref(v___f_4213_);
lean_dec(v___f_4212_);
lean_dec_ref(v_fst_4211_);
lean_dec(v___f_4210_);
v___y_4241_ = v_a_4209_;
goto v___jp_4240_;
}
else
{
lean_object* v___x_4247_; uint8_t v___x_4248_; 
v___x_4247_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4245_);
lean_dec_ref(v___x_4245_);
v___x_4248_ = l_Lean_Expr_isApp(v___x_4247_);
if (v___x_4248_ == 0)
{
lean_dec_ref(v___x_4247_);
lean_dec(v___f_4236_);
lean_dec(v___f_4235_);
lean_dec(v___f_4234_);
lean_dec(v_simpAtom_4232_);
lean_dec(v___x_4231_);
lean_dec(v_inst_4230_);
lean_dec(v_toPure_4229_);
lean_dec(v_inst_4228_);
lean_dec_ref(v_inst_4227_);
lean_dec_ref(v_e_4226_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec_ref(v___f_4222_);
lean_dec_ref(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v___f_4214_);
lean_dec_ref(v___f_4213_);
lean_dec(v___f_4212_);
lean_dec_ref(v_fst_4211_);
lean_dec(v___f_4210_);
v___y_4241_ = v_a_4209_;
goto v___jp_4240_;
}
else
{
lean_object* v___x_4249_; lean_object* v___x_4250_; uint8_t v___x_4251_; 
v___x_4249_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4247_);
v___x_4250_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__43));
v___x_4251_ = l_Lean_Expr_isConstOf(v___x_4249_, v___x_4250_);
if (v___x_4251_ == 0)
{
uint8_t v___x_4252_; 
lean_dec(v___f_4236_);
v___x_4252_ = l_Lean_Expr_isApp(v___x_4249_);
if (v___x_4252_ == 0)
{
lean_dec_ref(v___x_4249_);
lean_dec_ref(v___x_4247_);
lean_dec(v___f_4235_);
lean_dec(v___f_4234_);
lean_dec(v_simpAtom_4232_);
lean_dec(v___x_4231_);
lean_dec(v_inst_4230_);
lean_dec(v_toPure_4229_);
lean_dec(v_inst_4228_);
lean_dec_ref(v_inst_4227_);
lean_dec_ref(v_e_4226_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec_ref(v___f_4222_);
lean_dec_ref(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v___f_4214_);
lean_dec_ref(v___f_4213_);
lean_dec(v___f_4212_);
lean_dec_ref(v_fst_4211_);
lean_dec(v___f_4210_);
v___y_4241_ = v_a_4209_;
goto v___jp_4240_;
}
else
{
lean_object* v___x_4253_; lean_object* v___x_4254_; uint8_t v___x_4255_; 
v___x_4253_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4249_);
lean_dec_ref(v___x_4249_);
v___x_4254_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22));
v___x_4255_ = l_Lean_Expr_isConstOf(v___x_4253_, v___x_4254_);
if (v___x_4255_ == 0)
{
lean_object* v___x_4256_; uint8_t v___x_4257_; 
lean_dec_ref(v___x_4247_);
lean_dec(v___f_4235_);
v___x_4256_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_4257_ = l_Lean_Expr_isConstOf(v___x_4253_, v___x_4256_);
if (v___x_4257_ == 0)
{
uint8_t v___x_4258_; 
lean_dec(v___f_4234_);
lean_dec(v_simpAtom_4232_);
lean_dec(v___x_4231_);
lean_dec(v_inst_4230_);
lean_dec(v_toPure_4229_);
lean_dec(v_inst_4228_);
lean_dec_ref(v_inst_4227_);
lean_dec_ref(v_e_4226_);
v___x_4258_ = l_Lean_Expr_isApp(v___x_4253_);
if (v___x_4258_ == 0)
{
lean_dec_ref(v___x_4253_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec_ref(v___f_4222_);
lean_dec_ref(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v___f_4214_);
lean_dec_ref(v___f_4213_);
lean_dec(v___f_4212_);
lean_dec_ref(v_fst_4211_);
lean_dec(v___f_4210_);
v___y_4241_ = v_a_4209_;
goto v___jp_4240_;
}
else
{
lean_object* v___x_4259_; uint8_t v___x_4260_; 
v___x_4259_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4253_);
v___x_4260_ = l_Lean_Expr_isApp(v___x_4259_);
if (v___x_4260_ == 0)
{
lean_dec_ref(v___x_4259_);
lean_dec_ref(v___x_4253_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec_ref(v___f_4222_);
lean_dec_ref(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v___f_4214_);
lean_dec_ref(v___f_4213_);
lean_dec(v___f_4212_);
lean_dec_ref(v_fst_4211_);
lean_dec(v___f_4210_);
v___y_4241_ = v_a_4209_;
goto v___jp_4240_;
}
else
{
lean_object* v___x_4261_; uint8_t v___x_4262_; 
v___x_4261_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4259_);
v___x_4262_ = l_Lean_Expr_isApp(v___x_4261_);
if (v___x_4262_ == 0)
{
lean_dec_ref(v___x_4261_);
lean_dec_ref(v___x_4259_);
lean_dec_ref(v___x_4253_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec_ref(v___f_4222_);
lean_dec_ref(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v___f_4214_);
lean_dec_ref(v___f_4213_);
lean_dec(v___f_4212_);
lean_dec_ref(v_fst_4211_);
lean_dec(v___f_4210_);
v___y_4241_ = v_a_4209_;
goto v___jp_4240_;
}
else
{
lean_object* v_arg_4263_; lean_object* v___x_4264_; lean_object* v___x_4265_; uint8_t v___x_4266_; 
v_arg_4263_ = lean_ctor_get(v___x_4261_, 1);
lean_inc_ref(v_arg_4263_);
v___x_4264_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4261_);
lean_dec_ref(v___x_4261_);
v___x_4265_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6));
v___x_4266_ = l_Lean_Expr_isConstOf(v___x_4264_, v___x_4265_);
if (v___x_4266_ == 0)
{
lean_object* v_arg_4267_; lean_object* v_arg_4268_; lean_object* v___x_4269_; uint8_t v___x_4270_; 
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec_ref(v___f_4222_);
lean_dec_ref(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec(v___f_4219_);
v_arg_4267_ = lean_ctor_get(v___x_4253_, 1);
lean_inc_ref(v_arg_4267_);
lean_dec_ref(v___x_4253_);
v_arg_4268_ = lean_ctor_get(v___x_4259_, 1);
lean_inc_ref(v_arg_4268_);
lean_dec_ref(v___x_4259_);
v___x_4269_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6));
v___x_4270_ = l_Lean_Expr_isConstOf(v___x_4264_, v___x_4269_);
if (v___x_4270_ == 0)
{
lean_object* v___x_4271_; uint8_t v___x_4272_; 
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
v___x_4271_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31));
v___x_4272_ = l_Lean_Expr_isConstOf(v___x_4264_, v___x_4271_);
lean_dec_ref(v___x_4264_);
if (v___x_4272_ == 0)
{
lean_dec_ref(v_arg_4268_);
lean_dec_ref(v_arg_4267_);
lean_dec_ref(v_arg_4263_);
lean_dec_ref(v___f_4214_);
lean_dec_ref(v___f_4213_);
lean_dec(v___f_4212_);
lean_dec_ref(v_fst_4211_);
lean_dec(v___f_4210_);
v___y_4241_ = v_a_4209_;
goto v___jp_4240_;
}
else
{
lean_object* v___x_4273_; 
lean_dec(v___f_4206_);
v___x_4273_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_arg_4263_, v_arg_4268_, v_arg_4267_);
lean_dec_ref(v_arg_4267_);
lean_dec_ref(v_arg_4268_);
if (!lean_is_scalar(v___x_4273_))
{
lean_object* v_addFn_4276_; lean_object* v___x_4277_; 
lean_dec_ref_known(v___x_4273_, 1);
lean_dec(v___f_4210_);
lean_dec(v_toBind_4208_);
lean_dec(v___f_4207_);
v_addFn_4276_ = lean_ctor_get(v_fst_4211_, 4);
lean_inc_ref(v_addFn_4276_);
lean_dec_ref(v_fst_4211_);
lean_inc_ref(v_a_4209_);
v___x_4277_ = lean_apply_5(v___f_4212_, v_addFn_4276_, v___f_4213_, v___f_4214_, v_a_4209_, v_snd_4239_);
return v___x_4277_;
}
else
{
lean_object* v___x_4274_; lean_object* v___x_4275_; 
lean_dec_ref(v___f_4214_);
lean_dec_ref(v___f_4213_);
lean_dec(v___f_4212_);
lean_dec_ref(v_fst_4211_);
lean_inc_ref(v_a_4209_);
v___x_4274_ = lean_apply_2(v___f_4207_, v_a_4209_, v_snd_4239_);
v___x_4275_ = lean_apply_4(v_toBind_4208_, lean_box(0), lean_box(0), v___x_4274_, v___f_4210_);
return v___x_4275_;
}
}
}
else
{
lean_object* v_subFn_x3f_4278_; 
lean_dec_ref(v___x_4264_);
lean_dec_ref(v___f_4214_);
lean_dec_ref(v___f_4213_);
lean_dec(v___f_4210_);
lean_dec(v___f_4206_);
v_subFn_x3f_4278_ = lean_ctor_get(v_fst_4211_, 8);
lean_inc(v_subFn_x3f_4278_);
lean_dec_ref(v_fst_4211_);
if (lean_obj_tag(v_subFn_x3f_4278_) == 1)
{
lean_object* v_val_4279_; lean_object* v___x_4280_; 
lean_dec(v___f_4218_);
v_val_4279_ = lean_ctor_get(v_subFn_x3f_4278_, 0);
lean_inc(v_val_4279_);
lean_dec_ref_known(v_subFn_x3f_4278_, 1);
v___x_4280_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_arg_4263_, v_arg_4268_, v_arg_4267_);
lean_dec_ref(v_arg_4267_);
lean_dec_ref(v_arg_4268_);
if (!lean_is_scalar(v___x_4280_))
{
lean_object* v___x_4283_; 
lean_dec_ref_known(v___x_4280_, 1);
lean_dec(v___f_4215_);
lean_dec(v_toBind_4208_);
lean_dec(v___f_4207_);
lean_inc_ref(v_a_4209_);
v___x_4283_ = lean_apply_5(v___f_4212_, v_val_4279_, v___f_4216_, v___f_4217_, v_a_4209_, v_snd_4239_);
return v___x_4283_;
}
else
{
lean_object* v___x_4281_; lean_object* v___x_4282_; 
lean_dec(v_val_4279_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4212_);
lean_inc_ref(v_a_4209_);
v___x_4281_ = lean_apply_2(v___f_4207_, v_a_4209_, v_snd_4239_);
v___x_4282_ = lean_apply_4(v_toBind_4208_, lean_box(0), lean_box(0), v___x_4281_, v___f_4215_);
return v___x_4282_;
}
}
else
{
lean_object* v___x_4284_; lean_object* v___x_4285_; 
lean_dec(v_subFn_x3f_4278_);
lean_dec_ref(v_arg_4268_);
lean_dec_ref(v_arg_4267_);
lean_dec_ref(v_arg_4263_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec(v___f_4212_);
lean_inc_ref(v_a_4209_);
v___x_4284_ = lean_apply_2(v___f_4207_, v_a_4209_, v_snd_4239_);
v___x_4285_ = lean_apply_4(v_toBind_4208_, lean_box(0), lean_box(0), v___x_4284_, v___f_4218_);
return v___x_4285_;
}
}
}
else
{
lean_object* v___x_4286_; uint8_t v___x_4287_; 
lean_dec_ref(v___x_4264_);
lean_dec_ref(v___x_4259_);
lean_dec_ref(v___x_4253_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v___f_4214_);
lean_dec_ref(v___f_4213_);
lean_dec(v___f_4212_);
lean_dec(v___f_4210_);
lean_dec(v___f_4206_);
v___x_4286_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_4287_ = l_Lean_Expr_isConstOf(v_arg_4263_, v___x_4286_);
if (v___x_4287_ == 0)
{
lean_object* v___x_4288_; uint8_t v___x_4289_; 
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
v___x_4288_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5));
v___x_4289_ = l_Lean_Expr_isConstOf(v_arg_4263_, v___x_4288_);
lean_dec_ref(v_arg_4263_);
if (v___x_4289_ == 0)
{
lean_object* v___x_4290_; lean_object* v___x_4291_; 
lean_dec(v___f_4223_);
lean_dec_ref(v___f_4222_);
lean_dec_ref(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec_ref(v_fst_4211_);
lean_inc_ref(v_a_4209_);
v___x_4290_ = lean_apply_2(v___f_4207_, v_a_4209_, v_snd_4239_);
v___x_4291_ = lean_apply_4(v_toBind_4208_, lean_box(0), lean_box(0), v___x_4290_, v___f_4219_);
return v___x_4291_;
}
else
{
lean_object* v_intSMulFn_x3f_4292_; 
lean_dec(v___f_4219_);
v_intSMulFn_x3f_4292_ = lean_ctor_get(v_fst_4211_, 10);
lean_inc(v_intSMulFn_x3f_4292_);
lean_dec_ref(v_fst_4211_);
if (lean_obj_tag(v_intSMulFn_x3f_4292_) == 1)
{
lean_object* v_val_4293_; lean_object* v___x_4294_; 
lean_dec(v___f_4223_);
lean_dec(v_toBind_4208_);
lean_dec(v___f_4207_);
v_val_4293_ = lean_ctor_get(v_intSMulFn_x3f_4292_, 0);
lean_inc(v_val_4293_);
lean_dec_ref_known(v_intSMulFn_x3f_4292_, 1);
lean_inc_ref(v_a_4209_);
v___x_4294_ = lean_apply_5(v___f_4220_, v_val_4293_, v___f_4221_, v___f_4222_, v_a_4209_, v_snd_4239_);
return v___x_4294_;
}
else
{
lean_object* v___x_4295_; lean_object* v___x_4296_; 
lean_dec(v_intSMulFn_x3f_4292_);
lean_dec_ref(v___f_4222_);
lean_dec_ref(v___f_4221_);
lean_dec(v___f_4220_);
lean_inc_ref(v_a_4209_);
v___x_4295_ = lean_apply_2(v___f_4207_, v_a_4209_, v_snd_4239_);
v___x_4296_ = lean_apply_4(v_toBind_4208_, lean_box(0), lean_box(0), v___x_4295_, v___f_4223_);
return v___x_4296_;
}
}
}
else
{
lean_object* v_natSMulFn_4297_; lean_object* v___x_4298_; 
lean_dec_ref(v_arg_4263_);
lean_dec(v___f_4223_);
lean_dec_ref(v___f_4222_);
lean_dec_ref(v___f_4221_);
lean_dec(v___f_4219_);
lean_dec(v_toBind_4208_);
lean_dec(v___f_4207_);
v_natSMulFn_4297_ = lean_ctor_get(v_fst_4211_, 5);
lean_inc_ref(v_natSMulFn_4297_);
lean_dec_ref(v_fst_4211_);
lean_inc_ref(v_a_4209_);
v___x_4298_ = lean_apply_5(v___f_4220_, v_natSMulFn_4297_, v___f_4224_, v___f_4225_, v_a_4209_, v_snd_4239_);
return v___x_4298_;
}
}
}
}
}
}
else
{
lean_object* v_negFn_x3f_4299_; 
lean_dec_ref(v___x_4253_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec_ref(v___f_4222_);
lean_dec_ref(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v___f_4214_);
lean_dec_ref(v___f_4213_);
lean_dec(v___f_4212_);
lean_dec(v___f_4210_);
lean_dec(v___f_4206_);
v_negFn_x3f_4299_ = lean_ctor_get(v_fst_4211_, 9);
lean_inc(v_negFn_x3f_4299_);
lean_dec_ref(v_fst_4211_);
if (lean_obj_tag(v_negFn_x3f_4299_) == 1)
{
lean_dec(v___f_4234_);
lean_dec(v___f_4207_);
if (lean_ptr_tag(v_e_4226_) == 5)
{
lean_object* v_val_4300_; lean_object* v_fn_4301_; lean_object* v_arg_4302_; lean_object* v___x_4303_; lean_object* v___f_4304_; lean_object* v___f_4305_; lean_object* v___x_4306_; lean_object* v___f_4307_; lean_object* v___x_4308_; lean_object* v___x_4309_; 
v_val_4300_ = lean_ctor_get(v_negFn_x3f_4299_, 0);
lean_inc(v_val_4300_);
lean_dec_ref_known(v_negFn_x3f_4299_, 1);
v_fn_4301_ = lean_ctor_get(v_e_4226_, 0);
lean_inc_ref_n(v_fn_4301_, 2);
v_arg_4302_ = lean_ctor_get(v_e_4226_, 1);
lean_inc_ref_n(v_arg_4302_, 3);
v___x_4303_ = lean_box(v___x_4257_);
lean_inc_ref_n(v_e_4226_, 2);
lean_inc_ref_n(v_inst_4227_, 2);
v___f_4304_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__36___boxed), 4, 3);
lean_closure_set(v___f_4304_, 0, v_inst_4227_);
lean_closure_set(v___f_4304_, 1, v_e_4226_);
lean_closure_set(v___f_4304_, 2, v___x_4303_);
lean_inc_n(v_toBind_4208_, 2);
lean_inc(v_toPure_4229_);
lean_inc_n(v_inst_4228_, 2);
v___f_4305_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__38), 8, 7);
lean_closure_set(v___f_4305_, 0, v_e_4226_);
lean_closure_set(v___f_4305_, 1, v_fn_4301_);
lean_closure_set(v___f_4305_, 2, v_arg_4302_);
lean_closure_set(v___f_4305_, 3, v_inst_4228_);
lean_closure_set(v___f_4305_, 4, v_toPure_4229_);
lean_closure_set(v___f_4305_, 5, v_toBind_4208_);
lean_closure_set(v___f_4305_, 6, v___f_4304_);
v___x_4306_ = lean_box(v___x_4255_);
lean_inc_ref(v_a_4209_);
lean_inc(v_inst_4230_);
v___f_4307_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__40___boxed), 14, 13);
lean_closure_set(v___f_4307_, 0, v___x_4306_);
lean_closure_set(v___f_4307_, 1, v_toPure_4229_);
lean_closure_set(v___f_4307_, 2, v_inst_4227_);
lean_closure_set(v___f_4307_, 3, v_inst_4228_);
lean_closure_set(v___f_4307_, 4, v_inst_4230_);
lean_closure_set(v___f_4307_, 5, v_arg_4302_);
lean_closure_set(v___f_4307_, 6, v_a_4209_);
lean_closure_set(v___f_4307_, 7, v_toBind_4208_);
lean_closure_set(v___f_4307_, 8, v___f_4305_);
lean_closure_set(v___f_4307_, 9, v___x_4231_);
lean_closure_set(v___f_4307_, 10, v_e_4226_);
lean_closure_set(v___f_4307_, 11, v_fn_4301_);
lean_closure_set(v___f_4307_, 12, v_val_4300_);
v___x_4308_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4227_, v_inst_4228_, v_inst_4230_, v_simpAtom_4232_, v_arg_4302_, v_a_4209_, v_snd_4239_);
v___x_4309_ = lean_apply_4(v_toBind_4208_, lean_box(0), lean_box(0), v___x_4308_, v___f_4307_);
return v___x_4309_;
}
else
{
lean_object* v___x_4310_; lean_object* v___x_18773__overap_4311_; lean_object* v___x_4312_; 
lean_dec_ref_known(v_negFn_x3f_4299_, 1);
lean_dec(v_simpAtom_4232_);
lean_dec(v___x_4231_);
lean_dec(v_inst_4230_);
lean_dec(v_toPure_4229_);
lean_dec(v_inst_4228_);
lean_dec_ref(v_inst_4227_);
lean_dec_ref(v_e_4226_);
lean_dec(v_toBind_4208_);
v___x_4310_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___closed__0);
v___x_18773__overap_4311_ = l_panic___redArg(v___f_4233_, v___x_4310_);
lean_inc_ref(v_a_4209_);
v___x_4312_ = lean_apply_2(v___x_18773__overap_4311_, v_a_4209_, v_snd_4239_);
return v___x_4312_;
}
}
else
{
lean_object* v___x_4313_; lean_object* v___x_4314_; 
lean_dec(v_negFn_x3f_4299_);
lean_dec(v_simpAtom_4232_);
lean_dec(v___x_4231_);
lean_dec(v_inst_4230_);
lean_dec(v_toPure_4229_);
lean_dec(v_inst_4228_);
lean_dec_ref(v_inst_4227_);
lean_dec_ref(v_e_4226_);
lean_inc_ref(v_a_4209_);
v___x_4313_ = lean_apply_2(v___f_4207_, v_a_4209_, v_snd_4239_);
v___x_4314_ = lean_apply_4(v_toBind_4208_, lean_box(0), lean_box(0), v___x_4313_, v___f_4234_);
return v___x_4314_;
}
}
}
else
{
lean_object* v_arg_4315_; lean_object* v___x_4316_; lean_object* v___f_4317_; lean_object* v___x_4318_; lean_object* v___f_4319_; lean_object* v___x_4320_; lean_object* v___x_4321_; 
lean_dec_ref(v___x_4253_);
lean_dec(v___f_4234_);
lean_dec(v_simpAtom_4232_);
lean_dec(v___x_4231_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec_ref(v___f_4222_);
lean_dec_ref(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v___f_4214_);
lean_dec_ref(v___f_4213_);
lean_dec(v___f_4212_);
lean_dec(v___f_4210_);
lean_dec(v___f_4206_);
v_arg_4315_ = lean_ctor_get(v___x_4247_, 1);
lean_inc_ref(v_arg_4315_);
lean_dec_ref(v___x_4247_);
v___x_4316_ = lean_box(v___x_4251_);
lean_inc(v_toPure_4229_);
lean_inc_n(v_toBind_4208_, 2);
lean_inc_ref_n(v_a_4209_, 2);
v___f_4317_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___boxed), 9, 8);
lean_closure_set(v___f_4317_, 0, v___f_4207_);
lean_closure_set(v___f_4317_, 1, v_a_4209_);
lean_closure_set(v___f_4317_, 2, v_toBind_4208_);
lean_closure_set(v___f_4317_, 3, v___f_4235_);
lean_closure_set(v___f_4317_, 4, v_arg_4315_);
lean_closure_set(v___f_4317_, 5, v_fst_4211_);
lean_closure_set(v___f_4317_, 6, v___x_4316_);
lean_closure_set(v___f_4317_, 7, v_toPure_4229_);
v___x_4318_ = lean_box(v___x_4251_);
lean_inc_ref(v_e_4226_);
lean_inc_ref(v_inst_4227_);
v___f_4319_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__44___boxed), 9, 8);
lean_closure_set(v___f_4319_, 0, v_inst_4227_);
lean_closure_set(v___f_4319_, 1, v_inst_4228_);
lean_closure_set(v___f_4319_, 2, v_a_4209_);
lean_closure_set(v___f_4319_, 3, v___x_4318_);
lean_closure_set(v___f_4319_, 4, v_toPure_4229_);
lean_closure_set(v___f_4319_, 5, v_e_4226_);
lean_closure_set(v___f_4319_, 6, v_toBind_4208_);
lean_closure_set(v___f_4319_, 7, v___f_4317_);
v___x_4320_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg(v_inst_4227_, v_inst_4230_, v_e_4226_, v_snd_4239_);
lean_dec_ref(v_e_4226_);
v___x_4321_ = lean_apply_4(v_toBind_4208_, lean_box(0), lean_box(0), v___x_4320_, v___f_4319_);
return v___x_4321_;
}
}
}
else
{
lean_object* v___x_4322_; lean_object* v___x_4323_; lean_object* v___f_4324_; lean_object* v___x_4325_; lean_object* v___x_4326_; 
lean_dec_ref(v___x_4249_);
lean_dec_ref(v___x_4247_);
lean_dec(v___f_4235_);
lean_dec(v___f_4234_);
lean_dec(v_simpAtom_4232_);
lean_dec(v___x_4231_);
lean_dec(v_inst_4230_);
lean_dec_ref(v_inst_4227_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec_ref(v___f_4222_);
lean_dec_ref(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v___f_4214_);
lean_dec_ref(v___f_4213_);
lean_dec(v___f_4212_);
lean_dec_ref(v_fst_4211_);
lean_dec(v___f_4210_);
lean_dec(v___f_4207_);
lean_dec(v___f_4206_);
v___x_4322_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed), 8, 1);
lean_closure_set(v___x_4322_, 0, v_e_4226_);
v___x_4323_ = lean_apply_2(v_inst_4228_, lean_box(0), v___x_4322_);
v___f_4324_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13), 3, 2);
lean_closure_set(v___f_4324_, 0, v_snd_4239_);
lean_closure_set(v___f_4324_, 1, v_toPure_4229_);
lean_inc(v_toBind_4208_);
v___x_4325_ = lean_apply_4(v_toBind_4208_, lean_box(0), lean_box(0), v___x_4323_, v___f_4324_);
v___x_4326_ = lean_apply_4(v_toBind_4208_, lean_box(0), lean_box(0), v___x_4325_, v___f_4236_);
return v___x_4326_;
}
}
}
v___jp_4240_:
{
lean_object* v___f_4242_; lean_object* v___x_4243_; lean_object* v___x_4244_; 
lean_inc_ref_n(v___y_4241_, 2);
v___f_4242_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__35___boxed), 3, 2);
lean_closure_set(v___f_4242_, 0, v___f_4206_);
lean_closure_set(v___f_4242_, 1, v___y_4241_);
v___x_4243_ = lean_apply_2(v___f_4207_, v___y_4241_, v_snd_4239_);
v___x_4244_ = lean_apply_4(v_toBind_4208_, lean_box(0), lean_box(0), v___x_4243_, v___f_4242_);
return v___x_4244_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___boxed(lean_object** _args){
lean_object* v___f_4327_ = _args[0];
lean_object* v___f_4328_ = _args[1];
lean_object* v_toBind_4329_ = _args[2];
lean_object* v_a_4330_ = _args[3];
lean_object* v___f_4331_ = _args[4];
lean_object* v_fst_4332_ = _args[5];
lean_object* v___f_4333_ = _args[6];
lean_object* v___f_4334_ = _args[7];
lean_object* v___f_4335_ = _args[8];
lean_object* v___f_4336_ = _args[9];
lean_object* v___f_4337_ = _args[10];
lean_object* v___f_4338_ = _args[11];
lean_object* v___f_4339_ = _args[12];
lean_object* v___f_4340_ = _args[13];
lean_object* v___f_4341_ = _args[14];
lean_object* v___f_4342_ = _args[15];
lean_object* v___f_4343_ = _args[16];
lean_object* v___f_4344_ = _args[17];
lean_object* v___f_4345_ = _args[18];
lean_object* v___f_4346_ = _args[19];
lean_object* v_e_4347_ = _args[20];
lean_object* v_inst_4348_ = _args[21];
lean_object* v_inst_4349_ = _args[22];
lean_object* v_toPure_4350_ = _args[23];
lean_object* v_inst_4351_ = _args[24];
lean_object* v___x_4352_ = _args[25];
lean_object* v_simpAtom_4353_ = _args[26];
lean_object* v___f_4354_ = _args[27];
lean_object* v___f_4355_ = _args[28];
lean_object* v___f_4356_ = _args[29];
lean_object* v___f_4357_ = _args[30];
lean_object* v_____x_4358_ = _args[31];
_start:
{
lean_object* v_res_4359_; 
v_res_4359_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45(v___f_4327_, v___f_4328_, v_toBind_4329_, v_a_4330_, v___f_4331_, v_fst_4332_, v___f_4333_, v___f_4334_, v___f_4335_, v___f_4336_, v___f_4337_, v___f_4338_, v___f_4339_, v___f_4340_, v___f_4341_, v___f_4342_, v___f_4343_, v___f_4344_, v___f_4345_, v___f_4346_, v_e_4347_, v_inst_4348_, v_inst_4349_, v_toPure_4350_, v_inst_4351_, v___x_4352_, v_simpAtom_4353_, v___f_4354_, v___f_4355_, v___f_4356_, v___f_4357_, v_____x_4358_);
lean_dec(v___f_4354_);
lean_dec_ref(v_a_4330_);
return v_res_4359_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46(lean_object* v_e_4360_, lean_object* v_inst_4361_, lean_object* v_inst_4362_, lean_object* v_toPure_4363_, lean_object* v_toBind_4364_, lean_object* v_inst_4365_, lean_object* v_simpAtom_4366_, lean_object* v_a_4367_, lean_object* v___f_4368_, lean_object* v___f_4369_, lean_object* v___f_4370_, lean_object* v___f_4371_, lean_object* v___f_4372_, lean_object* v___f_4373_, lean_object* v___f_4374_, lean_object* v___f_4375_, lean_object* v___f_4376_, lean_object* v___f_4377_, lean_object* v___f_4378_, lean_object* v___f_4379_, lean_object* v___f_4380_, lean_object* v___f_4381_, lean_object* v___f_4382_, lean_object* v___f_4383_, lean_object* v___f_4384_, lean_object* v___f_4385_, lean_object* v___f_4386_, lean_object* v_____x_4387_){
_start:
{
if (lean_ptr_tag(v_e_4360_) == 10)
{
lean_object* v_snd_4388_; lean_object* v_expr_4389_; lean_object* v___f_4390_; lean_object* v___x_4391_; lean_object* v___x_4392_; 
lean_dec(v___f_4386_);
lean_dec(v___f_4385_);
lean_dec_ref(v___f_4384_);
lean_dec_ref(v___f_4383_);
lean_dec(v___f_4382_);
lean_dec_ref(v___f_4381_);
lean_dec_ref(v___f_4380_);
lean_dec(v___f_4379_);
lean_dec(v___f_4378_);
lean_dec_ref(v___f_4377_);
lean_dec_ref(v___f_4376_);
lean_dec(v___f_4375_);
lean_dec_ref(v___f_4374_);
lean_dec_ref(v___f_4373_);
lean_dec(v___f_4372_);
lean_dec(v___f_4371_);
lean_dec(v___f_4370_);
lean_dec(v___f_4369_);
lean_dec(v___f_4368_);
v_snd_4388_ = lean_ctor_get(v_____x_4387_, 1);
lean_inc(v_snd_4388_);
lean_dec_ref(v_____x_4387_);
v_expr_4389_ = lean_ctor_get(v_e_4360_, 1);
lean_inc_ref_n(v_expr_4389_, 2);
lean_inc(v_toBind_4364_);
lean_inc(v_inst_4362_);
lean_inc_ref(v_inst_4361_);
v___f_4390_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__14), 7, 6);
lean_closure_set(v___f_4390_, 0, v_expr_4389_);
lean_closure_set(v___f_4390_, 1, v_inst_4361_);
lean_closure_set(v___f_4390_, 2, v_inst_4362_);
lean_closure_set(v___f_4390_, 3, v_e_4360_);
lean_closure_set(v___f_4390_, 4, v_toPure_4363_);
lean_closure_set(v___f_4390_, 5, v_toBind_4364_);
v___x_4391_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4361_, v_inst_4362_, v_inst_4365_, v_simpAtom_4366_, v_expr_4389_, v_a_4367_, v_snd_4388_);
v___x_4392_ = lean_apply_4(v_toBind_4364_, lean_box(0), lean_box(0), v___x_4391_, v___f_4390_);
return v___x_4392_;
}
else
{
lean_object* v_fst_4393_; lean_object* v_snd_4394_; lean_object* v___x_4396_; uint8_t v_isShared_4397_; uint8_t v_isSharedCheck_4416_; 
v_fst_4393_ = lean_ctor_get(v_____x_4387_, 0);
v_snd_4394_ = lean_ctor_get(v_____x_4387_, 1);
v_isSharedCheck_4416_ = !lean_is_exclusive(v_____x_4387_);
if (v_isSharedCheck_4416_ == 0)
{
v___x_4396_ = v_____x_4387_;
v_isShared_4397_ = v_isSharedCheck_4416_;
goto v_resetjp_4395_;
}
else
{
lean_inc(v_snd_4394_);
lean_inc(v_fst_4393_);
lean_dec(v_____x_4387_);
v___x_4396_ = lean_box(0);
v_isShared_4397_ = v_isSharedCheck_4416_;
goto v_resetjp_4395_;
}
v_resetjp_4395_:
{
lean_object* v___x_4398_; lean_object* v___x_4399_; lean_object* v___f_4400_; lean_object* v___f_4401_; lean_object* v___f_4402_; lean_object* v___x_4403_; lean_object* v___x_4405_; 
lean_inc_n(v_simpAtom_4366_, 2);
lean_inc_ref_n(v_e_4360_, 3);
v___x_4398_ = lean_apply_1(v_simpAtom_4366_, v_e_4360_);
v___x_4399_ = l_Lean_indentExpr(v_e_4360_);
lean_inc(v___x_4398_);
lean_inc(v_inst_4365_);
lean_inc_ref(v_inst_4361_);
lean_inc_n(v_toBind_4364_, 3);
lean_inc(v_inst_4362_);
lean_inc_n(v_toPure_4363_, 3);
lean_inc(v___f_4369_);
lean_inc(v___f_4368_);
v___f_4400_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___boxed), 15, 10);
lean_closure_set(v___f_4400_, 0, v___f_4368_);
lean_closure_set(v___f_4400_, 1, v_e_4360_);
lean_closure_set(v___f_4400_, 2, v___f_4369_);
lean_closure_set(v___f_4400_, 3, v_toPure_4363_);
lean_closure_set(v___f_4400_, 4, v_inst_4362_);
lean_closure_set(v___f_4400_, 5, v_toBind_4364_);
lean_closure_set(v___f_4400_, 6, v_inst_4361_);
lean_closure_set(v___f_4400_, 7, v_inst_4365_);
lean_closure_set(v___f_4400_, 8, v_simpAtom_4366_);
lean_closure_set(v___f_4400_, 9, v___x_4398_);
v___f_4401_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__25___boxed), 5, 3);
lean_closure_set(v___f_4401_, 0, v_toPure_4363_);
lean_closure_set(v___f_4401_, 1, v_toBind_4364_);
lean_closure_set(v___f_4401_, 2, v___x_4398_);
lean_inc_ref(v_a_4367_);
lean_inc_ref(v___f_4401_);
lean_inc(v_fst_4393_);
v___f_4402_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__23___boxed), 7, 6);
lean_closure_set(v___f_4402_, 0, v_fst_4393_);
lean_closure_set(v___f_4402_, 1, v___f_4401_);
lean_closure_set(v___f_4402_, 2, v_a_4367_);
lean_closure_set(v___f_4402_, 3, v_toBind_4364_);
lean_closure_set(v___f_4402_, 4, v___f_4370_);
lean_closure_set(v___f_4402_, 5, v_toPure_4363_);
v___x_4403_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__1, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__1);
if (v_isShared_4397_ == 0)
{
lean_ctor_set_tag(v___x_4396_, 8);
lean_ctor_set(v___x_4396_, 1, v___x_4399_);
lean_ctor_set(v___x_4396_, 0, v___x_4403_);
v___x_4405_ = v___x_4396_;
goto v_reusejp_4404_;
}
else
{
lean_object* v_reuseFailAlloc_4415_; 
v_reuseFailAlloc_4415_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4415_, 0, v___x_4403_);
lean_ctor_set(v_reuseFailAlloc_4415_, 1, v___x_4399_);
v___x_4405_ = v_reuseFailAlloc_4415_;
goto v_reusejp_4404_;
}
v_reusejp_4404_:
{
lean_object* v___x_4406_; lean_object* v___x_4407_; lean_object* v___f_4408_; lean_object* v___f_4409_; lean_object* v___x_4410_; lean_object* v___x_4411_; lean_object* v___f_4412_; lean_object* v___x_4413_; lean_object* v___x_4414_; 
v___x_4406_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_reportIssueIfVerbose___boxed), 8, 1);
lean_closure_set(v___x_4406_, 0, v___x_4405_);
lean_inc_n(v_inst_4362_, 2);
v___x_4407_ = lean_apply_2(v_inst_4362_, lean_box(0), v___x_4406_);
lean_inc(v_simpAtom_4366_);
lean_inc(v___x_4407_);
lean_inc_n(v_toPure_4363_, 2);
lean_inc_n(v_toBind_4364_, 3);
lean_inc_n(v_inst_4365_, 2);
lean_inc_ref(v_inst_4361_);
lean_inc_ref_n(v_e_4360_, 2);
lean_inc(v___f_4368_);
v___f_4408_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___boxed), 15, 10);
lean_closure_set(v___f_4408_, 0, v___f_4368_);
lean_closure_set(v___f_4408_, 1, v_e_4360_);
lean_closure_set(v___f_4408_, 2, v___f_4369_);
lean_closure_set(v___f_4408_, 3, v_inst_4361_);
lean_closure_set(v___f_4408_, 4, v_inst_4362_);
lean_closure_set(v___f_4408_, 5, v_inst_4365_);
lean_closure_set(v___f_4408_, 6, v_toBind_4364_);
lean_closure_set(v___f_4408_, 7, v_toPure_4363_);
lean_closure_set(v___f_4408_, 8, v___x_4407_);
lean_closure_set(v___f_4408_, 9, v_simpAtom_4366_);
lean_inc_ref(v_a_4367_);
v___f_4409_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___boxed), 32, 31);
lean_closure_set(v___f_4409_, 0, v___f_4371_);
lean_closure_set(v___f_4409_, 1, v___f_4401_);
lean_closure_set(v___f_4409_, 2, v_toBind_4364_);
lean_closure_set(v___f_4409_, 3, v_a_4367_);
lean_closure_set(v___f_4409_, 4, v___f_4372_);
lean_closure_set(v___f_4409_, 5, v_fst_4393_);
lean_closure_set(v___f_4409_, 6, v___f_4408_);
lean_closure_set(v___f_4409_, 7, v___f_4373_);
lean_closure_set(v___f_4409_, 8, v___f_4374_);
lean_closure_set(v___f_4409_, 9, v___f_4375_);
lean_closure_set(v___f_4409_, 10, v___f_4376_);
lean_closure_set(v___f_4409_, 11, v___f_4377_);
lean_closure_set(v___f_4409_, 12, v___f_4378_);
lean_closure_set(v___f_4409_, 13, v___f_4379_);
lean_closure_set(v___f_4409_, 14, v___f_4400_);
lean_closure_set(v___f_4409_, 15, v___f_4380_);
lean_closure_set(v___f_4409_, 16, v___f_4381_);
lean_closure_set(v___f_4409_, 17, v___f_4382_);
lean_closure_set(v___f_4409_, 18, v___f_4383_);
lean_closure_set(v___f_4409_, 19, v___f_4384_);
lean_closure_set(v___f_4409_, 20, v_e_4360_);
lean_closure_set(v___f_4409_, 21, v_inst_4361_);
lean_closure_set(v___f_4409_, 22, v_inst_4362_);
lean_closure_set(v___f_4409_, 23, v_toPure_4363_);
lean_closure_set(v___f_4409_, 24, v_inst_4365_);
lean_closure_set(v___f_4409_, 25, v___x_4407_);
lean_closure_set(v___f_4409_, 26, v_simpAtom_4366_);
lean_closure_set(v___f_4409_, 27, v___f_4368_);
lean_closure_set(v___f_4409_, 28, v___f_4385_);
lean_closure_set(v___f_4409_, 29, v___f_4386_);
lean_closure_set(v___f_4409_, 30, v___f_4402_);
v___x_4410_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateMVarsIfMVarApp___boxed), 6, 1);
lean_closure_set(v___x_4410_, 0, v_e_4360_);
v___x_4411_ = lean_apply_2(v_inst_4365_, lean_box(0), v___x_4410_);
v___f_4412_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13), 3, 2);
lean_closure_set(v___f_4412_, 0, v_snd_4394_);
lean_closure_set(v___f_4412_, 1, v_toPure_4363_);
v___x_4413_ = lean_apply_4(v_toBind_4364_, lean_box(0), lean_box(0), v___x_4411_, v___f_4412_);
v___x_4414_ = lean_apply_4(v_toBind_4364_, lean_box(0), lean_box(0), v___x_4413_, v___f_4409_);
return v___x_4414_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___boxed(lean_object** _args){
lean_object* v_e_4417_ = _args[0];
lean_object* v_inst_4418_ = _args[1];
lean_object* v_inst_4419_ = _args[2];
lean_object* v_toPure_4420_ = _args[3];
lean_object* v_toBind_4421_ = _args[4];
lean_object* v_inst_4422_ = _args[5];
lean_object* v_simpAtom_4423_ = _args[6];
lean_object* v_a_4424_ = _args[7];
lean_object* v___f_4425_ = _args[8];
lean_object* v___f_4426_ = _args[9];
lean_object* v___f_4427_ = _args[10];
lean_object* v___f_4428_ = _args[11];
lean_object* v___f_4429_ = _args[12];
lean_object* v___f_4430_ = _args[13];
lean_object* v___f_4431_ = _args[14];
lean_object* v___f_4432_ = _args[15];
lean_object* v___f_4433_ = _args[16];
lean_object* v___f_4434_ = _args[17];
lean_object* v___f_4435_ = _args[18];
lean_object* v___f_4436_ = _args[19];
lean_object* v___f_4437_ = _args[20];
lean_object* v___f_4438_ = _args[21];
lean_object* v___f_4439_ = _args[22];
lean_object* v___f_4440_ = _args[23];
lean_object* v___f_4441_ = _args[24];
lean_object* v___f_4442_ = _args[25];
lean_object* v___f_4443_ = _args[26];
lean_object* v_____x_4444_ = _args[27];
_start:
{
lean_object* v_res_4445_; 
v_res_4445_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46(v_e_4417_, v_inst_4418_, v_inst_4419_, v_toPure_4420_, v_toBind_4421_, v_inst_4422_, v_simpAtom_4423_, v_a_4424_, v___f_4425_, v___f_4426_, v___f_4427_, v___f_4428_, v___f_4429_, v___f_4430_, v___f_4431_, v___f_4432_, v___f_4433_, v___f_4434_, v___f_4435_, v___f_4436_, v___f_4437_, v___f_4438_, v___f_4439_, v___f_4440_, v___f_4441_, v___f_4442_, v___f_4443_, v_____x_4444_);
lean_dec_ref(v_a_4424_);
return v_res_4445_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(lean_object* v_inst_4446_, lean_object* v_inst_4447_, lean_object* v_inst_4448_, lean_object* v_simpAtom_4449_, lean_object* v_e_4450_, lean_object* v_a_4451_, lean_object* v_a_4452_){
_start:
{
lean_object* v___f_4453_; lean_object* v___f_4454_; lean_object* v___f_4455_; lean_object* v___f_4456_; lean_object* v___x_4457_; lean_object* v___x_4458_; lean_object* v___x_4459_; lean_object* v___x_4460_; lean_object* v___x_4461_; lean_object* v___x_4462_; lean_object* v_toApplicative_4463_; lean_object* v_toBind_4464_; lean_object* v_toPure_4465_; lean_object* v___f_4466_; lean_object* v___f_4467_; lean_object* v___f_4468_; lean_object* v___f_4469_; lean_object* v___f_4470_; lean_object* v___f_4471_; lean_object* v___f_4472_; lean_object* v___f_4473_; lean_object* v___f_4474_; lean_object* v___f_4475_; lean_object* v___f_4476_; lean_object* v___f_4477_; lean_object* v___x_4478_; lean_object* v___x_4479_; lean_object* v___f_4480_; lean_object* v___f_4481_; lean_object* v___x_4482_; lean_object* v___x_4483_; lean_object* v___x_4484_; 
lean_inc_ref_n(v_inst_4446_, 9);
v___f_4453_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4453_, 0, v_inst_4446_);
v___f_4454_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4454_, 0, v_inst_4446_);
v___f_4455_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_4455_, 0, v_inst_4446_);
v___f_4456_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_4456_, 0, v_inst_4446_);
v___x_4457_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_4457_, 0, lean_box(0));
lean_closure_set(v___x_4457_, 1, lean_box(0));
lean_closure_set(v___x_4457_, 2, v_inst_4446_);
v___x_4458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4458_, 0, v___x_4457_);
lean_ctor_set(v___x_4458_, 1, v___f_4453_);
v___x_4459_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_4459_, 0, lean_box(0));
lean_closure_set(v___x_4459_, 1, lean_box(0));
lean_closure_set(v___x_4459_, 2, v_inst_4446_);
v___x_4460_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4460_, 0, v___x_4458_);
lean_ctor_set(v___x_4460_, 1, v___x_4459_);
lean_ctor_set(v___x_4460_, 2, v___f_4454_);
lean_ctor_set(v___x_4460_, 3, v___f_4455_);
lean_ctor_set(v___x_4460_, 4, v___f_4456_);
v___x_4461_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_4461_, 0, lean_box(0));
lean_closure_set(v___x_4461_, 1, lean_box(0));
lean_closure_set(v___x_4461_, 2, v_inst_4446_);
v___x_4462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4462_, 0, v___x_4460_);
lean_ctor_set(v___x_4462_, 1, v___x_4461_);
v_toApplicative_4463_ = lean_ctor_get(v_inst_4446_, 0);
v_toBind_4464_ = lean_ctor_get(v_inst_4446_, 1);
lean_inc_n(v_toBind_4464_, 4);
v_toPure_4465_ = lean_ctor_get(v_toApplicative_4463_, 1);
lean_inc_n(v_toPure_4465_, 3);
lean_inc(v_simpAtom_4449_);
lean_inc(v_inst_4448_);
lean_inc_n(v_inst_4447_, 2);
lean_inc_ref_n(v_e_4450_, 3);
v___f_4466_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__1___boxed), 9, 6);
lean_closure_set(v___f_4466_, 0, v_e_4450_);
lean_closure_set(v___f_4466_, 1, v_inst_4446_);
lean_closure_set(v___f_4466_, 2, v_inst_4447_);
lean_closure_set(v___f_4466_, 3, v_inst_4448_);
lean_closure_set(v___f_4466_, 4, v_simpAtom_4449_);
lean_closure_set(v___f_4466_, 5, v_toBind_4464_);
lean_inc_ref_n(v_a_4451_, 3);
lean_inc_ref(v___f_4466_);
v___f_4467_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_4467_, 0, v___f_4466_);
lean_closure_set(v___f_4467_, 1, v_a_4451_);
v___f_4468_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__10___boxed), 3, 2);
lean_closure_set(v___f_4468_, 0, v_e_4450_);
lean_closure_set(v___f_4468_, 1, v_inst_4446_);
v___f_4469_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__4___boxed), 15, 5);
lean_closure_set(v___f_4469_, 0, v_e_4450_);
lean_closure_set(v___f_4469_, 1, v_inst_4447_);
lean_closure_set(v___f_4469_, 2, v_toPure_4465_);
lean_closure_set(v___f_4469_, 3, v_toBind_4464_);
lean_closure_set(v___f_4469_, 4, v___f_4468_);
v___f_4470_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__0));
v___f_4471_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__1));
v___f_4472_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__2));
v___f_4473_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__3));
v___f_4474_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__4));
v___f_4475_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__5));
v___f_4476_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__6));
v___f_4477_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__7));
v___x_4478_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode));
v___x_4479_ = l_instInhabitedOfMonad___redArg(v___x_4462_, v___x_4478_);
v___f_4480_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4480_, 0, v___x_4479_);
lean_inc_ref_n(v___f_4467_, 7);
v___f_4481_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___boxed), 28, 27);
lean_closure_set(v___f_4481_, 0, v_e_4450_);
lean_closure_set(v___f_4481_, 1, v_inst_4446_);
lean_closure_set(v___f_4481_, 2, v_inst_4447_);
lean_closure_set(v___f_4481_, 3, v_toPure_4465_);
lean_closure_set(v___f_4481_, 4, v_toBind_4464_);
lean_closure_set(v___f_4481_, 5, v_inst_4448_);
lean_closure_set(v___f_4481_, 6, v_simpAtom_4449_);
lean_closure_set(v___f_4481_, 7, v_a_4451_);
lean_closure_set(v___f_4481_, 8, v___f_4480_);
lean_closure_set(v___f_4481_, 9, v___f_4469_);
lean_closure_set(v___f_4481_, 10, v___f_4467_);
lean_closure_set(v___f_4481_, 11, v___f_4466_);
lean_closure_set(v___f_4481_, 12, v___f_4467_);
lean_closure_set(v___f_4481_, 13, v___f_4477_);
lean_closure_set(v___f_4481_, 14, v___f_4476_);
lean_closure_set(v___f_4481_, 15, v___f_4467_);
lean_closure_set(v___f_4481_, 16, v___f_4475_);
lean_closure_set(v___f_4481_, 17, v___f_4474_);
lean_closure_set(v___f_4481_, 18, v___f_4467_);
lean_closure_set(v___f_4481_, 19, v___f_4467_);
lean_closure_set(v___f_4481_, 20, v___f_4473_);
lean_closure_set(v___f_4481_, 21, v___f_4472_);
lean_closure_set(v___f_4481_, 22, v___f_4467_);
lean_closure_set(v___f_4481_, 23, v___f_4471_);
lean_closure_set(v___f_4481_, 24, v___f_4470_);
lean_closure_set(v___f_4481_, 25, v___f_4467_);
lean_closure_set(v___f_4481_, 26, v___f_4467_);
v___x_4482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4482_, 0, v_a_4451_);
lean_ctor_set(v___x_4482_, 1, v_a_4452_);
v___x_4483_ = lean_apply_2(v_toPure_4465_, lean_box(0), v___x_4482_);
v___x_4484_ = lean_apply_4(v_toBind_4464_, lean_box(0), lean_box(0), v___x_4483_, v___f_4481_);
return v___x_4484_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__33(lean_object* v___f_4485_, lean_object* v_fn_4486_, lean_object* v_fn_4487_, lean_object* v_arg_4488_, lean_object* v_arg_4489_, lean_object* v___y_4490_, lean_object* v_inst_4491_, lean_object* v_inst_4492_, lean_object* v_inst_4493_, lean_object* v_toBind_4494_, lean_object* v_toPure_4495_, lean_object* v___x_4496_, lean_object* v_mk_4497_, lean_object* v_op_4498_, lean_object* v_e_4499_, lean_object* v_fn_4500_, lean_object* v_simpAtom_4501_, lean_object* v_____x_4502_){
_start:
{
lean_object* v_fst_4503_; lean_object* v_snd_4504_; lean_object* v___f_4505_; lean_object* v___x_4506_; lean_object* v___x_4507_; 
v_fst_4503_ = lean_ctor_get(v_____x_4502_, 0);
lean_inc(v_fst_4503_);
v_snd_4504_ = lean_ctor_get(v_____x_4502_, 1);
lean_inc(v_snd_4504_);
lean_dec_ref(v_____x_4502_);
lean_inc(v_toBind_4494_);
lean_inc(v_inst_4493_);
lean_inc(v_inst_4492_);
lean_inc_ref(v_inst_4491_);
lean_inc_ref(v___y_4490_);
lean_inc_ref(v_arg_4489_);
v___f_4505_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__32___boxed), 18, 17);
lean_closure_set(v___f_4505_, 0, v___f_4485_);
lean_closure_set(v___f_4505_, 1, v_fn_4486_);
lean_closure_set(v___f_4505_, 2, v_fn_4487_);
lean_closure_set(v___f_4505_, 3, v_arg_4488_);
lean_closure_set(v___f_4505_, 4, v_arg_4489_);
lean_closure_set(v___f_4505_, 5, v___y_4490_);
lean_closure_set(v___f_4505_, 6, v_inst_4491_);
lean_closure_set(v___f_4505_, 7, v_inst_4492_);
lean_closure_set(v___f_4505_, 8, v_inst_4493_);
lean_closure_set(v___f_4505_, 9, v_toBind_4494_);
lean_closure_set(v___f_4505_, 10, v_fst_4503_);
lean_closure_set(v___f_4505_, 11, v_toPure_4495_);
lean_closure_set(v___f_4505_, 12, v___x_4496_);
lean_closure_set(v___f_4505_, 13, v_mk_4497_);
lean_closure_set(v___f_4505_, 14, v_op_4498_);
lean_closure_set(v___f_4505_, 15, v_e_4499_);
lean_closure_set(v___f_4505_, 16, v_fn_4500_);
v___x_4506_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4491_, v_inst_4492_, v_inst_4493_, v_simpAtom_4501_, v_arg_4489_, v___y_4490_, v_snd_4504_);
v___x_4507_ = lean_apply_4(v_toBind_4494_, lean_box(0), lean_box(0), v___x_4506_, v___f_4505_);
return v___x_4507_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___boxed(lean_object* v_inst_4508_, lean_object* v_inst_4509_, lean_object* v_inst_4510_, lean_object* v_simpAtom_4511_, lean_object* v_e_4512_, lean_object* v_a_4513_, lean_object* v_a_4514_){
_start:
{
lean_object* v_res_4515_; 
v_res_4515_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4508_, v_inst_4509_, v_inst_4510_, v_simpAtom_4511_, v_e_4512_, v_a_4513_, v_a_4514_);
lean_dec_ref(v_a_4513_);
return v_res_4515_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit(lean_object* v_m_4516_, lean_object* v_inst_4517_, lean_object* v_inst_4518_, lean_object* v_inst_4519_, lean_object* v_simpAtom_4520_, lean_object* v_e_4521_, lean_object* v_a_4522_, lean_object* v_a_4523_){
_start:
{
lean_object* v___x_4524_; 
v___x_4524_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4517_, v_inst_4518_, v_inst_4519_, v_simpAtom_4520_, v_e_4521_, v_a_4522_, v_a_4523_);
return v___x_4524_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___boxed(lean_object* v_m_4525_, lean_object* v_inst_4526_, lean_object* v_inst_4527_, lean_object* v_inst_4528_, lean_object* v_simpAtom_4529_, lean_object* v_e_4530_, lean_object* v_a_4531_, lean_object* v_a_4532_){
_start:
{
lean_object* v_res_4533_; 
v_res_4533_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit(v_m_4525_, v_inst_4526_, v_inst_4527_, v_inst_4528_, v_simpAtom_4529_, v_e_4530_, v_a_4531_, v_a_4532_);
lean_dec_ref(v_a_4531_);
return v_res_4533_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__0(lean_object* v___y_4534_, lean_object* v___y_4535_, lean_object* v___y_4536_, lean_object* v___y_4537_){
_start:
{
lean_object* v___x_4539_; lean_object* v___x_4540_; 
v___x_4539_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4536_);
v___x_4540_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4540_, 0, v___x_4539_);
return v___x_4540_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__0___boxed(lean_object* v___y_4541_, lean_object* v___y_4542_, lean_object* v___y_4543_, lean_object* v___y_4544_, lean_object* v___y_4545_){
_start:
{
lean_object* v_res_4546_; 
v_res_4546_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__0(v___y_4541_, v___y_4542_, v___y_4543_, v___y_4544_);
lean_dec(v___y_4544_);
lean_dec_ref(v___y_4543_);
lean_dec(v___y_4542_);
lean_dec_ref(v___y_4541_);
return v_res_4546_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__1(lean_object* v_toPure_4547_, lean_object* v_____do__lift_4548_){
_start:
{
lean_object* v_fst_4549_; lean_object* v___x_4550_; 
v_fst_4549_ = lean_ctor_get(v_____do__lift_4548_, 0);
lean_inc(v_fst_4549_);
lean_dec_ref(v_____do__lift_4548_);
v___x_4550_ = lean_apply_2(v_toPure_4547_, lean_box(0), v_fst_4549_);
return v___x_4550_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__1(void){
_start:
{
lean_object* v___x_4553_; 
v___x_4553_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_4553_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__2(void){
_start:
{
lean_object* v___x_4554_; lean_object* v___x_4555_; 
v___x_4554_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__1, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__1);
v___x_4555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4555_, 0, v___x_4554_);
return v___x_4555_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2(lean_object* v___x_4556_, lean_object* v_x_4557_, lean_object* v_mod_4558_, lean_object* v_toBind_4559_, lean_object* v___f_4560_, lean_object* v_____do__lift_4561_){
_start:
{
lean_object* v___x_4562_; lean_object* v_maxTerms_4563_; lean_object* v___x_4564_; lean_object* v___x_4565_; lean_object* v___x_4566_; lean_object* v___x_4567_; lean_object* v___x_4568_; lean_object* v___x_4569_; 
v___x_4562_ = l_Lean_Meta_Sym_Arith_sym_arith_maxTerms;
v_maxTerms_4563_ = l_Lean_Option_get___redArg(v___x_4556_, v_____do__lift_4561_, v___x_4562_);
v___x_4564_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__0));
v___x_4565_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__2, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__2);
v___x_4566_ = lean_box(0);
v___x_4567_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4567_, 0, v___x_4564_);
lean_ctor_set(v___x_4567_, 1, v___x_4565_);
lean_ctor_set(v___x_4567_, 2, v___x_4566_);
lean_ctor_set(v___x_4567_, 3, v_maxTerms_4563_);
v___x_4568_ = lean_apply_2(v_x_4557_, v_mod_4558_, v___x_4567_);
v___x_4569_ = lean_apply_4(v_toBind_4559_, lean_box(0), lean_box(0), v___x_4568_, v___f_4560_);
return v___x_4569_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___boxed(lean_object* v___x_4570_, lean_object* v_x_4571_, lean_object* v_mod_4572_, lean_object* v_toBind_4573_, lean_object* v___f_4574_, lean_object* v_____do__lift_4575_){
_start:
{
lean_object* v_res_4576_; 
v_res_4576_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2(v___x_4570_, v_x_4571_, v_mod_4572_, v_toBind_4573_, v___f_4574_, v_____do__lift_4575_);
lean_dec_ref(v_____do__lift_4575_);
return v_res_4576_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg(lean_object* v_inst_4578_, lean_object* v_inst_4579_, lean_object* v_mod_4580_, lean_object* v_x_4581_){
_start:
{
lean_object* v___x_4582_; lean_object* v_toApplicative_4583_; lean_object* v_toBind_4584_; lean_object* v_toPure_4585_; lean_object* v___f_4586_; lean_object* v___x_4587_; lean_object* v___f_4588_; lean_object* v___f_4589_; lean_object* v___x_4590_; 
v___x_4582_ = l_Lean_KVMap_instValueNat;
v_toApplicative_4583_ = lean_ctor_get(v_inst_4578_, 0);
lean_inc_ref(v_toApplicative_4583_);
v_toBind_4584_ = lean_ctor_get(v_inst_4578_, 1);
lean_inc_n(v_toBind_4584_, 2);
lean_dec_ref(v_inst_4578_);
v_toPure_4585_ = lean_ctor_get(v_toApplicative_4583_, 1);
lean_inc(v_toPure_4585_);
lean_dec_ref(v_toApplicative_4583_);
v___f_4586_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___closed__0));
v___x_4587_ = lean_apply_2(v_inst_4579_, lean_box(0), v___f_4586_);
v___f_4588_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4588_, 0, v_toPure_4585_);
v___f_4589_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___boxed), 6, 5);
lean_closure_set(v___f_4589_, 0, v___x_4582_);
lean_closure_set(v___f_4589_, 1, v_x_4581_);
lean_closure_set(v___f_4589_, 2, v_mod_4580_);
lean_closure_set(v___f_4589_, 3, v_toBind_4584_);
lean_closure_set(v___f_4589_, 4, v___f_4588_);
v___x_4590_ = lean_apply_4(v_toBind_4584_, lean_box(0), lean_box(0), v___x_4587_, v___f_4589_);
return v___x_4590_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit(lean_object* v_m_4591_, lean_object* v_00_u03b1_4592_, lean_object* v_inst_4593_, lean_object* v_inst_4594_, lean_object* v_mod_4595_, lean_object* v_x_4596_){
_start:
{
lean_object* v___x_4597_; 
v___x_4597_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg(v_inst_4593_, v_inst_4594_, v_mod_4595_, v_x_4596_);
return v___x_4597_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f(lean_object* v_e_4598_, lean_object* v_a_4599_, lean_object* v_a_4600_, lean_object* v_a_4601_, lean_object* v_a_4602_, lean_object* v_a_4603_, lean_object* v_a_4604_){
_start:
{
lean_object* v___x_4609_; lean_object* v_val_4611_; lean_object* v___y_4612_; lean_object* v___y_4613_; lean_object* v___y_4614_; lean_object* v___y_4615_; lean_object* v___y_4616_; lean_object* v___y_4617_; lean_object* v_00_u03b1_4664_; lean_object* v_00_u03b2_4665_; lean_object* v_00_u03b3_4666_; lean_object* v___y_4667_; lean_object* v___y_4668_; lean_object* v___y_4669_; lean_object* v___y_4670_; lean_object* v___y_4671_; lean_object* v___y_4672_; lean_object* v___x_4675_; 
v___x_4609_ = l_Lean_Meta_Sym_Arith_instInhabitedModule_default;
v___x_4675_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_4598_, v_a_4602_);
if (lean_ptr_tag(v___x_4675_) == 0)
{
lean_object* v_a_4676_; lean_object* v___x_4677_; uint8_t v___x_4678_; 
v_a_4676_ = lean_ctor_get(v___x_4675_, 0);
lean_inc(v_a_4676_);
lean_dec_ref_known(v___x_4675_, 1);
v___x_4677_ = l_Lean_Expr_cleanupAnnotations(v_a_4676_);
lean_dec(v_a_4676_);
v___x_4678_ = l_Lean_Expr_isApp(v___x_4677_);
if (v___x_4678_ == 0)
{
lean_dec_ref(v___x_4677_);
goto v___jp_4606_;
}
else
{
lean_object* v___x_4679_; uint8_t v___x_4680_; 
v___x_4679_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4677_);
lean_dec_ref(v___x_4677_);
v___x_4680_ = l_Lean_Expr_isApp(v___x_4679_);
if (v___x_4680_ == 0)
{
lean_dec_ref(v___x_4679_);
goto v___jp_4606_;
}
else
{
lean_object* v___x_4681_; uint8_t v___x_4682_; 
v___x_4681_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4679_);
lean_dec_ref(v___x_4679_);
v___x_4682_ = l_Lean_Expr_isApp(v___x_4681_);
if (v___x_4682_ == 0)
{
lean_dec_ref(v___x_4681_);
goto v___jp_4606_;
}
else
{
lean_object* v___x_4683_; lean_object* v___x_4684_; uint8_t v___x_4685_; 
v___x_4683_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4681_);
v___x_4684_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_4685_ = l_Lean_Expr_isConstOf(v___x_4683_, v___x_4684_);
if (v___x_4685_ == 0)
{
uint8_t v___x_4686_; 
lean_dec_ref(v___x_4681_);
v___x_4686_ = l_Lean_Expr_isApp(v___x_4683_);
if (v___x_4686_ == 0)
{
lean_dec_ref(v___x_4683_);
goto v___jp_4606_;
}
else
{
lean_object* v___x_4687_; uint8_t v___x_4688_; 
v___x_4687_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4683_);
v___x_4688_ = l_Lean_Expr_isApp(v___x_4687_);
if (v___x_4688_ == 0)
{
lean_dec_ref(v___x_4687_);
lean_dec_ref(v___x_4683_);
goto v___jp_4606_;
}
else
{
lean_object* v___x_4689_; uint8_t v___x_4690_; 
v___x_4689_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4687_);
v___x_4690_ = l_Lean_Expr_isApp(v___x_4689_);
if (v___x_4690_ == 0)
{
lean_dec_ref(v___x_4689_);
lean_dec_ref(v___x_4687_);
lean_dec_ref(v___x_4683_);
goto v___jp_4606_;
}
else
{
lean_object* v_arg_4691_; lean_object* v_arg_4692_; lean_object* v_arg_4697_; lean_object* v___x_4698_; lean_object* v___x_4699_; uint8_t v___x_4700_; 
v_arg_4691_ = lean_ctor_get(v___x_4683_, 1);
lean_inc_ref(v_arg_4691_);
lean_dec_ref(v___x_4683_);
v_arg_4692_ = lean_ctor_get(v___x_4687_, 1);
lean_inc_ref(v_arg_4692_);
lean_dec_ref(v___x_4687_);
v_arg_4697_ = lean_ctor_get(v___x_4689_, 1);
lean_inc_ref(v_arg_4697_);
v___x_4698_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4689_);
lean_dec_ref(v___x_4689_);
v___x_4699_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6));
v___x_4700_ = l_Lean_Expr_isConstOf(v___x_4698_, v___x_4699_);
if (v___x_4700_ == 0)
{
lean_object* v___x_4701_; uint8_t v___x_4702_; 
v___x_4701_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6));
v___x_4702_ = l_Lean_Expr_isConstOf(v___x_4698_, v___x_4701_);
if (v___x_4702_ == 0)
{
lean_object* v___x_4703_; uint8_t v___x_4704_; 
v___x_4703_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31));
v___x_4704_ = l_Lean_Expr_isConstOf(v___x_4698_, v___x_4703_);
lean_dec_ref(v___x_4698_);
if (v___x_4704_ == 0)
{
lean_dec_ref(v_arg_4697_);
lean_dec_ref(v_arg_4692_);
lean_dec_ref(v_arg_4691_);
goto v___jp_4606_;
}
else
{
v_00_u03b1_4664_ = v_arg_4697_;
v_00_u03b2_4665_ = v_arg_4692_;
v_00_u03b3_4666_ = v_arg_4691_;
v___y_4667_ = v_a_4599_;
v___y_4668_ = v_a_4600_;
v___y_4669_ = v_a_4601_;
v___y_4670_ = v_a_4602_;
v___y_4671_ = v_a_4603_;
v___y_4672_ = v_a_4604_;
goto v___jp_4663_;
}
}
else
{
lean_dec_ref(v___x_4698_);
v_00_u03b1_4664_ = v_arg_4697_;
v_00_u03b2_4665_ = v_arg_4692_;
v_00_u03b3_4666_ = v_arg_4691_;
v___y_4667_ = v_a_4599_;
v___y_4668_ = v_a_4600_;
v___y_4669_ = v_a_4601_;
v___y_4670_ = v_a_4602_;
v___y_4671_ = v_a_4603_;
v___y_4672_ = v_a_4604_;
goto v___jp_4663_;
}
}
else
{
lean_object* v___x_4705_; uint8_t v___x_4706_; 
lean_dec_ref(v___x_4698_);
v___x_4705_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_4706_ = l_Lean_Expr_isConstOf(v_arg_4697_, v___x_4705_);
if (v___x_4706_ == 0)
{
lean_object* v___x_4707_; uint8_t v___x_4708_; 
v___x_4707_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5));
v___x_4708_ = l_Lean_Expr_isConstOf(v_arg_4697_, v___x_4707_);
lean_dec_ref(v_arg_4697_);
if (v___x_4708_ == 0)
{
lean_dec_ref(v_arg_4692_);
lean_dec_ref(v_arg_4691_);
goto v___jp_4606_;
}
else
{
goto v___jp_4693_;
}
}
else
{
lean_dec_ref(v_arg_4697_);
goto v___jp_4693_;
}
}
v___jp_4693_:
{
size_t v___x_4694_; size_t v___x_4695_; uint8_t v___x_4696_; 
v___x_4694_ = lean_ptr_addr(v_arg_4692_);
v___x_4695_ = lean_ptr_addr(v_arg_4691_);
lean_dec_ref(v_arg_4691_);
v___x_4696_ = lean_usize_dec_eq(v___x_4694_, v___x_4695_);
if (v___x_4696_ == 0)
{
lean_dec_ref(v_arg_4692_);
goto v___jp_4606_;
}
else
{
v_val_4611_ = v_arg_4692_;
v___y_4612_ = v_a_4599_;
v___y_4613_ = v_a_4600_;
v___y_4614_ = v_a_4601_;
v___y_4615_ = v_a_4602_;
v___y_4616_ = v_a_4603_;
v___y_4617_ = v_a_4604_;
goto v___jp_4610_;
}
}
}
}
}
}
else
{
lean_object* v_arg_4709_; 
lean_dec_ref(v___x_4683_);
v_arg_4709_ = lean_ctor_get(v___x_4681_, 1);
lean_inc_ref(v_arg_4709_);
lean_dec_ref(v___x_4681_);
v_val_4611_ = v_arg_4709_;
v___y_4612_ = v_a_4599_;
v___y_4613_ = v_a_4600_;
v___y_4614_ = v_a_4601_;
v___y_4615_ = v_a_4602_;
v___y_4616_ = v_a_4603_;
v___y_4617_ = v_a_4604_;
goto v___jp_4610_;
}
}
}
}
}
else
{
lean_object* v_a_4710_; lean_object* v___x_4712_; uint8_t v_isShared_4713_; uint8_t v_isSharedCheck_4717_; 
v_a_4710_ = lean_ctor_get(v___x_4675_, 0);
v_isSharedCheck_4717_ = !lean_is_exclusive(v___x_4675_);
if (v_isSharedCheck_4717_ == 0)
{
v___x_4712_ = v___x_4675_;
v_isShared_4713_ = v_isSharedCheck_4717_;
goto v_resetjp_4711_;
}
else
{
lean_inc(v_a_4710_);
lean_dec(v___x_4675_);
v___x_4712_ = lean_box(0);
v_isShared_4713_ = v_isSharedCheck_4717_;
goto v_resetjp_4711_;
}
v_resetjp_4711_:
{
lean_object* v___x_4715_; 
if (v_isShared_4713_ == 0)
{
v___x_4715_ = v___x_4712_;
goto v_reusejp_4714_;
}
else
{
lean_object* v_reuseFailAlloc_4716_; 
v_reuseFailAlloc_4716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4716_, 0, v_a_4710_);
v___x_4715_ = v_reuseFailAlloc_4716_;
goto v_reusejp_4714_;
}
v_reusejp_4714_:
{
return v___x_4715_;
}
}
}
v___jp_4606_:
{
lean_object* v___x_4607_; lean_object* v___x_4608_; 
v___x_4607_ = lean_box(0);
v___x_4608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4608_, 0, v___x_4607_);
return v___x_4608_;
}
v___jp_4610_:
{
lean_object* v___x_4618_; 
v___x_4618_ = l_Lean_Meta_Sym_Arith_classifyModule_x3f(v_val_4611_, v___y_4612_, v___y_4613_, v___y_4614_, v___y_4615_, v___y_4616_, v___y_4617_);
if (lean_ptr_tag(v___x_4618_) == 0)
{
lean_object* v_a_4619_; lean_object* v___x_4621_; uint8_t v_isShared_4622_; uint8_t v_isSharedCheck_4654_; 
v_a_4619_ = lean_ctor_get(v___x_4618_, 0);
v_isSharedCheck_4654_ = !lean_is_exclusive(v___x_4618_);
if (v_isSharedCheck_4654_ == 0)
{
v___x_4621_ = v___x_4618_;
v_isShared_4622_ = v_isSharedCheck_4654_;
goto v_resetjp_4620_;
}
else
{
lean_inc(v_a_4619_);
lean_dec(v___x_4618_);
v___x_4621_ = lean_box(0);
v_isShared_4622_ = v_isSharedCheck_4654_;
goto v_resetjp_4620_;
}
v_resetjp_4620_:
{
if (lean_obj_tag(v_a_4619_) == 1)
{
lean_object* v_val_4623_; lean_object* v___x_4625_; uint8_t v_isShared_4626_; uint8_t v_isSharedCheck_4649_; 
lean_del_object(v___x_4621_);
v_val_4623_ = lean_ctor_get(v_a_4619_, 0);
v_isSharedCheck_4649_ = !lean_is_exclusive(v_a_4619_);
if (v_isSharedCheck_4649_ == 0)
{
v___x_4625_ = v_a_4619_;
v_isShared_4626_ = v_isSharedCheck_4649_;
goto v_resetjp_4624_;
}
else
{
lean_inc(v_val_4623_);
lean_dec(v_a_4619_);
v___x_4625_ = lean_box(0);
v_isShared_4626_ = v_isSharedCheck_4649_;
goto v_resetjp_4624_;
}
v_resetjp_4624_:
{
lean_object* v___x_4627_; 
v___x_4627_ = l_Lean_Meta_Sym_Arith_getArithState___redArg(v___y_4613_, v___y_4616_);
if (lean_ptr_tag(v___x_4627_) == 0)
{
lean_object* v_a_4628_; lean_object* v___x_4630_; uint8_t v_isShared_4631_; uint8_t v_isSharedCheck_4640_; 
v_a_4628_ = lean_ctor_get(v___x_4627_, 0);
v_isSharedCheck_4640_ = !lean_is_exclusive(v___x_4627_);
if (v_isSharedCheck_4640_ == 0)
{
v___x_4630_ = v___x_4627_;
v_isShared_4631_ = v_isSharedCheck_4640_;
goto v_resetjp_4629_;
}
else
{
lean_inc(v_a_4628_);
lean_dec(v___x_4627_);
v___x_4630_ = lean_box(0);
v_isShared_4631_ = v_isSharedCheck_4640_;
goto v_resetjp_4629_;
}
v_resetjp_4629_:
{
lean_object* v_modules_4632_; lean_object* v___x_4633_; lean_object* v___x_4635_; 
v_modules_4632_ = lean_ctor_get(v_a_4628_, 8);
lean_inc_ref(v_modules_4632_);
lean_dec(v_a_4628_);
v___x_4633_ = lean_array_get(v___x_4609_, v_modules_4632_, v_val_4623_);
lean_dec(v_val_4623_);
lean_dec_ref(v_modules_4632_);
if (v_isShared_4626_ == 0)
{
lean_ctor_set(v___x_4625_, 0, v___x_4633_);
v___x_4635_ = v___x_4625_;
goto v_reusejp_4634_;
}
else
{
lean_object* v_reuseFailAlloc_4639_; 
v_reuseFailAlloc_4639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4639_, 0, v___x_4633_);
v___x_4635_ = v_reuseFailAlloc_4639_;
goto v_reusejp_4634_;
}
v_reusejp_4634_:
{
lean_object* v___x_4637_; 
if (v_isShared_4631_ == 0)
{
lean_ctor_set(v___x_4630_, 0, v___x_4635_);
v___x_4637_ = v___x_4630_;
goto v_reusejp_4636_;
}
else
{
lean_object* v_reuseFailAlloc_4638_; 
v_reuseFailAlloc_4638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4638_, 0, v___x_4635_);
v___x_4637_ = v_reuseFailAlloc_4638_;
goto v_reusejp_4636_;
}
v_reusejp_4636_:
{
return v___x_4637_;
}
}
}
}
else
{
lean_object* v_a_4641_; lean_object* v___x_4643_; uint8_t v_isShared_4644_; uint8_t v_isSharedCheck_4648_; 
lean_del_object(v___x_4625_);
lean_dec(v_val_4623_);
v_a_4641_ = lean_ctor_get(v___x_4627_, 0);
v_isSharedCheck_4648_ = !lean_is_exclusive(v___x_4627_);
if (v_isSharedCheck_4648_ == 0)
{
v___x_4643_ = v___x_4627_;
v_isShared_4644_ = v_isSharedCheck_4648_;
goto v_resetjp_4642_;
}
else
{
lean_inc(v_a_4641_);
lean_dec(v___x_4627_);
v___x_4643_ = lean_box(0);
v_isShared_4644_ = v_isSharedCheck_4648_;
goto v_resetjp_4642_;
}
v_resetjp_4642_:
{
lean_object* v___x_4646_; 
if (v_isShared_4644_ == 0)
{
v___x_4646_ = v___x_4643_;
goto v_reusejp_4645_;
}
else
{
lean_object* v_reuseFailAlloc_4647_; 
v_reuseFailAlloc_4647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4647_, 0, v_a_4641_);
v___x_4646_ = v_reuseFailAlloc_4647_;
goto v_reusejp_4645_;
}
v_reusejp_4645_:
{
return v___x_4646_;
}
}
}
}
}
else
{
lean_object* v___x_4650_; lean_object* v___x_4652_; 
lean_dec(v_a_4619_);
v___x_4650_ = lean_box(0);
if (v_isShared_4622_ == 0)
{
lean_ctor_set(v___x_4621_, 0, v___x_4650_);
v___x_4652_ = v___x_4621_;
goto v_reusejp_4651_;
}
else
{
lean_object* v_reuseFailAlloc_4653_; 
v_reuseFailAlloc_4653_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4653_, 0, v___x_4650_);
v___x_4652_ = v_reuseFailAlloc_4653_;
goto v_reusejp_4651_;
}
v_reusejp_4651_:
{
return v___x_4652_;
}
}
}
}
else
{
lean_object* v_a_4655_; lean_object* v___x_4657_; uint8_t v_isShared_4658_; uint8_t v_isSharedCheck_4662_; 
v_a_4655_ = lean_ctor_get(v___x_4618_, 0);
v_isSharedCheck_4662_ = !lean_is_exclusive(v___x_4618_);
if (v_isSharedCheck_4662_ == 0)
{
v___x_4657_ = v___x_4618_;
v_isShared_4658_ = v_isSharedCheck_4662_;
goto v_resetjp_4656_;
}
else
{
lean_inc(v_a_4655_);
lean_dec(v___x_4618_);
v___x_4657_ = lean_box(0);
v_isShared_4658_ = v_isSharedCheck_4662_;
goto v_resetjp_4656_;
}
v_resetjp_4656_:
{
lean_object* v___x_4660_; 
if (v_isShared_4658_ == 0)
{
v___x_4660_ = v___x_4657_;
goto v_reusejp_4659_;
}
else
{
lean_object* v_reuseFailAlloc_4661_; 
v_reuseFailAlloc_4661_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4661_, 0, v_a_4655_);
v___x_4660_ = v_reuseFailAlloc_4661_;
goto v_reusejp_4659_;
}
v_reusejp_4659_:
{
return v___x_4660_;
}
}
}
}
v___jp_4663_:
{
lean_object* v___x_4673_; 
v___x_4673_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_00_u03b1_4664_, v_00_u03b2_4665_, v_00_u03b3_4666_);
lean_dec_ref(v_00_u03b3_4666_);
lean_dec_ref(v_00_u03b2_4665_);
if (lean_obj_tag(v___x_4673_) == 1)
{
lean_object* v_val_4674_; 
v_val_4674_ = lean_ctor_get(v___x_4673_, 0);
lean_inc(v_val_4674_);
lean_dec_ref_known(v___x_4673_, 1);
v_val_4611_ = v_val_4674_;
v___y_4612_ = v___y_4667_;
v___y_4613_ = v___y_4668_;
v___y_4614_ = v___y_4669_;
v___y_4615_ = v___y_4670_;
v___y_4616_ = v___y_4671_;
v___y_4617_ = v___y_4672_;
goto v___jp_4610_;
}
else
{
lean_dec(v___x_4673_);
goto v___jp_4606_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f___boxed(lean_object* v_e_4718_, lean_object* v_a_4719_, lean_object* v_a_4720_, lean_object* v_a_4721_, lean_object* v_a_4722_, lean_object* v_a_4723_, lean_object* v_a_4724_, lean_object* v_a_4725_){
_start:
{
lean_object* v_res_4726_; 
v_res_4726_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f(v_e_4718_, v_a_4719_, v_a_4720_, v_a_4721_, v_a_4722_, v_a_4723_, v_a_4724_);
lean_dec(v_a_4724_);
lean_dec_ref(v_a_4723_);
lean_dec(v_a_4722_);
lean_dec_ref(v_a_4721_);
lean_dec(v_a_4720_);
lean_dec_ref(v_a_4719_);
return v_res_4726_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__0(lean_object* v_inst_4727_, lean_object* v_inst_4728_, lean_object* v_inst_4729_, lean_object* v_e_4730_, lean_object* v_n_4731_, lean_object* v___y_4732_, lean_object* v___y_4733_){
_start:
{
lean_object* v___x_4734_; 
v___x_4734_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_4727_, v_inst_4728_, v_inst_4729_, v_e_4730_, v_n_4731_, v___y_4732_, v___y_4733_);
return v___x_4734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__0___boxed(lean_object* v_inst_4735_, lean_object* v_inst_4736_, lean_object* v_inst_4737_, lean_object* v_e_4738_, lean_object* v_n_4739_, lean_object* v___y_4740_, lean_object* v___y_4741_){
_start:
{
lean_object* v_res_4742_; 
v_res_4742_ = l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__0(v_inst_4735_, v_inst_4736_, v_inst_4737_, v_e_4738_, v_n_4739_, v___y_4740_, v___y_4741_);
lean_dec_ref(v___y_4740_);
return v_res_4742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__1(lean_object* v_inst_4743_, lean_object* v_inst_4744_, lean_object* v_inst_4745_, lean_object* v_simpAtom_4746_, lean_object* v_e_4747_, lean_object* v___x_4748_, lean_object* v___f_4749_, lean_object* v_toPure_4750_, lean_object* v_____x_4751_){
_start:
{
if (lean_obj_tag(v_____x_4751_) == 1)
{
lean_object* v_val_4752_; lean_object* v___x_4753_; lean_object* v___x_4754_; lean_object* v___x_4755_; 
lean_dec(v_toPure_4750_);
v_val_4752_ = lean_ctor_get(v_____x_4751_, 0);
lean_inc(v_val_4752_);
lean_dec_ref_known(v_____x_4751_, 1);
lean_inc(v_inst_4745_);
lean_inc_ref(v_inst_4743_);
v___x_4753_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___boxed), 8, 6);
lean_closure_set(v___x_4753_, 0, lean_box(0));
lean_closure_set(v___x_4753_, 1, v_inst_4743_);
lean_closure_set(v___x_4753_, 2, v_inst_4744_);
lean_closure_set(v___x_4753_, 3, v_inst_4745_);
lean_closure_set(v___x_4753_, 4, v_simpAtom_4746_);
lean_closure_set(v___x_4753_, 5, v_e_4747_);
v___x_4754_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_4754_, 0, lean_box(0));
lean_closure_set(v___x_4754_, 1, lean_box(0));
lean_closure_set(v___x_4754_, 2, v___x_4748_);
lean_closure_set(v___x_4754_, 3, lean_box(0));
lean_closure_set(v___x_4754_, 4, lean_box(0));
lean_closure_set(v___x_4754_, 5, v___x_4753_);
lean_closure_set(v___x_4754_, 6, v___f_4749_);
v___x_4755_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg(v_inst_4743_, v_inst_4745_, v_val_4752_, v___x_4754_);
return v___x_4755_;
}
else
{
lean_object* v___x_4756_; lean_object* v___x_4757_; 
lean_dec(v_____x_4751_);
lean_dec(v___f_4749_);
lean_dec_ref(v___x_4748_);
lean_dec_ref(v_e_4747_);
lean_dec(v_simpAtom_4746_);
lean_dec(v_inst_4745_);
lean_dec(v_inst_4744_);
lean_dec_ref(v_inst_4743_);
v___x_4756_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__0));
v___x_4757_ = lean_apply_2(v_toPure_4750_, lean_box(0), v___x_4756_);
return v___x_4757_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg(lean_object* v_inst_4758_, lean_object* v_inst_4759_, lean_object* v_inst_4760_, lean_object* v_e_4761_, lean_object* v_simpAtom_4762_){
_start:
{
lean_object* v_toApplicative_4763_; lean_object* v_toBind_4764_; lean_object* v___f_4765_; lean_object* v___f_4766_; lean_object* v___f_4767_; lean_object* v___f_4768_; lean_object* v___x_4769_; lean_object* v___x_4770_; lean_object* v___x_4771_; lean_object* v___x_4772_; lean_object* v___x_4773_; lean_object* v___x_4774_; lean_object* v_toPure_4775_; lean_object* v___f_4776_; lean_object* v___x_4777_; lean_object* v___x_4778_; lean_object* v___f_4779_; lean_object* v___x_4780_; 
v_toApplicative_4763_ = lean_ctor_get(v_inst_4758_, 0);
v_toBind_4764_ = lean_ctor_get(v_inst_4758_, 1);
lean_inc(v_toBind_4764_);
lean_inc_ref_n(v_inst_4758_, 8);
v___f_4765_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4765_, 0, v_inst_4758_);
v___f_4766_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4766_, 0, v_inst_4758_);
v___f_4767_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_4767_, 0, v_inst_4758_);
v___f_4768_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_4768_, 0, v_inst_4758_);
v___x_4769_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_4769_, 0, lean_box(0));
lean_closure_set(v___x_4769_, 1, lean_box(0));
lean_closure_set(v___x_4769_, 2, v_inst_4758_);
v___x_4770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4770_, 0, v___x_4769_);
lean_ctor_set(v___x_4770_, 1, v___f_4765_);
v___x_4771_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_4771_, 0, lean_box(0));
lean_closure_set(v___x_4771_, 1, lean_box(0));
lean_closure_set(v___x_4771_, 2, v_inst_4758_);
v___x_4772_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4772_, 0, v___x_4770_);
lean_ctor_set(v___x_4772_, 1, v___x_4771_);
lean_ctor_set(v___x_4772_, 2, v___f_4766_);
lean_ctor_set(v___x_4772_, 3, v___f_4767_);
lean_ctor_set(v___x_4772_, 4, v___f_4768_);
v___x_4773_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_4773_, 0, lean_box(0));
lean_closure_set(v___x_4773_, 1, lean_box(0));
lean_closure_set(v___x_4773_, 2, v_inst_4758_);
v___x_4774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4774_, 0, v___x_4772_);
lean_ctor_set(v___x_4774_, 1, v___x_4773_);
v_toPure_4775_ = lean_ctor_get(v_toApplicative_4763_, 1);
lean_inc(v_toPure_4775_);
lean_inc_ref_n(v_e_4761_, 2);
lean_inc(v_inst_4760_);
lean_inc_n(v_inst_4759_, 2);
v___f_4776_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__0___boxed), 7, 4);
lean_closure_set(v___f_4776_, 0, v_inst_4758_);
lean_closure_set(v___f_4776_, 1, v_inst_4759_);
lean_closure_set(v___f_4776_, 2, v_inst_4760_);
lean_closure_set(v___f_4776_, 3, v_e_4761_);
v___x_4777_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f___boxed), 8, 1);
lean_closure_set(v___x_4777_, 0, v_e_4761_);
v___x_4778_ = lean_apply_2(v_inst_4759_, lean_box(0), v___x_4777_);
v___f_4779_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__1), 9, 8);
lean_closure_set(v___f_4779_, 0, v_inst_4758_);
lean_closure_set(v___f_4779_, 1, v_inst_4759_);
lean_closure_set(v___f_4779_, 2, v_inst_4760_);
lean_closure_set(v___f_4779_, 3, v_simpAtom_4762_);
lean_closure_set(v___f_4779_, 4, v_e_4761_);
lean_closure_set(v___f_4779_, 5, v___x_4774_);
lean_closure_set(v___f_4779_, 6, v___f_4776_);
lean_closure_set(v___f_4779_, 7, v_toPure_4775_);
v___x_4780_ = lean_apply_4(v_toBind_4764_, lean_box(0), lean_box(0), v___x_4778_, v___f_4779_);
return v___x_4780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f(lean_object* v_m_4781_, lean_object* v_inst_4782_, lean_object* v_inst_4783_, lean_object* v_inst_4784_, lean_object* v_e_4785_, lean_object* v_simpAtom_4786_){
_start:
{
lean_object* v___x_4787_; 
v___x_4787_ = l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg(v_inst_4782_, v_inst_4783_, v_inst_4784_, v_e_4785_, v_simpAtom_4786_);
return v___x_4787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__0(lean_object* v_e_4788_, lean_object* v_toPure_4789_, lean_object* v_h_4790_, lean_object* v___y_4791_, lean_object* v___y_4792_){
_start:
{
lean_object* v___x_4793_; lean_object* v___x_4794_; lean_object* v___x_4795_; lean_object* v___x_4796_; 
v___x_4793_ = l_Lean_Meta_mkExpectedPropHint(v_h_4790_, v_e_4788_);
v___x_4794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4794_, 0, v___x_4793_);
v___x_4795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4795_, 0, v___x_4794_);
lean_ctor_set(v___x_4795_, 1, v___y_4792_);
v___x_4796_ = lean_apply_2(v_toPure_4789_, lean_box(0), v___x_4795_);
return v___x_4796_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__0___boxed(lean_object* v_e_4797_, lean_object* v_toPure_4798_, lean_object* v_h_4799_, lean_object* v___y_4800_, lean_object* v___y_4801_){
_start:
{
lean_object* v_res_4802_; 
v_res_4802_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__0(v_e_4797_, v_toPure_4798_, v_h_4799_, v___y_4800_, v___y_4801_);
lean_dec_ref(v___y_4800_);
return v_res_4802_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2(lean_object* v___f_4803_, lean_object* v___y_4804_, lean_object* v_____x_4805_){
_start:
{
lean_object* v_fst_4806_; lean_object* v_snd_4807_; lean_object* v___x_4808_; 
v_fst_4806_ = lean_ctor_get(v_____x_4805_, 0);
lean_inc(v_fst_4806_);
v_snd_4807_ = lean_ctor_get(v_____x_4805_, 1);
lean_inc(v_snd_4807_);
lean_dec_ref(v_____x_4805_);
lean_inc_ref(v___y_4804_);
v___x_4808_ = lean_apply_3(v___f_4803_, v_fst_4806_, v___y_4804_, v_snd_4807_);
return v___x_4808_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2___boxed(lean_object* v___f_4809_, lean_object* v___y_4810_, lean_object* v_____x_4811_){
_start:
{
lean_object* v_res_4812_; 
v_res_4812_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2(v___f_4809_, v___y_4810_, v_____x_4811_);
lean_dec_ref(v___y_4810_);
return v_res_4812_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__1(lean_object* v___y_4813_, lean_object* v_toPure_4814_, lean_object* v_a_4815_){
_start:
{
lean_object* v___x_4816_; lean_object* v___x_4817_; 
v___x_4816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4816_, 0, v_a_4815_);
lean_ctor_set(v___x_4816_, 1, v___y_4813_);
v___x_4817_ = lean_apply_2(v_toPure_4814_, lean_box(0), v___x_4816_);
return v___x_4817_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4(lean_object* v_r_4819_, lean_object* v___f_4820_, lean_object* v_toPure_4821_, lean_object* v_toBind_4822_, lean_object* v_mod_4823_, lean_object* v___x_4824_, lean_object* v_arg_4825_, lean_object* v_arg_4826_, lean_object* v___x_4827_, lean_object* v_arg_4828_, lean_object* v_inst_4829_, lean_object* v_h_4830_, lean_object* v___y_4831_, lean_object* v___y_4832_){
_start:
{
if (lean_ptr_tag(v_r_4819_) == 0)
{
lean_object* v___f_4833_; lean_object* v___x_4834_; lean_object* v___x_4835_; lean_object* v___x_4836_; 
lean_dec_ref_known(v_r_4819_, 0);
lean_dec(v_inst_4829_);
lean_dec_ref(v_arg_4828_);
lean_dec_ref(v___x_4827_);
lean_dec_ref(v_arg_4826_);
lean_dec_ref(v_arg_4825_);
lean_dec_ref(v___x_4824_);
lean_dec_ref(v_mod_4823_);
lean_inc_ref(v___y_4831_);
v___f_4833_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_4833_, 0, v___f_4820_);
lean_closure_set(v___f_4833_, 1, v___y_4831_);
v___x_4834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4834_, 0, v_h_4830_);
lean_ctor_set(v___x_4834_, 1, v___y_4832_);
v___x_4835_ = lean_apply_2(v_toPure_4821_, lean_box(0), v___x_4834_);
v___x_4836_ = lean_apply_4(v_toBind_4822_, lean_box(0), lean_box(0), v___x_4835_, v___f_4833_);
return v___x_4836_;
}
else
{
lean_object* v_proof_4837_; lean_object* v_u_4838_; lean_object* v___f_4839_; lean_object* v___f_4840_; lean_object* v___x_4841_; lean_object* v___x_4842_; lean_object* v___x_4843_; lean_object* v___x_4844_; lean_object* v___x_4845_; lean_object* v___x_4846_; lean_object* v___x_4847_; lean_object* v___x_4848_; lean_object* v___x_4849_; lean_object* v___x_4850_; lean_object* v___x_4851_; 
v_proof_4837_ = lean_ctor_get(v_r_4819_, 1);
lean_inc_ref(v_proof_4837_);
lean_dec_ref_known(v_r_4819_, 2);
v_u_4838_ = lean_ctor_get(v_mod_4823_, 2);
lean_inc(v_u_4838_);
lean_dec_ref(v_mod_4823_);
v___f_4839_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__1), 3, 2);
lean_closure_set(v___f_4839_, 0, v___y_4832_);
lean_closure_set(v___f_4839_, 1, v_toPure_4821_);
lean_inc_ref(v___y_4831_);
v___f_4840_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_4840_, 0, v___f_4820_);
lean_closure_set(v___f_4840_, 1, v___y_4831_);
v___x_4841_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4___closed__0));
v___x_4842_ = l_Lean_Name_mkStr2(v___x_4824_, v___x_4841_);
v___x_4843_ = l_Lean_Level_succ___override(v_u_4838_);
v___x_4844_ = lean_box(0);
v___x_4845_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4845_, 0, v___x_4843_);
lean_ctor_set(v___x_4845_, 1, v___x_4844_);
v___x_4846_ = l_Lean_mkConst(v___x_4842_, v___x_4845_);
lean_inc_ref(v___x_4827_);
lean_inc_ref(v_arg_4826_);
v___x_4847_ = l_Lean_mkApp4(v___x_4846_, v_arg_4825_, v_arg_4826_, v___x_4827_, v_proof_4837_);
v___x_4848_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkEqTrans___boxed), 12, 5);
lean_closure_set(v___x_4848_, 0, v_arg_4828_);
lean_closure_set(v___x_4848_, 1, v___x_4827_);
lean_closure_set(v___x_4848_, 2, v_h_4830_);
lean_closure_set(v___x_4848_, 3, v_arg_4826_);
lean_closure_set(v___x_4848_, 4, v___x_4847_);
v___x_4849_ = lean_apply_2(v_inst_4829_, lean_box(0), v___x_4848_);
lean_inc(v_toBind_4822_);
v___x_4850_ = lean_apply_4(v_toBind_4822_, lean_box(0), lean_box(0), v___x_4849_, v___f_4839_);
v___x_4851_ = lean_apply_4(v_toBind_4822_, lean_box(0), lean_box(0), v___x_4850_, v___f_4840_);
return v___x_4851_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4___boxed(lean_object* v_r_4852_, lean_object* v___f_4853_, lean_object* v_toPure_4854_, lean_object* v_toBind_4855_, lean_object* v_mod_4856_, lean_object* v___x_4857_, lean_object* v_arg_4858_, lean_object* v_arg_4859_, lean_object* v___x_4860_, lean_object* v_arg_4861_, lean_object* v_inst_4862_, lean_object* v_h_4863_, lean_object* v___y_4864_, lean_object* v___y_4865_){
_start:
{
lean_object* v_res_4866_; 
v_res_4866_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4(v_r_4852_, v___f_4853_, v_toPure_4854_, v_toBind_4855_, v_mod_4856_, v___x_4857_, v_arg_4858_, v_arg_4859_, v___x_4860_, v_arg_4861_, v_inst_4862_, v_h_4863_, v___y_4864_, v___y_4865_);
lean_dec_ref(v___y_4864_);
return v_res_4866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__7(lean_object* v_r_4867_, lean_object* v_toPure_4868_, lean_object* v_toBind_4869_, lean_object* v___f_4870_, lean_object* v_arg_4871_, lean_object* v___x_4872_, lean_object* v___x_4873_, lean_object* v_inst_4874_, lean_object* v___f_4875_, lean_object* v_____x_4876_){
_start:
{
if (lean_ptr_tag(v_r_4867_) == 0)
{
lean_object* v___x_4877_; lean_object* v___x_4878_; 
lean_dec_ref_known(v_r_4867_, 0);
lean_dec(v___f_4875_);
lean_dec(v_inst_4874_);
lean_dec_ref(v___x_4873_);
lean_dec_ref(v___x_4872_);
lean_dec_ref(v_arg_4871_);
v___x_4877_ = lean_apply_2(v_toPure_4868_, lean_box(0), v_____x_4876_);
v___x_4878_ = lean_apply_4(v_toBind_4869_, lean_box(0), lean_box(0), v___x_4877_, v___f_4870_);
return v___x_4878_;
}
else
{
lean_object* v_fst_4879_; lean_object* v_snd_4880_; lean_object* v_proof_4881_; lean_object* v___f_4882_; lean_object* v___x_4883_; lean_object* v___x_4884_; lean_object* v___x_4885_; lean_object* v___x_4886_; 
lean_dec(v___f_4870_);
v_fst_4879_ = lean_ctor_get(v_____x_4876_, 0);
lean_inc(v_fst_4879_);
v_snd_4880_ = lean_ctor_get(v_____x_4876_, 1);
lean_inc(v_snd_4880_);
lean_dec_ref(v_____x_4876_);
v_proof_4881_ = lean_ctor_get(v_r_4867_, 1);
lean_inc_ref(v_proof_4881_);
lean_dec_ref_known(v_r_4867_, 2);
v___f_4882_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_4882_, 0, v_snd_4880_);
lean_closure_set(v___f_4882_, 1, v_toPure_4868_);
v___x_4883_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkEqTrans___boxed), 12, 5);
lean_closure_set(v___x_4883_, 0, v_arg_4871_);
lean_closure_set(v___x_4883_, 1, v___x_4872_);
lean_closure_set(v___x_4883_, 2, v_proof_4881_);
lean_closure_set(v___x_4883_, 3, v___x_4873_);
lean_closure_set(v___x_4883_, 4, v_fst_4879_);
v___x_4884_ = lean_apply_2(v_inst_4874_, lean_box(0), v___x_4883_);
lean_inc(v_toBind_4869_);
v___x_4885_ = lean_apply_4(v_toBind_4869_, lean_box(0), lean_box(0), v___x_4884_, v___f_4882_);
v___x_4886_ = lean_apply_4(v_toBind_4869_, lean_box(0), lean_box(0), v___x_4885_, v___f_4875_);
return v___x_4886_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__3(lean_object* v_p_4887_, lean_object* v_p_4888_, lean_object* v_toPure_4889_, lean_object* v_re_4890_, lean_object* v_re_4891_, lean_object* v_arg_4892_, lean_object* v_r_4893_, lean_object* v_arg_4894_, lean_object* v_r_4895_, lean_object* v___f_4896_, lean_object* v_toBind_4897_, lean_object* v_mod_4898_, lean_object* v___x_4899_, lean_object* v_arg_4900_, lean_object* v_inst_4901_, lean_object* v___y_4902_, lean_object* v_inst_4903_, lean_object* v_____x_4904_){
_start:
{
lean_object* v_fst_4905_; lean_object* v_snd_4906_; lean_object* v_fst_4907_; lean_object* v_snd_4908_; lean_object* v___x_4910_; uint8_t v_isShared_4911_; uint8_t v_isSharedCheck_4932_; 
v_fst_4905_ = lean_ctor_get(v_____x_4904_, 0);
lean_inc(v_fst_4905_);
v_snd_4906_ = lean_ctor_get(v_____x_4904_, 1);
lean_inc(v_snd_4906_);
lean_dec_ref(v_____x_4904_);
v_fst_4907_ = lean_ctor_get(v_fst_4905_, 0);
v_snd_4908_ = lean_ctor_get(v_fst_4905_, 1);
v_isSharedCheck_4932_ = !lean_is_exclusive(v_fst_4905_);
if (v_isSharedCheck_4932_ == 0)
{
v___x_4910_ = v_fst_4905_;
v_isShared_4911_ = v_isSharedCheck_4932_;
goto v_resetjp_4909_;
}
else
{
lean_inc(v_snd_4908_);
lean_inc(v_fst_4907_);
lean_dec(v_fst_4905_);
v___x_4910_ = lean_box(0);
v_isShared_4911_ = v_isSharedCheck_4932_;
goto v_resetjp_4909_;
}
v_resetjp_4909_:
{
lean_object* v___x_4912_; lean_object* v___x_4913_; uint8_t v___x_4914_; 
v___x_4912_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(v_p_4887_, v_fst_4907_);
v___x_4913_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(v_p_4888_, v_fst_4907_);
v___x_4914_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_4912_, v___x_4913_);
lean_dec(v___x_4913_);
lean_dec(v___x_4912_);
if (v___x_4914_ == 0)
{
lean_object* v___x_4915_; lean_object* v___x_4917_; 
lean_dec(v_snd_4908_);
lean_dec(v_fst_4907_);
lean_dec(v_inst_4903_);
lean_dec(v_inst_4901_);
lean_dec_ref(v_arg_4900_);
lean_dec_ref(v___x_4899_);
lean_dec_ref(v_mod_4898_);
lean_dec(v_toBind_4897_);
lean_dec(v___f_4896_);
lean_dec_ref(v_r_4895_);
lean_dec_ref(v_arg_4894_);
lean_dec_ref(v_r_4893_);
lean_dec_ref(v_arg_4892_);
lean_dec(v_re_4891_);
lean_dec(v_re_4890_);
v___x_4915_ = lean_box(0);
if (v_isShared_4911_ == 0)
{
lean_ctor_set(v___x_4910_, 1, v_snd_4906_);
lean_ctor_set(v___x_4910_, 0, v___x_4915_);
v___x_4917_ = v___x_4910_;
goto v_reusejp_4916_;
}
else
{
lean_object* v_reuseFailAlloc_4919_; 
v_reuseFailAlloc_4919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4919_, 0, v___x_4915_);
lean_ctor_set(v_reuseFailAlloc_4919_, 1, v_snd_4906_);
v___x_4917_ = v_reuseFailAlloc_4919_;
goto v_reusejp_4916_;
}
v_reusejp_4916_:
{
lean_object* v___x_4918_; 
v___x_4918_ = lean_apply_2(v_toPure_4889_, lean_box(0), v___x_4917_);
return v___x_4918_;
}
}
else
{
lean_object* v___f_4920_; lean_object* v___x_4921_; lean_object* v___x_4922_; lean_object* v___x_4923_; lean_object* v___x_4924_; lean_object* v___f_4925_; lean_object* v___f_4926_; lean_object* v___f_4927_; lean_object* v___x_4928_; lean_object* v___x_4929_; lean_object* v___x_4930_; lean_object* v___x_4931_; 
lean_del_object(v___x_4910_);
lean_inc_n(v_toPure_4889_, 2);
v___f_4920_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_4920_, 0, v_snd_4906_);
lean_closure_set(v___f_4920_, 1, v_toPure_4889_);
v___x_4921_ = l_Lean_Grind_Linarith_Expr_renameVars(v_re_4890_, v_fst_4907_);
v___x_4922_ = l_Lean_Grind_Linarith_Expr_renameVars(v_re_4891_, v_fst_4907_);
lean_dec(v_fst_4907_);
v___x_4923_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_arg_4892_, v_r_4893_);
v___x_4924_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_arg_4894_, v_r_4895_);
lean_inc(v_inst_4901_);
lean_inc_ref(v_arg_4892_);
lean_inc_ref_n(v___x_4924_, 2);
lean_inc_ref(v_mod_4898_);
lean_inc_n(v_toBind_4897_, 3);
v___f_4925_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4___boxed), 14, 11);
lean_closure_set(v___f_4925_, 0, v_r_4895_);
lean_closure_set(v___f_4925_, 1, v___f_4896_);
lean_closure_set(v___f_4925_, 2, v_toPure_4889_);
lean_closure_set(v___f_4925_, 3, v_toBind_4897_);
lean_closure_set(v___f_4925_, 4, v_mod_4898_);
lean_closure_set(v___f_4925_, 5, v___x_4899_);
lean_closure_set(v___f_4925_, 6, v_arg_4900_);
lean_closure_set(v___f_4925_, 7, v_arg_4894_);
lean_closure_set(v___f_4925_, 8, v___x_4924_);
lean_closure_set(v___f_4925_, 9, v_arg_4892_);
lean_closure_set(v___f_4925_, 10, v_inst_4901_);
lean_inc_ref(v___y_4902_);
v___f_4926_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_4926_, 0, v___f_4925_);
lean_closure_set(v___f_4926_, 1, v___y_4902_);
lean_inc_ref(v___x_4923_);
lean_inc_ref(v___f_4926_);
v___f_4927_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__7), 10, 9);
lean_closure_set(v___f_4927_, 0, v_r_4893_);
lean_closure_set(v___f_4927_, 1, v_toPure_4889_);
lean_closure_set(v___f_4927_, 2, v_toBind_4897_);
lean_closure_set(v___f_4927_, 3, v___f_4926_);
lean_closure_set(v___f_4927_, 4, v_arg_4892_);
lean_closure_set(v___f_4927_, 5, v___x_4923_);
lean_closure_set(v___f_4927_, 6, v___x_4924_);
lean_closure_set(v___f_4927_, 7, v_inst_4901_);
lean_closure_set(v___f_4927_, 8, v___f_4926_);
v___x_4928_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___boxed), 11, 6);
lean_closure_set(v___x_4928_, 0, v_mod_4898_);
lean_closure_set(v___x_4928_, 1, v_snd_4908_);
lean_closure_set(v___x_4928_, 2, v___x_4923_);
lean_closure_set(v___x_4928_, 3, v___x_4924_);
lean_closure_set(v___x_4928_, 4, v___x_4921_);
lean_closure_set(v___x_4928_, 5, v___x_4922_);
v___x_4929_ = lean_apply_2(v_inst_4903_, lean_box(0), v___x_4928_);
v___x_4930_ = lean_apply_4(v_toBind_4897_, lean_box(0), lean_box(0), v___x_4929_, v___f_4920_);
v___x_4931_ = lean_apply_4(v_toBind_4897_, lean_box(0), lean_box(0), v___x_4930_, v___f_4927_);
return v___x_4931_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__3___boxed(lean_object** _args){
lean_object* v_p_4933_ = _args[0];
lean_object* v_p_4934_ = _args[1];
lean_object* v_toPure_4935_ = _args[2];
lean_object* v_re_4936_ = _args[3];
lean_object* v_re_4937_ = _args[4];
lean_object* v_arg_4938_ = _args[5];
lean_object* v_r_4939_ = _args[6];
lean_object* v_arg_4940_ = _args[7];
lean_object* v_r_4941_ = _args[8];
lean_object* v___f_4942_ = _args[9];
lean_object* v_toBind_4943_ = _args[10];
lean_object* v_mod_4944_ = _args[11];
lean_object* v___x_4945_ = _args[12];
lean_object* v_arg_4946_ = _args[13];
lean_object* v_inst_4947_ = _args[14];
lean_object* v___y_4948_ = _args[15];
lean_object* v_inst_4949_ = _args[16];
lean_object* v_____x_4950_ = _args[17];
_start:
{
lean_object* v_res_4951_; 
v_res_4951_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__3(v_p_4933_, v_p_4934_, v_toPure_4935_, v_re_4936_, v_re_4937_, v_arg_4938_, v_r_4939_, v_arg_4940_, v_r_4941_, v___f_4942_, v_toBind_4943_, v_mod_4944_, v___x_4945_, v_arg_4946_, v_inst_4947_, v___y_4948_, v_inst_4949_, v_____x_4950_);
lean_dec_ref(v___y_4948_);
lean_dec(v_p_4934_);
lean_dec(v_p_4933_);
return v_res_4951_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__5(lean_object* v_nl_4952_, lean_object* v_toPure_4953_, lean_object* v_arg_4954_, lean_object* v_arg_4955_, lean_object* v___f_4956_, lean_object* v_toBind_4957_, lean_object* v_mod_4958_, lean_object* v___x_4959_, lean_object* v_arg_4960_, lean_object* v_inst_4961_, lean_object* v___y_4962_, lean_object* v_inst_4963_, lean_object* v_inst_4964_, lean_object* v_____x_4965_){
_start:
{
lean_object* v_fst_4966_; lean_object* v_snd_4967_; lean_object* v___x_4969_; uint8_t v_isShared_4970_; uint8_t v_isSharedCheck_4983_; 
v_fst_4966_ = lean_ctor_get(v_____x_4965_, 0);
v_snd_4967_ = lean_ctor_get(v_____x_4965_, 1);
v_isSharedCheck_4983_ = !lean_is_exclusive(v_____x_4965_);
if (v_isSharedCheck_4983_ == 0)
{
v___x_4969_ = v_____x_4965_;
v_isShared_4970_ = v_isSharedCheck_4983_;
goto v_resetjp_4968_;
}
else
{
lean_inc(v_snd_4967_);
lean_inc(v_fst_4966_);
lean_dec(v_____x_4965_);
v___x_4969_ = lean_box(0);
v_isShared_4970_ = v_isSharedCheck_4983_;
goto v_resetjp_4968_;
}
v_resetjp_4968_:
{
lean_object* v_r_4971_; lean_object* v_re_4972_; lean_object* v_p_4973_; lean_object* v_r_4974_; lean_object* v_re_4975_; lean_object* v_p_4976_; lean_object* v___f_4977_; lean_object* v___x_4979_; 
v_r_4971_ = lean_ctor_get(v_nl_4952_, 0);
lean_inc_ref(v_r_4971_);
v_re_4972_ = lean_ctor_get(v_nl_4952_, 1);
lean_inc_n(v_re_4972_, 2);
v_p_4973_ = lean_ctor_get(v_nl_4952_, 2);
lean_inc(v_p_4973_);
lean_dec_ref(v_nl_4952_);
v_r_4974_ = lean_ctor_get(v_fst_4966_, 0);
lean_inc_ref(v_r_4974_);
v_re_4975_ = lean_ctor_get(v_fst_4966_, 1);
lean_inc_n(v_re_4975_, 2);
v_p_4976_ = lean_ctor_get(v_fst_4966_, 2);
lean_inc(v_p_4976_);
lean_dec(v_fst_4966_);
lean_inc_ref(v___y_4962_);
lean_inc(v_toBind_4957_);
v___f_4977_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__3___boxed), 18, 17);
lean_closure_set(v___f_4977_, 0, v_p_4973_);
lean_closure_set(v___f_4977_, 1, v_p_4976_);
lean_closure_set(v___f_4977_, 2, v_toPure_4953_);
lean_closure_set(v___f_4977_, 3, v_re_4972_);
lean_closure_set(v___f_4977_, 4, v_re_4975_);
lean_closure_set(v___f_4977_, 5, v_arg_4954_);
lean_closure_set(v___f_4977_, 6, v_r_4971_);
lean_closure_set(v___f_4977_, 7, v_arg_4955_);
lean_closure_set(v___f_4977_, 8, v_r_4974_);
lean_closure_set(v___f_4977_, 9, v___f_4956_);
lean_closure_set(v___f_4977_, 10, v_toBind_4957_);
lean_closure_set(v___f_4977_, 11, v_mod_4958_);
lean_closure_set(v___f_4977_, 12, v___x_4959_);
lean_closure_set(v___f_4977_, 13, v_arg_4960_);
lean_closure_set(v___f_4977_, 14, v_inst_4961_);
lean_closure_set(v___f_4977_, 15, v___y_4962_);
lean_closure_set(v___f_4977_, 16, v_inst_4963_);
if (v_isShared_4970_ == 0)
{
lean_ctor_set_tag(v___x_4969_, 2);
lean_ctor_set(v___x_4969_, 1, v_re_4975_);
lean_ctor_set(v___x_4969_, 0, v_re_4972_);
v___x_4979_ = v___x_4969_;
goto v_reusejp_4978_;
}
else
{
lean_object* v_reuseFailAlloc_4982_; 
v_reuseFailAlloc_4982_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4982_, 0, v_re_4972_);
lean_ctor_set(v_reuseFailAlloc_4982_, 1, v_re_4975_);
v___x_4979_ = v_reuseFailAlloc_4982_;
goto v_reusejp_4978_;
}
v_reusejp_4978_:
{
lean_object* v___x_4980_; lean_object* v___x_4981_; 
v___x_4980_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg(v_inst_4964_, v___x_4979_, v_snd_4967_);
v___x_4981_ = lean_apply_4(v_toBind_4957_, lean_box(0), lean_box(0), v___x_4980_, v___f_4977_);
return v___x_4981_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__5___boxed(lean_object* v_nl_4984_, lean_object* v_toPure_4985_, lean_object* v_arg_4986_, lean_object* v_arg_4987_, lean_object* v___f_4988_, lean_object* v_toBind_4989_, lean_object* v_mod_4990_, lean_object* v___x_4991_, lean_object* v_arg_4992_, lean_object* v_inst_4993_, lean_object* v___y_4994_, lean_object* v_inst_4995_, lean_object* v_inst_4996_, lean_object* v_____x_4997_){
_start:
{
lean_object* v_res_4998_; 
v_res_4998_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__5(v_nl_4984_, v_toPure_4985_, v_arg_4986_, v_arg_4987_, v___f_4988_, v_toBind_4989_, v_mod_4990_, v___x_4991_, v_arg_4992_, v_inst_4993_, v___y_4994_, v_inst_4995_, v_inst_4996_, v_____x_4997_);
lean_dec_ref(v___y_4994_);
return v_res_4998_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__6(lean_object* v_toPure_4999_, lean_object* v_arg_5000_, lean_object* v_arg_5001_, lean_object* v___f_5002_, lean_object* v_toBind_5003_, lean_object* v_mod_5004_, lean_object* v___x_5005_, lean_object* v_arg_5006_, lean_object* v_inst_5007_, lean_object* v_inst_5008_, lean_object* v_inst_5009_, lean_object* v_simpAtom_5010_, lean_object* v_nl_5011_, lean_object* v___y_5012_, lean_object* v___y_5013_){
_start:
{
lean_object* v___f_5014_; lean_object* v___x_5015_; lean_object* v___x_5016_; 
lean_inc_ref(v_inst_5009_);
lean_inc(v_inst_5008_);
lean_inc_ref(v___y_5012_);
lean_inc(v_inst_5007_);
lean_inc(v_toBind_5003_);
lean_inc_ref(v_arg_5001_);
v___f_5014_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__5___boxed), 14, 13);
lean_closure_set(v___f_5014_, 0, v_nl_5011_);
lean_closure_set(v___f_5014_, 1, v_toPure_4999_);
lean_closure_set(v___f_5014_, 2, v_arg_5000_);
lean_closure_set(v___f_5014_, 3, v_arg_5001_);
lean_closure_set(v___f_5014_, 4, v___f_5002_);
lean_closure_set(v___f_5014_, 5, v_toBind_5003_);
lean_closure_set(v___f_5014_, 6, v_mod_5004_);
lean_closure_set(v___f_5014_, 7, v___x_5005_);
lean_closure_set(v___f_5014_, 8, v_arg_5006_);
lean_closure_set(v___f_5014_, 9, v_inst_5007_);
lean_closure_set(v___f_5014_, 10, v___y_5012_);
lean_closure_set(v___f_5014_, 11, v_inst_5008_);
lean_closure_set(v___f_5014_, 12, v_inst_5009_);
v___x_5015_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_5009_, v_inst_5007_, v_inst_5008_, v_simpAtom_5010_, v_arg_5001_, v___y_5012_, v___y_5013_);
v___x_5016_ = lean_apply_4(v_toBind_5003_, lean_box(0), lean_box(0), v___x_5015_, v___f_5014_);
return v___x_5016_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__6___boxed(lean_object* v_toPure_5017_, lean_object* v_arg_5018_, lean_object* v_arg_5019_, lean_object* v___f_5020_, lean_object* v_toBind_5021_, lean_object* v_mod_5022_, lean_object* v___x_5023_, lean_object* v_arg_5024_, lean_object* v_inst_5025_, lean_object* v_inst_5026_, lean_object* v_inst_5027_, lean_object* v_simpAtom_5028_, lean_object* v_nl_5029_, lean_object* v___y_5030_, lean_object* v___y_5031_){
_start:
{
lean_object* v_res_5032_; 
v_res_5032_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__6(v_toPure_5017_, v_arg_5018_, v_arg_5019_, v___f_5020_, v_toBind_5021_, v_mod_5022_, v___x_5023_, v_arg_5024_, v_inst_5025_, v_inst_5026_, v_inst_5027_, v_simpAtom_5028_, v_nl_5029_, v___y_5030_, v___y_5031_);
lean_dec_ref(v___y_5030_);
return v_res_5032_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__8(lean_object* v___x_5033_, lean_object* v_val_5034_, lean_object* v_toPure_5035_, lean_object* v_arg_5036_, lean_object* v_arg_5037_, lean_object* v___f_5038_, lean_object* v_toBind_5039_, lean_object* v___x_5040_, lean_object* v_arg_5041_, lean_object* v_inst_5042_, lean_object* v_inst_5043_, lean_object* v_inst_5044_, lean_object* v_simpAtom_5045_, lean_object* v___x_5046_, lean_object* v_____do__lift_5047_){
_start:
{
lean_object* v_modules_5048_; lean_object* v_mod_5049_; lean_object* v___f_5050_; lean_object* v___x_5051_; lean_object* v___x_5052_; lean_object* v___x_5053_; 
v_modules_5048_ = lean_ctor_get(v_____do__lift_5047_, 8);
v_mod_5049_ = lean_array_get_borrowed(v___x_5033_, v_modules_5048_, v_val_5034_);
lean_inc(v_simpAtom_5045_);
lean_inc_ref_n(v_inst_5044_, 2);
lean_inc_n(v_inst_5043_, 2);
lean_inc(v_inst_5042_);
lean_inc_n(v_mod_5049_, 2);
lean_inc_ref(v_arg_5036_);
v___f_5050_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__6___boxed), 15, 12);
lean_closure_set(v___f_5050_, 0, v_toPure_5035_);
lean_closure_set(v___f_5050_, 1, v_arg_5036_);
lean_closure_set(v___f_5050_, 2, v_arg_5037_);
lean_closure_set(v___f_5050_, 3, v___f_5038_);
lean_closure_set(v___f_5050_, 4, v_toBind_5039_);
lean_closure_set(v___f_5050_, 5, v_mod_5049_);
lean_closure_set(v___f_5050_, 6, v___x_5040_);
lean_closure_set(v___f_5050_, 7, v_arg_5041_);
lean_closure_set(v___f_5050_, 8, v_inst_5042_);
lean_closure_set(v___f_5050_, 9, v_inst_5043_);
lean_closure_set(v___f_5050_, 10, v_inst_5044_);
lean_closure_set(v___f_5050_, 11, v_simpAtom_5045_);
v___x_5051_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___boxed), 8, 6);
lean_closure_set(v___x_5051_, 0, lean_box(0));
lean_closure_set(v___x_5051_, 1, v_inst_5044_);
lean_closure_set(v___x_5051_, 2, v_inst_5042_);
lean_closure_set(v___x_5051_, 3, v_inst_5043_);
lean_closure_set(v___x_5051_, 4, v_simpAtom_5045_);
lean_closure_set(v___x_5051_, 5, v_arg_5036_);
v___x_5052_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_5052_, 0, lean_box(0));
lean_closure_set(v___x_5052_, 1, lean_box(0));
lean_closure_set(v___x_5052_, 2, v___x_5046_);
lean_closure_set(v___x_5052_, 3, lean_box(0));
lean_closure_set(v___x_5052_, 4, lean_box(0));
lean_closure_set(v___x_5052_, 5, v___x_5051_);
lean_closure_set(v___x_5052_, 6, v___f_5050_);
v___x_5053_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg(v_inst_5044_, v_inst_5043_, v_mod_5049_, v___x_5052_);
return v___x_5053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__8___boxed(lean_object* v___x_5054_, lean_object* v_val_5055_, lean_object* v_toPure_5056_, lean_object* v_arg_5057_, lean_object* v_arg_5058_, lean_object* v___f_5059_, lean_object* v_toBind_5060_, lean_object* v___x_5061_, lean_object* v_arg_5062_, lean_object* v_inst_5063_, lean_object* v_inst_5064_, lean_object* v_inst_5065_, lean_object* v_simpAtom_5066_, lean_object* v___x_5067_, lean_object* v_____do__lift_5068_){
_start:
{
lean_object* v_res_5069_; 
v_res_5069_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__8(v___x_5054_, v_val_5055_, v_toPure_5056_, v_arg_5057_, v_arg_5058_, v___f_5059_, v_toBind_5060_, v___x_5061_, v_arg_5062_, v_inst_5063_, v_inst_5064_, v_inst_5065_, v_simpAtom_5066_, v___x_5067_, v_____do__lift_5068_);
lean_dec_ref(v_____do__lift_5068_);
lean_dec(v_val_5055_);
lean_dec_ref(v___x_5054_);
return v_res_5069_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__9(lean_object* v___x_5071_, lean_object* v_toPure_5072_, lean_object* v_arg_5073_, lean_object* v_arg_5074_, lean_object* v___f_5075_, lean_object* v_toBind_5076_, lean_object* v___x_5077_, lean_object* v_arg_5078_, lean_object* v_inst_5079_, lean_object* v_inst_5080_, lean_object* v_inst_5081_, lean_object* v_simpAtom_5082_, lean_object* v___x_5083_, lean_object* v_____x_5084_){
_start:
{
if (lean_obj_tag(v_____x_5084_) == 1)
{
lean_object* v_val_5085_; lean_object* v___f_5086_; lean_object* v___x_5087_; lean_object* v___x_5088_; lean_object* v___x_5089_; 
v_val_5085_ = lean_ctor_get(v_____x_5084_, 0);
lean_inc(v_val_5085_);
lean_dec_ref_known(v_____x_5084_, 1);
lean_inc(v_inst_5079_);
lean_inc(v_toBind_5076_);
v___f_5086_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__8___boxed), 15, 14);
lean_closure_set(v___f_5086_, 0, v___x_5071_);
lean_closure_set(v___f_5086_, 1, v_val_5085_);
lean_closure_set(v___f_5086_, 2, v_toPure_5072_);
lean_closure_set(v___f_5086_, 3, v_arg_5073_);
lean_closure_set(v___f_5086_, 4, v_arg_5074_);
lean_closure_set(v___f_5086_, 5, v___f_5075_);
lean_closure_set(v___f_5086_, 6, v_toBind_5076_);
lean_closure_set(v___f_5086_, 7, v___x_5077_);
lean_closure_set(v___f_5086_, 8, v_arg_5078_);
lean_closure_set(v___f_5086_, 9, v_inst_5079_);
lean_closure_set(v___f_5086_, 10, v_inst_5080_);
lean_closure_set(v___f_5086_, 11, v_inst_5081_);
lean_closure_set(v___f_5086_, 12, v_simpAtom_5082_);
lean_closure_set(v___f_5086_, 13, v___x_5083_);
v___x_5087_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__9___closed__0));
v___x_5088_ = lean_apply_2(v_inst_5079_, lean_box(0), v___x_5087_);
v___x_5089_ = lean_apply_4(v_toBind_5076_, lean_box(0), lean_box(0), v___x_5088_, v___f_5086_);
return v___x_5089_;
}
else
{
lean_object* v___x_5090_; lean_object* v___x_5091_; 
lean_dec(v_____x_5084_);
lean_dec_ref(v___x_5083_);
lean_dec(v_simpAtom_5082_);
lean_dec_ref(v_inst_5081_);
lean_dec(v_inst_5080_);
lean_dec(v_inst_5079_);
lean_dec_ref(v_arg_5078_);
lean_dec_ref(v___x_5077_);
lean_dec(v_toBind_5076_);
lean_dec(v___f_5075_);
lean_dec_ref(v_arg_5074_);
lean_dec_ref(v_arg_5073_);
lean_dec_ref(v___x_5071_);
v___x_5090_ = lean_box(0);
v___x_5091_ = lean_apply_2(v_toPure_5072_, lean_box(0), v___x_5090_);
return v___x_5091_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg(lean_object* v_inst_5092_, lean_object* v_inst_5093_, lean_object* v_inst_5094_, lean_object* v_e_5095_, lean_object* v_simpAtom_5096_){
_start:
{
lean_object* v_toApplicative_5097_; lean_object* v_toBind_5098_; lean_object* v___f_5099_; lean_object* v___f_5100_; lean_object* v___f_5101_; lean_object* v___f_5102_; lean_object* v___x_5103_; lean_object* v___x_5104_; lean_object* v___x_5105_; lean_object* v___x_5106_; lean_object* v___x_5107_; lean_object* v___x_5108_; lean_object* v_toPure_5109_; lean_object* v___x_5113_; uint8_t v___x_5114_; 
v_toApplicative_5097_ = lean_ctor_get(v_inst_5092_, 0);
v_toBind_5098_ = lean_ctor_get(v_inst_5092_, 1);
lean_inc(v_toBind_5098_);
lean_inc_ref_n(v_inst_5092_, 7);
v___f_5099_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5099_, 0, v_inst_5092_);
v___f_5100_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5100_, 0, v_inst_5092_);
v___f_5101_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_5101_, 0, v_inst_5092_);
v___f_5102_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_5102_, 0, v_inst_5092_);
v___x_5103_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_5103_, 0, lean_box(0));
lean_closure_set(v___x_5103_, 1, lean_box(0));
lean_closure_set(v___x_5103_, 2, v_inst_5092_);
v___x_5104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5104_, 0, v___x_5103_);
lean_ctor_set(v___x_5104_, 1, v___f_5099_);
v___x_5105_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_5105_, 0, lean_box(0));
lean_closure_set(v___x_5105_, 1, lean_box(0));
lean_closure_set(v___x_5105_, 2, v_inst_5092_);
v___x_5106_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5106_, 0, v___x_5104_);
lean_ctor_set(v___x_5106_, 1, v___x_5105_);
lean_ctor_set(v___x_5106_, 2, v___f_5100_);
lean_ctor_set(v___x_5106_, 3, v___f_5101_);
lean_ctor_set(v___x_5106_, 4, v___f_5102_);
v___x_5107_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_5107_, 0, lean_box(0));
lean_closure_set(v___x_5107_, 1, lean_box(0));
lean_closure_set(v___x_5107_, 2, v_inst_5092_);
v___x_5108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5108_, 0, v___x_5106_);
lean_ctor_set(v___x_5108_, 1, v___x_5107_);
v_toPure_5109_ = lean_ctor_get(v_toApplicative_5097_, 1);
lean_inc(v_toPure_5109_);
v___x_5113_ = l_Lean_Expr_cleanupAnnotations(v_e_5095_);
v___x_5114_ = l_Lean_Expr_isApp(v___x_5113_);
if (v___x_5114_ == 0)
{
lean_dec_ref(v___x_5113_);
lean_dec_ref_known(v___x_5108_, 2);
lean_dec(v_toBind_5098_);
lean_dec(v_simpAtom_5096_);
lean_dec_ref(v_e_5095_);
lean_dec(v_inst_5094_);
lean_dec(v_inst_5093_);
lean_dec_ref(v_inst_5092_);
goto v___jp_5110_;
}
else
{
lean_object* v___x_5115_; uint8_t v___x_5116_; 
v___x_5115_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5113_);
v___x_5116_ = l_Lean_Expr_isApp(v___x_5115_);
if (v___x_5116_ == 0)
{
lean_dec_ref(v___x_5115_);
lean_dec_ref(v___x_5113_);
lean_dec_ref_known(v___x_5108_, 2);
lean_dec(v_toBind_5098_);
lean_dec(v_simpAtom_5096_);
lean_dec_ref(v_e_5095_);
lean_dec(v_inst_5094_);
lean_dec(v_inst_5093_);
lean_dec_ref(v_inst_5092_);
goto v___jp_5110_;
}
else
{
lean_object* v___x_5117_; uint8_t v___x_5118_; 
v___x_5117_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5115_);
v___x_5118_ = l_Lean_Expr_isApp(v___x_5117_);
if (v___x_5118_ == 0)
{
lean_dec_ref(v___x_5117_);
lean_dec_ref(v___x_5115_);
lean_dec_ref(v___x_5113_);
lean_dec_ref_known(v___x_5108_, 2);
lean_dec(v_toBind_5098_);
lean_dec(v_simpAtom_5096_);
lean_dec_ref(v_e_5095_);
lean_dec(v_inst_5094_);
lean_dec(v_inst_5093_);
lean_dec_ref(v_inst_5092_);
goto v___jp_5110_;
}
else
{
lean_object* v___x_5119_; lean_object* v___x_5120_; lean_object* v___x_5121_; uint8_t v___x_5122_; 
v___x_5119_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5117_);
v___x_5120_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__0));
v___x_5121_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__1));
v___x_5122_ = l_Lean_Expr_isConstOf(v___x_5119_, v___x_5121_);
lean_dec_ref(v___x_5119_);
if (v___x_5122_ == 0)
{
lean_dec_ref(v___x_5117_);
lean_dec_ref(v___x_5115_);
lean_dec_ref(v___x_5113_);
lean_dec_ref_known(v___x_5108_, 2);
lean_dec(v_toBind_5098_);
lean_dec(v_simpAtom_5096_);
lean_dec_ref(v_e_5095_);
lean_dec(v_inst_5094_);
lean_dec(v_inst_5093_);
lean_dec_ref(v_inst_5092_);
goto v___jp_5110_;
}
else
{
lean_object* v_arg_5123_; lean_object* v_arg_5124_; lean_object* v_arg_5125_; lean_object* v___f_5126_; lean_object* v___x_5127_; lean_object* v___f_5128_; lean_object* v___x_5129_; lean_object* v___x_5130_; lean_object* v___x_5131_; 
v_arg_5123_ = lean_ctor_get(v___x_5113_, 1);
lean_inc_ref(v_arg_5123_);
lean_dec_ref(v___x_5113_);
v_arg_5124_ = lean_ctor_get(v___x_5115_, 1);
lean_inc_ref(v_arg_5124_);
lean_dec_ref(v___x_5115_);
v_arg_5125_ = lean_ctor_get(v___x_5117_, 1);
lean_inc_ref_n(v_arg_5125_, 2);
lean_dec_ref(v___x_5117_);
lean_inc(v_toPure_5109_);
v___f_5126_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_5126_, 0, v_e_5095_);
lean_closure_set(v___f_5126_, 1, v_toPure_5109_);
v___x_5127_ = l_Lean_Meta_Sym_Arith_instInhabitedModule_default;
lean_inc(v_inst_5093_);
lean_inc(v_toBind_5098_);
v___f_5128_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__9), 14, 13);
lean_closure_set(v___f_5128_, 0, v___x_5127_);
lean_closure_set(v___f_5128_, 1, v_toPure_5109_);
lean_closure_set(v___f_5128_, 2, v_arg_5124_);
lean_closure_set(v___f_5128_, 3, v_arg_5123_);
lean_closure_set(v___f_5128_, 4, v___f_5126_);
lean_closure_set(v___f_5128_, 5, v_toBind_5098_);
lean_closure_set(v___f_5128_, 6, v___x_5120_);
lean_closure_set(v___f_5128_, 7, v_arg_5125_);
lean_closure_set(v___f_5128_, 8, v_inst_5093_);
lean_closure_set(v___f_5128_, 9, v_inst_5094_);
lean_closure_set(v___f_5128_, 10, v_inst_5092_);
lean_closure_set(v___f_5128_, 11, v_simpAtom_5096_);
lean_closure_set(v___f_5128_, 12, v___x_5108_);
v___x_5129_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_classifyModule_x3f___boxed), 8, 1);
lean_closure_set(v___x_5129_, 0, v_arg_5125_);
v___x_5130_ = lean_apply_2(v_inst_5093_, lean_box(0), v___x_5129_);
v___x_5131_ = lean_apply_4(v_toBind_5098_, lean_box(0), lean_box(0), v___x_5130_, v___f_5128_);
return v___x_5131_;
}
}
}
}
v___jp_5110_:
{
lean_object* v___x_5111_; lean_object* v___x_5112_; 
v___x_5111_ = lean_box(0);
v___x_5112_ = lean_apply_2(v_toPure_5109_, lean_box(0), v___x_5111_);
return v___x_5112_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f(lean_object* v_m_5132_, lean_object* v_inst_5133_, lean_object* v_inst_5134_, lean_object* v_inst_5135_, lean_object* v_e_5136_, lean_object* v_simpAtom_5137_){
_start:
{
lean_object* v___x_5138_; 
v___x_5138_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg(v_inst_5133_, v_inst_5134_, v_inst_5135_, v_e_5136_, v_simpAtom_5137_);
return v___x_5138_;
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
