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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_Result_getResultExpr(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_sub(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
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
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
uint8_t lean_usize_dec_le(size_t, size_t);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
v___x_181_ = lean_alloc_ctor(3, 2, 0);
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
v___x_236_ = lean_alloc_ctor(7, 2, 0);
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
v___x_779_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_779_, 0, v___x_777_);
lean_ctor_set(v___x_779_, 1, v___x_778_);
v___x_780_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__3);
v___x_781_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_781_, 0, v___x_779_);
lean_ctor_set(v___x_781_, 1, v___x_780_);
v___x_782_ = l_Lean_Exception_toMessageData(v_a_771_);
lean_dec(v_a_771_);
v___x_783_ = lean_alloc_ctor(7, 2, 0);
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
default: 
{
lean_object* v___x_983_; 
v___x_983_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_983_, 0, v_x_935_);
lean_ctor_set(v___x_983_, 1, v_x_936_);
v___y_951_ = v___x_983_;
goto v___jp_950_;
}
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
size_t v_x_1585__boxed_1041_; size_t v_x_1586__boxed_1042_; lean_object* v_res_1043_; 
v_x_1585__boxed_1041_ = lean_unbox_usize(v_x_1037_);
lean_dec(v_x_1037_);
v_x_1586__boxed_1042_ = lean_unbox_usize(v_x_1038_);
lean_dec(v_x_1038_);
v_res_1043_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(v_x_1036_, v_x_1585__boxed_1041_, v_x_1586__boxed_1042_, v_x_1039_, v_x_1040_);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1075_, lean_object* v_vals_1076_, lean_object* v_i_1077_, lean_object* v_k_1078_){
_start:
{
lean_object* v___x_1079_; uint8_t v___x_1080_; 
v___x_1079_ = lean_array_get_size(v_keys_1075_);
v___x_1080_ = lean_nat_dec_lt(v_i_1077_, v___x_1079_);
if (v___x_1080_ == 0)
{
lean_object* v___x_1081_; 
lean_dec(v_i_1077_);
v___x_1081_ = lean_box(0);
return v___x_1081_;
}
else
{
lean_object* v_k_x27_1082_; size_t v___x_1083_; size_t v___x_1084_; uint8_t v___x_1085_; 
v_k_x27_1082_ = lean_array_fget_borrowed(v_keys_1075_, v_i_1077_);
v___x_1083_ = lean_ptr_addr(v_k_1078_);
v___x_1084_ = lean_ptr_addr(v_k_x27_1082_);
v___x_1085_ = lean_usize_dec_eq(v___x_1083_, v___x_1084_);
if (v___x_1085_ == 0)
{
lean_object* v___x_1086_; lean_object* v___x_1087_; 
v___x_1086_ = lean_unsigned_to_nat(1u);
v___x_1087_ = lean_nat_add(v_i_1077_, v___x_1086_);
lean_dec(v_i_1077_);
v_i_1077_ = v___x_1087_;
goto _start;
}
else
{
lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1089_ = lean_array_fget_borrowed(v_vals_1076_, v_i_1077_);
lean_dec(v_i_1077_);
lean_inc(v___x_1089_);
v___x_1090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1090_, 0, v___x_1089_);
return v___x_1090_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1091_, lean_object* v_vals_1092_, lean_object* v_i_1093_, lean_object* v_k_1094_){
_start:
{
lean_object* v_res_1095_; 
v_res_1095_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1091_, v_vals_1092_, v_i_1093_, v_k_1094_);
lean_dec_ref(v_k_1094_);
lean_dec_ref(v_vals_1092_);
lean_dec_ref(v_keys_1091_);
return v_res_1095_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg(lean_object* v_x_1096_, size_t v_x_1097_, lean_object* v_x_1098_){
_start:
{
if (lean_ptr_tag(v_x_1096_) == 0)
{
lean_object* v_es_1099_; lean_object* v___x_1100_; size_t v___x_1101_; size_t v___x_1102_; lean_object* v_j_1103_; lean_object* v___x_1104_; 
v_es_1099_ = lean_ctor_get(v_x_1096_, 0);
v___x_1100_ = lean_box(2);
v___x_1101_ = ((size_t)31ULL);
v___x_1102_ = lean_usize_land(v_x_1097_, v___x_1101_);
v_j_1103_ = lean_usize_to_nat(v___x_1102_);
v___x_1104_ = lean_array_get_borrowed(v___x_1100_, v_es_1099_, v_j_1103_);
lean_dec(v_j_1103_);
switch(lean_obj_tag(v___x_1104_))
{
case 0:
{
lean_object* v_key_1105_; lean_object* v_val_1106_; size_t v___x_1107_; size_t v___x_1108_; uint8_t v___x_1109_; 
v_key_1105_ = lean_ctor_get(v___x_1104_, 0);
v_val_1106_ = lean_ctor_get(v___x_1104_, 1);
v___x_1107_ = lean_ptr_addr(v_x_1098_);
v___x_1108_ = lean_ptr_addr(v_key_1105_);
v___x_1109_ = lean_usize_dec_eq(v___x_1107_, v___x_1108_);
if (v___x_1109_ == 0)
{
lean_object* v___x_1110_; 
v___x_1110_ = lean_box(0);
return v___x_1110_;
}
else
{
lean_object* v___x_1111_; 
lean_inc(v_val_1106_);
v___x_1111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1111_, 0, v_val_1106_);
return v___x_1111_;
}
}
case 1:
{
lean_object* v_node_1112_; size_t v___x_1113_; size_t v___x_1114_; 
v_node_1112_ = lean_ctor_get(v___x_1104_, 0);
v___x_1113_ = ((size_t)5ULL);
v___x_1114_ = lean_usize_shift_right(v_x_1097_, v___x_1113_);
v_x_1096_ = v_node_1112_;
v_x_1097_ = v___x_1114_;
goto _start;
}
default: 
{
lean_object* v___x_1116_; 
v___x_1116_ = lean_box(0);
return v___x_1116_;
}
}
}
else
{
lean_object* v_ks_1117_; lean_object* v_vs_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; 
v_ks_1117_ = lean_ctor_get(v_x_1096_, 0);
v_vs_1118_ = lean_ctor_get(v_x_1096_, 1);
v___x_1119_ = lean_unsigned_to_nat(0u);
v___x_1120_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg(v_ks_1117_, v_vs_1118_, v___x_1119_, v_x_1098_);
return v___x_1120_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_1121_, lean_object* v_x_1122_, lean_object* v_x_1123_){
_start:
{
size_t v_x_1806__boxed_1124_; lean_object* v_res_1125_; 
v_x_1806__boxed_1124_ = lean_unbox_usize(v_x_1122_);
lean_dec(v_x_1122_);
v_res_1125_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg(v_x_1121_, v_x_1806__boxed_1124_, v_x_1123_);
lean_dec_ref(v_x_1123_);
lean_dec_ref(v_x_1121_);
return v_res_1125_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg(lean_object* v_x_1126_, lean_object* v_x_1127_){
_start:
{
size_t v___x_1128_; size_t v___x_1129_; size_t v___x_1130_; uint64_t v___x_1131_; size_t v___x_1132_; lean_object* v___x_1133_; 
v___x_1128_ = lean_ptr_addr(v_x_1127_);
v___x_1129_ = ((size_t)3ULL);
v___x_1130_ = lean_usize_shift_right(v___x_1128_, v___x_1129_);
v___x_1131_ = lean_usize_to_uint64(v___x_1130_);
v___x_1132_ = lean_uint64_to_usize(v___x_1131_);
v___x_1133_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg(v_x_1126_, v___x_1132_, v_x_1127_);
return v___x_1133_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg___boxed(lean_object* v_x_1134_, lean_object* v_x_1135_){
_start:
{
lean_object* v_res_1136_; 
v_res_1136_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg(v_x_1134_, v_x_1135_);
lean_dec_ref(v_x_1135_);
lean_dec_ref(v_x_1134_);
return v_res_1136_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classifyModule_x3f(lean_object* v_type_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_, lean_object* v_a_1142_, lean_object* v_a_1143_){
_start:
{
lean_object* v___x_1145_; 
v___x_1145_ = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_1139_, v_a_1142_);
if (lean_ptr_tag(v___x_1145_) == 0)
{
lean_object* v_a_1146_; lean_object* v___x_1148_; uint8_t v_isShared_1149_; uint8_t v_isSharedCheck_1177_; 
v_a_1146_ = lean_ctor_get(v___x_1145_, 0);
v_isSharedCheck_1177_ = !lean_is_exclusive(v___x_1145_);
if (v_isSharedCheck_1177_ == 0)
{
v___x_1148_ = v___x_1145_;
v_isShared_1149_ = v_isSharedCheck_1177_;
goto v_resetjp_1147_;
}
else
{
lean_inc(v_a_1146_);
lean_dec(v___x_1145_);
v___x_1148_ = lean_box(0);
v_isShared_1149_ = v_isSharedCheck_1177_;
goto v_resetjp_1147_;
}
v_resetjp_1147_:
{
lean_object* v_typeModuleClassify_1150_; lean_object* v___x_1151_; 
v_typeModuleClassify_1150_ = lean_ctor_get(v_a_1146_, 9);
lean_inc_ref(v_typeModuleClassify_1150_);
lean_dec(v_a_1146_);
v___x_1151_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg(v_typeModuleClassify_1150_, v_type_1137_);
lean_dec_ref(v_typeModuleClassify_1150_);
if (lean_obj_tag(v___x_1151_) == 1)
{
lean_object* v_val_1152_; lean_object* v___x_1154_; 
lean_dec_ref(v_type_1137_);
v_val_1152_ = lean_ctor_get(v___x_1151_, 0);
lean_inc(v_val_1152_);
lean_dec_ref_known(v___x_1151_, 1);
if (v_isShared_1149_ == 0)
{
lean_ctor_set(v___x_1148_, 0, v_val_1152_);
v___x_1154_ = v___x_1148_;
goto v_reusejp_1153_;
}
else
{
lean_object* v_reuseFailAlloc_1155_; 
v_reuseFailAlloc_1155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1155_, 0, v_val_1152_);
v___x_1154_ = v_reuseFailAlloc_1155_;
goto v_reusejp_1153_;
}
v_reusejp_1153_:
{
return v___x_1154_;
}
}
else
{
lean_object* v___x_1156_; 
lean_dec(v___x_1151_);
lean_del_object(v___x_1148_);
lean_inc_ref(v_type_1137_);
v___x_1156_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f(v_type_1137_, v_a_1138_, v_a_1139_, v_a_1140_, v_a_1141_, v_a_1142_, v_a_1143_);
if (lean_ptr_tag(v___x_1156_) == 0)
{
lean_object* v_a_1157_; lean_object* v___f_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; 
v_a_1157_ = lean_ctor_get(v___x_1156_, 0);
lean_inc_n(v_a_1157_, 2);
lean_dec_ref_known(v___x_1156_, 1);
v___f_1158_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_classifyModule_x3f___lam__0), 3, 2);
lean_closure_set(v___f_1158_, 0, v_type_1137_);
lean_closure_set(v___f_1158_, 1, v_a_1157_);
v___x_1159_ = l_Lean_Meta_Sym_Arith_arithExt;
v___x_1160_ = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_1159_, v___f_1158_, v_a_1139_);
if (lean_ptr_tag(v___x_1160_) == 0)
{
lean_object* v___x_1162_; uint8_t v_isShared_1163_; uint8_t v_isSharedCheck_1167_; 
v_isSharedCheck_1167_ = !lean_is_exclusive(v___x_1160_);
if (v_isSharedCheck_1167_ == 0)
{
lean_object* v_unused_1168_; 
v_unused_1168_ = lean_ctor_get(v___x_1160_, 0);
lean_dec(v_unused_1168_);
v___x_1162_ = v___x_1160_;
v_isShared_1163_ = v_isSharedCheck_1167_;
goto v_resetjp_1161_;
}
else
{
lean_dec(v___x_1160_);
v___x_1162_ = lean_box(0);
v_isShared_1163_ = v_isSharedCheck_1167_;
goto v_resetjp_1161_;
}
v_resetjp_1161_:
{
lean_object* v___x_1165_; 
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 0, v_a_1157_);
v___x_1165_ = v___x_1162_;
goto v_reusejp_1164_;
}
else
{
lean_object* v_reuseFailAlloc_1166_; 
v_reuseFailAlloc_1166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1166_, 0, v_a_1157_);
v___x_1165_ = v_reuseFailAlloc_1166_;
goto v_reusejp_1164_;
}
v_reusejp_1164_:
{
return v___x_1165_;
}
}
}
else
{
lean_object* v_a_1169_; lean_object* v___x_1171_; uint8_t v_isShared_1172_; uint8_t v_isSharedCheck_1176_; 
lean_dec(v_a_1157_);
v_a_1169_ = lean_ctor_get(v___x_1160_, 0);
v_isSharedCheck_1176_ = !lean_is_exclusive(v___x_1160_);
if (v_isSharedCheck_1176_ == 0)
{
v___x_1171_ = v___x_1160_;
v_isShared_1172_ = v_isSharedCheck_1176_;
goto v_resetjp_1170_;
}
else
{
lean_inc(v_a_1169_);
lean_dec(v___x_1160_);
v___x_1171_ = lean_box(0);
v_isShared_1172_ = v_isSharedCheck_1176_;
goto v_resetjp_1170_;
}
v_resetjp_1170_:
{
lean_object* v___x_1174_; 
if (v_isShared_1172_ == 0)
{
v___x_1174_ = v___x_1171_;
goto v_reusejp_1173_;
}
else
{
lean_object* v_reuseFailAlloc_1175_; 
v_reuseFailAlloc_1175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1175_, 0, v_a_1169_);
v___x_1174_ = v_reuseFailAlloc_1175_;
goto v_reusejp_1173_;
}
v_reusejp_1173_:
{
return v___x_1174_;
}
}
}
}
else
{
lean_dec_ref(v_type_1137_);
return v___x_1156_;
}
}
}
}
else
{
lean_object* v_a_1178_; lean_object* v___x_1180_; uint8_t v_isShared_1181_; uint8_t v_isSharedCheck_1185_; 
lean_dec_ref(v_type_1137_);
v_a_1178_ = lean_ctor_get(v___x_1145_, 0);
v_isSharedCheck_1185_ = !lean_is_exclusive(v___x_1145_);
if (v_isSharedCheck_1185_ == 0)
{
v___x_1180_ = v___x_1145_;
v_isShared_1181_ = v_isSharedCheck_1185_;
goto v_resetjp_1179_;
}
else
{
lean_inc(v_a_1178_);
lean_dec(v___x_1145_);
v___x_1180_ = lean_box(0);
v_isShared_1181_ = v_isSharedCheck_1185_;
goto v_resetjp_1179_;
}
v_resetjp_1179_:
{
lean_object* v___x_1183_; 
if (v_isShared_1181_ == 0)
{
v___x_1183_ = v___x_1180_;
goto v_reusejp_1182_;
}
else
{
lean_object* v_reuseFailAlloc_1184_; 
v_reuseFailAlloc_1184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1184_, 0, v_a_1178_);
v___x_1183_ = v_reuseFailAlloc_1184_;
goto v_reusejp_1182_;
}
v_reusejp_1182_:
{
return v___x_1183_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classifyModule_x3f___boxed(lean_object* v_type_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_){
_start:
{
lean_object* v_res_1194_; 
v_res_1194_ = l_Lean_Meta_Sym_Arith_classifyModule_x3f(v_type_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_);
lean_dec(v_a_1192_);
lean_dec_ref(v_a_1191_);
lean_dec(v_a_1190_);
lean_dec_ref(v_a_1189_);
lean_dec(v_a_1188_);
lean_dec_ref(v_a_1187_);
return v_res_1194_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0(lean_object* v_00_u03b2_1195_, lean_object* v_x_1196_, lean_object* v_x_1197_){
_start:
{
lean_object* v___x_1198_; 
v___x_1198_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg(v_x_1196_, v_x_1197_);
return v___x_1198_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___boxed(lean_object* v_00_u03b2_1199_, lean_object* v_x_1200_, lean_object* v_x_1201_){
_start:
{
lean_object* v_res_1202_; 
v_res_1202_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0(v_00_u03b2_1199_, v_x_1200_, v_x_1201_);
lean_dec_ref(v_x_1201_);
lean_dec_ref(v_x_1200_);
return v_res_1202_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1(lean_object* v_00_u03b2_1203_, lean_object* v_x_1204_, lean_object* v_x_1205_, lean_object* v_x_1206_){
_start:
{
lean_object* v___x_1207_; 
v___x_1207_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1___redArg(v_x_1204_, v_x_1205_, v_x_1206_);
return v___x_1207_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0(lean_object* v_00_u03b2_1208_, lean_object* v_x_1209_, size_t v_x_1210_, lean_object* v_x_1211_){
_start:
{
lean_object* v___x_1212_; 
v___x_1212_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg(v_x_1209_, v_x_1210_, v_x_1211_);
return v___x_1212_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1213_, lean_object* v_x_1214_, lean_object* v_x_1215_, lean_object* v_x_1216_){
_start:
{
size_t v_x_1976__boxed_1217_; lean_object* v_res_1218_; 
v_x_1976__boxed_1217_ = lean_unbox_usize(v_x_1215_);
lean_dec(v_x_1215_);
v_res_1218_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0(v_00_u03b2_1213_, v_x_1214_, v_x_1976__boxed_1217_, v_x_1216_);
lean_dec_ref(v_x_1216_);
lean_dec_ref(v_x_1214_);
return v_res_1218_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2(lean_object* v_00_u03b2_1219_, lean_object* v_x_1220_, size_t v_x_1221_, size_t v_x_1222_, lean_object* v_x_1223_, lean_object* v_x_1224_){
_start:
{
lean_object* v___x_1225_; 
v___x_1225_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(v_x_1220_, v_x_1221_, v_x_1222_, v_x_1223_, v_x_1224_);
return v___x_1225_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1226_, lean_object* v_x_1227_, lean_object* v_x_1228_, lean_object* v_x_1229_, lean_object* v_x_1230_, lean_object* v_x_1231_){
_start:
{
size_t v_x_1987__boxed_1232_; size_t v_x_1988__boxed_1233_; lean_object* v_res_1234_; 
v_x_1987__boxed_1232_ = lean_unbox_usize(v_x_1228_);
lean_dec(v_x_1228_);
v_x_1988__boxed_1233_ = lean_unbox_usize(v_x_1229_);
lean_dec(v_x_1229_);
v_res_1234_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2(v_00_u03b2_1226_, v_x_1227_, v_x_1987__boxed_1232_, v_x_1988__boxed_1233_, v_x_1230_, v_x_1231_);
return v_res_1234_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1235_, lean_object* v_keys_1236_, lean_object* v_vals_1237_, lean_object* v_heq_1238_, lean_object* v_i_1239_, lean_object* v_k_1240_){
_start:
{
lean_object* v___x_1241_; 
v___x_1241_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1236_, v_vals_1237_, v_i_1239_, v_k_1240_);
return v___x_1241_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1242_, lean_object* v_keys_1243_, lean_object* v_vals_1244_, lean_object* v_heq_1245_, lean_object* v_i_1246_, lean_object* v_k_1247_){
_start:
{
lean_object* v_res_1248_; 
v_res_1248_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1(v_00_u03b2_1242_, v_keys_1243_, v_vals_1244_, v_heq_1245_, v_i_1246_, v_k_1247_);
lean_dec_ref(v_k_1247_);
lean_dec_ref(v_vals_1244_);
lean_dec_ref(v_keys_1243_);
return v_res_1248_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1249_, lean_object* v_n_1250_, lean_object* v_k_1251_, lean_object* v_v_1252_){
_start:
{
lean_object* v___x_1253_; 
v___x_1253_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4___redArg(v_n_1250_, v_k_1251_, v_v_1252_);
return v___x_1253_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_1254_, size_t v_depth_1255_, lean_object* v_keys_1256_, lean_object* v_vals_1257_, lean_object* v_heq_1258_, lean_object* v_i_1259_, lean_object* v_entries_1260_){
_start:
{
lean_object* v___x_1261_; 
v___x_1261_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___redArg(v_depth_1255_, v_keys_1256_, v_vals_1257_, v_i_1259_, v_entries_1260_);
return v___x_1261_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1262_, lean_object* v_depth_1263_, lean_object* v_keys_1264_, lean_object* v_vals_1265_, lean_object* v_heq_1266_, lean_object* v_i_1267_, lean_object* v_entries_1268_){
_start:
{
size_t v_depth_boxed_1269_; lean_object* v_res_1270_; 
v_depth_boxed_1269_ = lean_unbox_usize(v_depth_1263_);
lean_dec(v_depth_1263_);
v_res_1270_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5(v_00_u03b2_1262_, v_depth_boxed_1269_, v_keys_1264_, v_vals_1265_, v_heq_1266_, v_i_1267_, v_entries_1268_);
lean_dec_ref(v_vals_1265_);
lean_dec_ref(v_keys_1264_);
return v_res_1270_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_1271_, lean_object* v_x_1272_, lean_object* v_x_1273_, lean_object* v_x_1274_, lean_object* v_x_1275_){
_start:
{
lean_object* v___x_1276_; 
v___x_1276_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4_spec__5___redArg(v_x_1272_, v_x_1273_, v_x_1274_, v_x_1275_);
return v___x_1276_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength(lean_object* v_x_1277_){
_start:
{
if (!lean_is_scalar(v_x_1277_))
{
lean_object* v_p_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; 
v_p_1279_ = lean_ctor_get(v_x_1277_, 2);
v___x_1280_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength(v_p_1279_);
v___x_1281_ = lean_unsigned_to_nat(1u);
v___x_1282_ = lean_nat_add(v___x_1280_, v___x_1281_);
lean_dec(v___x_1280_);
return v___x_1282_;
}
else
{
lean_object* v___x_1278_; 
v___x_1278_ = lean_unsigned_to_nat(0u);
return v___x_1278_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength___boxed(lean_object* v_x_1283_){
_start:
{
lean_object* v_res_1284_; 
v_res_1284_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength(v_x_1283_);
lean_dec(v_x_1283_);
return v_res_1284_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults(lean_object* v_e_1293_, lean_object* v_e_u2081_1294_, lean_object* v_r_u2081_1295_, lean_object* v_r_u2082_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_){
_start:
{
if (lean_ptr_tag(v_r_u2081_1295_) == 0)
{
lean_dec_ref(v_e_u2081_1294_);
lean_dec_ref(v_e_1293_);
if (lean_ptr_tag(v_r_u2082_1296_) == 0)
{
uint8_t v_contextDependent_1304_; uint8_t v_done_1305_; uint8_t v_contextDependent_1306_; lean_object* v___x_1308_; uint8_t v_isShared_1309_; uint8_t v_isSharedCheck_1316_; 
v_contextDependent_1304_ = lean_ctor_get_uint8(v_r_u2081_1295_, 1);
lean_dec_ref_known(v_r_u2081_1295_, 0);
v_done_1305_ = lean_ctor_get_uint8(v_r_u2082_1296_, 0);
v_contextDependent_1306_ = lean_ctor_get_uint8(v_r_u2082_1296_, 1);
v_isSharedCheck_1316_ = !lean_is_exclusive(v_r_u2082_1296_);
if (v_isSharedCheck_1316_ == 0)
{
v___x_1308_ = v_r_u2082_1296_;
v_isShared_1309_ = v_isSharedCheck_1316_;
goto v_resetjp_1307_;
}
else
{
lean_dec(v_r_u2082_1296_);
v___x_1308_ = lean_box(0);
v_isShared_1309_ = v_isSharedCheck_1316_;
goto v_resetjp_1307_;
}
v_resetjp_1307_:
{
uint8_t v___y_1311_; 
if (v_contextDependent_1304_ == 0)
{
v___y_1311_ = v_contextDependent_1306_;
goto v___jp_1310_;
}
else
{
v___y_1311_ = v_contextDependent_1304_;
goto v___jp_1310_;
}
v___jp_1310_:
{
lean_object* v___x_1313_; 
if (v_isShared_1309_ == 0)
{
v___x_1313_ = v___x_1308_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1315_; 
v_reuseFailAlloc_1315_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v_reuseFailAlloc_1315_, 0, v_done_1305_);
v___x_1313_ = v_reuseFailAlloc_1315_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
lean_object* v___x_1314_; 
lean_ctor_set_uint8(v___x_1313_, 1, v___y_1311_);
v___x_1314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1314_, 0, v___x_1313_);
return v___x_1314_;
}
}
}
}
else
{
uint8_t v_contextDependent_1317_; lean_object* v_e_x27_1318_; lean_object* v_proof_1319_; uint8_t v_done_1320_; uint8_t v_contextDependent_1321_; lean_object* v___x_1323_; uint8_t v_isShared_1324_; uint8_t v_isSharedCheck_1331_; 
v_contextDependent_1317_ = lean_ctor_get_uint8(v_r_u2081_1295_, 1);
lean_dec_ref_known(v_r_u2081_1295_, 0);
v_e_x27_1318_ = lean_ctor_get(v_r_u2082_1296_, 0);
v_proof_1319_ = lean_ctor_get(v_r_u2082_1296_, 1);
v_done_1320_ = lean_ctor_get_uint8(v_r_u2082_1296_, sizeof(void*)*2);
v_contextDependent_1321_ = lean_ctor_get_uint8(v_r_u2082_1296_, sizeof(void*)*2 + 1);
v_isSharedCheck_1331_ = !lean_is_exclusive(v_r_u2082_1296_);
if (v_isSharedCheck_1331_ == 0)
{
v___x_1323_ = v_r_u2082_1296_;
v_isShared_1324_ = v_isSharedCheck_1331_;
goto v_resetjp_1322_;
}
else
{
lean_inc(v_proof_1319_);
lean_inc(v_e_x27_1318_);
lean_dec(v_r_u2082_1296_);
v___x_1323_ = lean_box(0);
v_isShared_1324_ = v_isSharedCheck_1331_;
goto v_resetjp_1322_;
}
v_resetjp_1322_:
{
uint8_t v___y_1326_; 
if (v_contextDependent_1317_ == 0)
{
v___y_1326_ = v_contextDependent_1321_;
goto v___jp_1325_;
}
else
{
v___y_1326_ = v_contextDependent_1317_;
goto v___jp_1325_;
}
v___jp_1325_:
{
lean_object* v___x_1328_; 
if (v_isShared_1324_ == 0)
{
v___x_1328_ = v___x_1323_;
goto v_reusejp_1327_;
}
else
{
lean_object* v_reuseFailAlloc_1330_; 
v_reuseFailAlloc_1330_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1330_, 0, v_e_x27_1318_);
lean_ctor_set(v_reuseFailAlloc_1330_, 1, v_proof_1319_);
lean_ctor_set_uint8(v_reuseFailAlloc_1330_, sizeof(void*)*2, v_done_1320_);
v___x_1328_ = v_reuseFailAlloc_1330_;
goto v_reusejp_1327_;
}
v_reusejp_1327_:
{
lean_object* v___x_1329_; 
lean_ctor_set_uint8(v___x_1328_, sizeof(void*)*2 + 1, v___y_1326_);
v___x_1329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1329_, 0, v___x_1328_);
return v___x_1329_;
}
}
}
}
}
else
{
if (lean_ptr_tag(v_r_u2082_1296_) == 0)
{
lean_object* v_proof_1332_; uint8_t v_contextDependent_1333_; lean_object* v___x_1335_; uint8_t v_isShared_1336_; uint8_t v_isSharedCheck_1345_; 
lean_dec_ref(v_e_1293_);
v_proof_1332_ = lean_ctor_get(v_r_u2081_1295_, 1);
v_contextDependent_1333_ = lean_ctor_get_uint8(v_r_u2081_1295_, sizeof(void*)*2 + 1);
v_isSharedCheck_1345_ = !lean_is_exclusive(v_r_u2081_1295_);
if (v_isSharedCheck_1345_ == 0)
{
lean_object* v_unused_1346_; 
v_unused_1346_ = lean_ctor_get(v_r_u2081_1295_, 0);
lean_dec(v_unused_1346_);
v___x_1335_ = v_r_u2081_1295_;
v_isShared_1336_ = v_isSharedCheck_1345_;
goto v_resetjp_1334_;
}
else
{
lean_inc(v_proof_1332_);
lean_dec(v_r_u2081_1295_);
v___x_1335_ = lean_box(0);
v_isShared_1336_ = v_isSharedCheck_1345_;
goto v_resetjp_1334_;
}
v_resetjp_1334_:
{
uint8_t v_done_1337_; uint8_t v_contextDependent_1338_; uint8_t v___y_1340_; 
v_done_1337_ = lean_ctor_get_uint8(v_r_u2082_1296_, 0);
v_contextDependent_1338_ = lean_ctor_get_uint8(v_r_u2082_1296_, 1);
lean_dec_ref_known(v_r_u2082_1296_, 0);
if (v_contextDependent_1333_ == 0)
{
v___y_1340_ = v_contextDependent_1338_;
goto v___jp_1339_;
}
else
{
v___y_1340_ = v_contextDependent_1333_;
goto v___jp_1339_;
}
v___jp_1339_:
{
lean_object* v___x_1342_; 
if (v_isShared_1336_ == 0)
{
lean_ctor_set(v___x_1335_, 0, v_e_u2081_1294_);
v___x_1342_ = v___x_1335_;
goto v_reusejp_1341_;
}
else
{
lean_object* v_reuseFailAlloc_1344_; 
v_reuseFailAlloc_1344_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1344_, 0, v_e_u2081_1294_);
lean_ctor_set(v_reuseFailAlloc_1344_, 1, v_proof_1332_);
v___x_1342_ = v_reuseFailAlloc_1344_;
goto v_reusejp_1341_;
}
v_reusejp_1341_:
{
lean_object* v___x_1343_; 
lean_ctor_set_uint8(v___x_1342_, sizeof(void*)*2, v_done_1337_);
lean_ctor_set_uint8(v___x_1342_, sizeof(void*)*2 + 1, v___y_1340_);
v___x_1343_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1343_, 0, v___x_1342_);
return v___x_1343_;
}
}
}
}
else
{
lean_object* v_proof_1347_; uint8_t v_contextDependent_1348_; lean_object* v_e_x27_1349_; lean_object* v_proof_1350_; uint8_t v_done_1351_; uint8_t v_contextDependent_1352_; lean_object* v___x_1354_; uint8_t v_isShared_1355_; uint8_t v_isSharedCheck_1378_; 
v_proof_1347_ = lean_ctor_get(v_r_u2081_1295_, 1);
lean_inc_ref(v_proof_1347_);
v_contextDependent_1348_ = lean_ctor_get_uint8(v_r_u2081_1295_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_r_u2081_1295_, 2);
v_e_x27_1349_ = lean_ctor_get(v_r_u2082_1296_, 0);
v_proof_1350_ = lean_ctor_get(v_r_u2082_1296_, 1);
v_done_1351_ = lean_ctor_get_uint8(v_r_u2082_1296_, sizeof(void*)*2);
v_contextDependent_1352_ = lean_ctor_get_uint8(v_r_u2082_1296_, sizeof(void*)*2 + 1);
v_isSharedCheck_1378_ = !lean_is_exclusive(v_r_u2082_1296_);
if (v_isSharedCheck_1378_ == 0)
{
v___x_1354_ = v_r_u2082_1296_;
v_isShared_1355_ = v_isSharedCheck_1378_;
goto v_resetjp_1353_;
}
else
{
lean_inc(v_proof_1350_);
lean_inc(v_e_x27_1349_);
lean_dec(v_r_u2082_1296_);
v___x_1354_ = lean_box(0);
v_isShared_1355_ = v_isSharedCheck_1378_;
goto v_resetjp_1353_;
}
v_resetjp_1353_:
{
lean_object* v___x_1356_; 
lean_inc_ref(v_e_x27_1349_);
v___x_1356_ = l_Lean_Meta_Sym_Simp_mkEqTrans(v_e_1293_, v_e_u2081_1294_, v_proof_1347_, v_e_x27_1349_, v_proof_1350_, v_a_1297_, v_a_1298_, v_a_1299_, v_a_1300_, v_a_1301_, v_a_1302_);
if (lean_ptr_tag(v___x_1356_) == 0)
{
lean_object* v_a_1357_; lean_object* v___x_1359_; uint8_t v_isShared_1360_; uint8_t v_isSharedCheck_1369_; 
v_a_1357_ = lean_ctor_get(v___x_1356_, 0);
v_isSharedCheck_1369_ = !lean_is_exclusive(v___x_1356_);
if (v_isSharedCheck_1369_ == 0)
{
v___x_1359_ = v___x_1356_;
v_isShared_1360_ = v_isSharedCheck_1369_;
goto v_resetjp_1358_;
}
else
{
lean_inc(v_a_1357_);
lean_dec(v___x_1356_);
v___x_1359_ = lean_box(0);
v_isShared_1360_ = v_isSharedCheck_1369_;
goto v_resetjp_1358_;
}
v_resetjp_1358_:
{
uint8_t v___y_1362_; 
if (v_contextDependent_1348_ == 0)
{
v___y_1362_ = v_contextDependent_1352_;
goto v___jp_1361_;
}
else
{
v___y_1362_ = v_contextDependent_1348_;
goto v___jp_1361_;
}
v___jp_1361_:
{
lean_object* v___x_1364_; 
if (v_isShared_1355_ == 0)
{
lean_ctor_set(v___x_1354_, 1, v_a_1357_);
v___x_1364_ = v___x_1354_;
goto v_reusejp_1363_;
}
else
{
lean_object* v_reuseFailAlloc_1368_; 
v_reuseFailAlloc_1368_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1368_, 0, v_e_x27_1349_);
lean_ctor_set(v_reuseFailAlloc_1368_, 1, v_a_1357_);
lean_ctor_set_uint8(v_reuseFailAlloc_1368_, sizeof(void*)*2, v_done_1351_);
v___x_1364_ = v_reuseFailAlloc_1368_;
goto v_reusejp_1363_;
}
v_reusejp_1363_:
{
lean_object* v___x_1366_; 
lean_ctor_set_uint8(v___x_1364_, sizeof(void*)*2 + 1, v___y_1362_);
if (v_isShared_1360_ == 0)
{
lean_ctor_set(v___x_1359_, 0, v___x_1364_);
v___x_1366_ = v___x_1359_;
goto v_reusejp_1365_;
}
else
{
lean_object* v_reuseFailAlloc_1367_; 
v_reuseFailAlloc_1367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1367_, 0, v___x_1364_);
v___x_1366_ = v_reuseFailAlloc_1367_;
goto v_reusejp_1365_;
}
v_reusejp_1365_:
{
return v___x_1366_;
}
}
}
}
}
else
{
lean_object* v_a_1370_; lean_object* v___x_1372_; uint8_t v_isShared_1373_; uint8_t v_isSharedCheck_1377_; 
lean_del_object(v___x_1354_);
lean_dec_ref(v_e_x27_1349_);
v_a_1370_ = lean_ctor_get(v___x_1356_, 0);
v_isSharedCheck_1377_ = !lean_is_exclusive(v___x_1356_);
if (v_isSharedCheck_1377_ == 0)
{
v___x_1372_ = v___x_1356_;
v_isShared_1373_ = v_isSharedCheck_1377_;
goto v_resetjp_1371_;
}
else
{
lean_inc(v_a_1370_);
lean_dec(v___x_1356_);
v___x_1372_ = lean_box(0);
v_isShared_1373_ = v_isSharedCheck_1377_;
goto v_resetjp_1371_;
}
v_resetjp_1371_:
{
lean_object* v___x_1375_; 
if (v_isShared_1373_ == 0)
{
v___x_1375_ = v___x_1372_;
goto v_reusejp_1374_;
}
else
{
lean_object* v_reuseFailAlloc_1376_; 
v_reuseFailAlloc_1376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1376_, 0, v_a_1370_);
v___x_1375_ = v_reuseFailAlloc_1376_;
goto v_reusejp_1374_;
}
v_reusejp_1374_:
{
return v___x_1375_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults___boxed(lean_object* v_e_1379_, lean_object* v_e_u2081_1380_, lean_object* v_r_u2081_1381_, lean_object* v_r_u2082_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_, lean_object* v_a_1385_, lean_object* v_a_1386_, lean_object* v_a_1387_, lean_object* v_a_1388_, lean_object* v_a_1389_){
_start:
{
lean_object* v_res_1390_; 
v_res_1390_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults(v_e_1379_, v_e_u2081_1380_, v_r_u2081_1381_, v_r_u2082_1382_, v_a_1383_, v_a_1384_, v_a_1385_, v_a_1386_, v_a_1387_, v_a_1388_);
lean_dec(v_a_1388_);
lean_dec_ref(v_a_1387_);
lean_dec(v_a_1386_);
lean_dec_ref(v_a_1385_);
lean_dec(v_a_1384_);
lean_dec_ref(v_a_1383_);
return v_res_1390_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__0(lean_object* v___x_1391_, lean_object* v_toPure_1392_, lean_object* v_____x_1393_){
_start:
{
lean_object* v_snd_1394_; lean_object* v___x_1396_; uint8_t v_isShared_1397_; uint8_t v_isSharedCheck_1402_; 
v_snd_1394_ = lean_ctor_get(v_____x_1393_, 1);
v_isSharedCheck_1402_ = !lean_is_exclusive(v_____x_1393_);
if (v_isSharedCheck_1402_ == 0)
{
lean_object* v_unused_1403_; 
v_unused_1403_ = lean_ctor_get(v_____x_1393_, 0);
lean_dec(v_unused_1403_);
v___x_1396_ = v_____x_1393_;
v_isShared_1397_ = v_isSharedCheck_1402_;
goto v_resetjp_1395_;
}
else
{
lean_inc(v_snd_1394_);
lean_dec(v_____x_1393_);
v___x_1396_ = lean_box(0);
v_isShared_1397_ = v_isSharedCheck_1402_;
goto v_resetjp_1395_;
}
v_resetjp_1395_:
{
lean_object* v___x_1399_; 
if (v_isShared_1397_ == 0)
{
lean_ctor_set(v___x_1396_, 0, v___x_1391_);
v___x_1399_ = v___x_1396_;
goto v_reusejp_1398_;
}
else
{
lean_object* v_reuseFailAlloc_1401_; 
v_reuseFailAlloc_1401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1401_, 0, v___x_1391_);
lean_ctor_set(v_reuseFailAlloc_1401_, 1, v_snd_1394_);
v___x_1399_ = v_reuseFailAlloc_1401_;
goto v_reusejp_1398_;
}
v_reusejp_1398_:
{
lean_object* v___x_1400_; 
v___x_1400_ = lean_apply_2(v_toPure_1392_, lean_box(0), v___x_1399_);
return v___x_1400_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__1(lean_object* v_toPure_1404_, lean_object* v_e_1405_, lean_object* v___f_1406_, lean_object* v___f_1407_, lean_object* v_toBind_1408_, lean_object* v_____x_1409_){
_start:
{
lean_object* v_fst_1410_; lean_object* v_snd_1411_; lean_object* v___x_1413_; uint8_t v_isShared_1414_; uint8_t v_isSharedCheck_1437_; 
v_fst_1410_ = lean_ctor_get(v_____x_1409_, 0);
v_snd_1411_ = lean_ctor_get(v_____x_1409_, 1);
v_isSharedCheck_1437_ = !lean_is_exclusive(v_____x_1409_);
if (v_isSharedCheck_1437_ == 0)
{
v___x_1413_ = v_____x_1409_;
v_isShared_1414_ = v_isSharedCheck_1437_;
goto v_resetjp_1412_;
}
else
{
lean_inc(v_snd_1411_);
lean_inc(v_fst_1410_);
lean_dec(v_____x_1409_);
v___x_1413_ = lean_box(0);
v_isShared_1414_ = v_isSharedCheck_1437_;
goto v_resetjp_1412_;
}
v_resetjp_1412_:
{
lean_object* v_vars_1415_; lean_object* v_vars_1416_; lean_object* v_varMap_1417_; lean_object* v_one_x3f_1418_; lean_object* v_maxTerms_1419_; lean_object* v___x_1421_; uint8_t v_isShared_1422_; uint8_t v_isSharedCheck_1436_; 
v_vars_1415_ = lean_ctor_get(v_fst_1410_, 0);
lean_inc_ref(v_vars_1415_);
lean_dec(v_fst_1410_);
v_vars_1416_ = lean_ctor_get(v_snd_1411_, 0);
v_varMap_1417_ = lean_ctor_get(v_snd_1411_, 1);
v_one_x3f_1418_ = lean_ctor_get(v_snd_1411_, 2);
v_maxTerms_1419_ = lean_ctor_get(v_snd_1411_, 3);
v_isSharedCheck_1436_ = !lean_is_exclusive(v_snd_1411_);
if (v_isSharedCheck_1436_ == 0)
{
v___x_1421_ = v_snd_1411_;
v_isShared_1422_ = v_isSharedCheck_1436_;
goto v_resetjp_1420_;
}
else
{
lean_inc(v_maxTerms_1419_);
lean_inc(v_one_x3f_1418_);
lean_inc(v_varMap_1417_);
lean_inc(v_vars_1416_);
lean_dec(v_snd_1411_);
v___x_1421_ = lean_box(0);
v_isShared_1422_ = v_isSharedCheck_1436_;
goto v_resetjp_1420_;
}
v_resetjp_1420_:
{
lean_object* v___x_1423_; lean_object* v___f_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1429_; 
v___x_1423_ = lean_array_get_size(v_vars_1415_);
lean_dec_ref(v_vars_1415_);
lean_inc(v_toPure_1404_);
v___f_1424_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1424_, 0, v___x_1423_);
lean_closure_set(v___f_1424_, 1, v_toPure_1404_);
v___x_1425_ = lean_box(0);
lean_inc_ref(v_e_1405_);
v___x_1426_ = lean_array_push(v_vars_1416_, v_e_1405_);
v___x_1427_ = l_Lean_PersistentHashMap_insert___redArg(v___f_1406_, v___f_1407_, v_varMap_1417_, v_e_1405_, v___x_1423_);
if (v_isShared_1422_ == 0)
{
lean_ctor_set(v___x_1421_, 1, v___x_1427_);
lean_ctor_set(v___x_1421_, 0, v___x_1426_);
v___x_1429_ = v___x_1421_;
goto v_reusejp_1428_;
}
else
{
lean_object* v_reuseFailAlloc_1435_; 
v_reuseFailAlloc_1435_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1435_, 0, v___x_1426_);
lean_ctor_set(v_reuseFailAlloc_1435_, 1, v___x_1427_);
lean_ctor_set(v_reuseFailAlloc_1435_, 2, v_one_x3f_1418_);
lean_ctor_set(v_reuseFailAlloc_1435_, 3, v_maxTerms_1419_);
v___x_1429_ = v_reuseFailAlloc_1435_;
goto v_reusejp_1428_;
}
v_reusejp_1428_:
{
lean_object* v___x_1431_; 
if (v_isShared_1414_ == 0)
{
lean_ctor_set(v___x_1413_, 1, v___x_1429_);
lean_ctor_set(v___x_1413_, 0, v___x_1425_);
v___x_1431_ = v___x_1413_;
goto v_reusejp_1430_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v___x_1425_);
lean_ctor_set(v_reuseFailAlloc_1434_, 1, v___x_1429_);
v___x_1431_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1430_;
}
v_reusejp_1430_:
{
lean_object* v___x_1432_; lean_object* v___x_1433_; 
v___x_1432_ = lean_apply_2(v_toPure_1404_, lean_box(0), v___x_1431_);
v___x_1433_ = lean_apply_4(v_toBind_1408_, lean_box(0), lean_box(0), v___x_1432_, v___f_1424_);
return v___x_1433_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__2(lean_object* v___f_1438_, lean_object* v___f_1439_, lean_object* v_e_1440_, lean_object* v_toPure_1441_, lean_object* v_toBind_1442_, lean_object* v___f_1443_, lean_object* v_____x_1444_){
_start:
{
lean_object* v_fst_1445_; lean_object* v_snd_1446_; lean_object* v___x_1448_; uint8_t v_isShared_1449_; uint8_t v_isSharedCheck_1462_; 
v_fst_1445_ = lean_ctor_get(v_____x_1444_, 0);
v_snd_1446_ = lean_ctor_get(v_____x_1444_, 1);
v_isSharedCheck_1462_ = !lean_is_exclusive(v_____x_1444_);
if (v_isSharedCheck_1462_ == 0)
{
v___x_1448_ = v_____x_1444_;
v_isShared_1449_ = v_isSharedCheck_1462_;
goto v_resetjp_1447_;
}
else
{
lean_inc(v_snd_1446_);
lean_inc(v_fst_1445_);
lean_dec(v_____x_1444_);
v___x_1448_ = lean_box(0);
v_isShared_1449_ = v_isSharedCheck_1462_;
goto v_resetjp_1447_;
}
v_resetjp_1447_:
{
lean_object* v_varMap_1450_; lean_object* v___x_1451_; 
v_varMap_1450_ = lean_ctor_get(v_fst_1445_, 1);
lean_inc_ref(v_varMap_1450_);
lean_dec(v_fst_1445_);
v___x_1451_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___f_1438_, v___f_1439_, v_varMap_1450_, v_e_1440_);
lean_dec_ref(v_varMap_1450_);
if (lean_obj_tag(v___x_1451_) == 1)
{
lean_object* v_val_1452_; lean_object* v___x_1454_; 
lean_dec(v___f_1443_);
lean_dec(v_toBind_1442_);
v_val_1452_ = lean_ctor_get(v___x_1451_, 0);
lean_inc(v_val_1452_);
lean_dec_ref_known(v___x_1451_, 1);
if (v_isShared_1449_ == 0)
{
lean_ctor_set(v___x_1448_, 0, v_val_1452_);
v___x_1454_ = v___x_1448_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1456_; 
v_reuseFailAlloc_1456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1456_, 0, v_val_1452_);
lean_ctor_set(v_reuseFailAlloc_1456_, 1, v_snd_1446_);
v___x_1454_ = v_reuseFailAlloc_1456_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
lean_object* v___x_1455_; 
v___x_1455_ = lean_apply_2(v_toPure_1441_, lean_box(0), v___x_1454_);
return v___x_1455_;
}
}
else
{
lean_object* v___x_1458_; 
lean_dec(v___x_1451_);
lean_inc(v_snd_1446_);
if (v_isShared_1449_ == 0)
{
lean_ctor_set(v___x_1448_, 0, v_snd_1446_);
v___x_1458_ = v___x_1448_;
goto v_reusejp_1457_;
}
else
{
lean_object* v_reuseFailAlloc_1461_; 
v_reuseFailAlloc_1461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1461_, 0, v_snd_1446_);
lean_ctor_set(v_reuseFailAlloc_1461_, 1, v_snd_1446_);
v___x_1458_ = v_reuseFailAlloc_1461_;
goto v_reusejp_1457_;
}
v_reusejp_1457_:
{
lean_object* v___x_1459_; lean_object* v___x_1460_; 
v___x_1459_ = lean_apply_2(v_toPure_1441_, lean_box(0), v___x_1458_);
v___x_1460_ = lean_apply_4(v_toBind_1442_, lean_box(0), lean_box(0), v___x_1459_, v___f_1443_);
return v___x_1460_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg(lean_object* v_inst_1465_, lean_object* v_e_1466_, lean_object* v_a_1467_){
_start:
{
lean_object* v_toApplicative_1468_; lean_object* v_toBind_1469_; lean_object* v___x_1471_; uint8_t v_isShared_1472_; uint8_t v_isSharedCheck_1483_; 
v_toApplicative_1468_ = lean_ctor_get(v_inst_1465_, 0);
v_toBind_1469_ = lean_ctor_get(v_inst_1465_, 1);
v_isSharedCheck_1483_ = !lean_is_exclusive(v_inst_1465_);
if (v_isSharedCheck_1483_ == 0)
{
v___x_1471_ = v_inst_1465_;
v_isShared_1472_ = v_isSharedCheck_1483_;
goto v_resetjp_1470_;
}
else
{
lean_inc(v_toBind_1469_);
lean_inc(v_toApplicative_1468_);
lean_dec(v_inst_1465_);
v___x_1471_ = lean_box(0);
v_isShared_1472_ = v_isSharedCheck_1483_;
goto v_resetjp_1470_;
}
v_resetjp_1470_:
{
lean_object* v_toPure_1473_; lean_object* v___f_1474_; lean_object* v___f_1475_; lean_object* v___f_1476_; lean_object* v___f_1477_; lean_object* v___x_1479_; 
v_toPure_1473_ = lean_ctor_get(v_toApplicative_1468_, 1);
lean_inc_n(v_toPure_1473_, 3);
lean_dec_ref(v_toApplicative_1468_);
v___f_1474_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___closed__0));
v___f_1475_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___closed__1));
lean_inc_n(v_toBind_1469_, 2);
lean_inc_ref(v_e_1466_);
v___f_1476_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__1), 6, 5);
lean_closure_set(v___f_1476_, 0, v_toPure_1473_);
lean_closure_set(v___f_1476_, 1, v_e_1466_);
lean_closure_set(v___f_1476_, 2, v___f_1474_);
lean_closure_set(v___f_1476_, 3, v___f_1475_);
lean_closure_set(v___f_1476_, 4, v_toBind_1469_);
v___f_1477_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__2), 7, 6);
lean_closure_set(v___f_1477_, 0, v___f_1474_);
lean_closure_set(v___f_1477_, 1, v___f_1475_);
lean_closure_set(v___f_1477_, 2, v_e_1466_);
lean_closure_set(v___f_1477_, 3, v_toPure_1473_);
lean_closure_set(v___f_1477_, 4, v_toBind_1469_);
lean_closure_set(v___f_1477_, 5, v___f_1476_);
lean_inc_ref(v_a_1467_);
if (v_isShared_1472_ == 0)
{
lean_ctor_set(v___x_1471_, 1, v_a_1467_);
lean_ctor_set(v___x_1471_, 0, v_a_1467_);
v___x_1479_ = v___x_1471_;
goto v_reusejp_1478_;
}
else
{
lean_object* v_reuseFailAlloc_1482_; 
v_reuseFailAlloc_1482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1482_, 0, v_a_1467_);
lean_ctor_set(v_reuseFailAlloc_1482_, 1, v_a_1467_);
v___x_1479_ = v_reuseFailAlloc_1482_;
goto v_reusejp_1478_;
}
v_reusejp_1478_:
{
lean_object* v___x_1480_; lean_object* v___x_1481_; 
v___x_1480_ = lean_apply_2(v_toPure_1473_, lean_box(0), v___x_1479_);
v___x_1481_ = lean_apply_4(v_toBind_1469_, lean_box(0), lean_box(0), v___x_1480_, v___f_1477_);
return v___x_1481_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar(lean_object* v_m_1484_, lean_object* v_inst_1485_, lean_object* v_e_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_){
_start:
{
lean_object* v___x_1489_; 
v___x_1489_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg(v_inst_1485_, v_e_1486_, v_a_1488_);
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___boxed(lean_object* v_m_1490_, lean_object* v_inst_1491_, lean_object* v_e_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_){
_start:
{
lean_object* v_res_1495_; 
v_res_1495_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar(v_m_1490_, v_inst_1491_, v_e_1492_, v_a_1493_, v_a_1494_);
lean_dec_ref(v_a_1493_);
return v_res_1495_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1496_; lean_object* v___x_1497_; 
v___x_1496_ = lean_unsigned_to_nat(1u);
v___x_1497_ = lean_nat_to_int(v___x_1496_);
return v___x_1497_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0(lean_object* v_toApplicative_1498_, lean_object* v_r_1499_, uint8_t v_kept_1500_, lean_object* v_____x_1501_){
_start:
{
lean_object* v_fst_1502_; lean_object* v_snd_1503_; lean_object* v___x_1505_; uint8_t v_isShared_1506_; uint8_t v_isSharedCheck_1517_; 
v_fst_1502_ = lean_ctor_get(v_____x_1501_, 0);
v_snd_1503_ = lean_ctor_get(v_____x_1501_, 1);
v_isSharedCheck_1517_ = !lean_is_exclusive(v_____x_1501_);
if (v_isSharedCheck_1517_ == 0)
{
v___x_1505_ = v_____x_1501_;
v_isShared_1506_ = v_isSharedCheck_1517_;
goto v_resetjp_1504_;
}
else
{
lean_inc(v_snd_1503_);
lean_inc(v_fst_1502_);
lean_dec(v_____x_1501_);
v___x_1505_ = lean_box(0);
v_isShared_1506_ = v_isSharedCheck_1517_;
goto v_resetjp_1504_;
}
v_resetjp_1504_:
{
lean_object* v_toPure_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1514_; 
v_toPure_1507_ = lean_ctor_get(v_toApplicative_1498_, 1);
lean_inc(v_toPure_1507_);
lean_dec_ref(v_toApplicative_1498_);
lean_inc(v_fst_1502_);
v___x_1508_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1508_, 0, v_fst_1502_);
v___x_1509_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_1510_ = lean_box(0);
v___x_1511_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1511_, 0, v___x_1509_);
lean_ctor_set(v___x_1511_, 1, v_fst_1502_);
lean_ctor_set(v___x_1511_, 2, v___x_1510_);
v___x_1512_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1512_, 0, v_r_1499_);
lean_ctor_set(v___x_1512_, 1, v___x_1508_);
lean_ctor_set(v___x_1512_, 2, v___x_1511_);
lean_ctor_set_uint8(v___x_1512_, sizeof(void*)*3, v_kept_1500_);
if (v_isShared_1506_ == 0)
{
lean_ctor_set(v___x_1505_, 0, v___x_1512_);
v___x_1514_ = v___x_1505_;
goto v_reusejp_1513_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v___x_1512_);
lean_ctor_set(v_reuseFailAlloc_1516_, 1, v_snd_1503_);
v___x_1514_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1513_;
}
v_reusejp_1513_:
{
lean_object* v___x_1515_; 
v___x_1515_ = lean_apply_2(v_toPure_1507_, lean_box(0), v___x_1514_);
return v___x_1515_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___boxed(lean_object* v_toApplicative_1518_, lean_object* v_r_1519_, lean_object* v_kept_1520_, lean_object* v_____x_1521_){
_start:
{
uint8_t v_kept_boxed_1522_; lean_object* v_res_1523_; 
v_kept_boxed_1522_ = lean_unbox(v_kept_1520_);
v_res_1523_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0(v_toApplicative_1518_, v_r_1519_, v_kept_boxed_1522_, v_____x_1521_);
return v_res_1523_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(lean_object* v_inst_1524_, lean_object* v_e_u2081_1525_, lean_object* v_r_1526_, uint8_t v_kept_1527_, lean_object* v_a_1528_){
_start:
{
lean_object* v_toApplicative_1529_; lean_object* v_toBind_1530_; lean_object* v___x_1531_; lean_object* v___f_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; 
v_toApplicative_1529_ = lean_ctor_get(v_inst_1524_, 0);
v_toBind_1530_ = lean_ctor_get(v_inst_1524_, 1);
lean_inc(v_toBind_1530_);
v___x_1531_ = lean_box(v_kept_1527_);
lean_inc_ref(v_toApplicative_1529_);
v___f_1532_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1532_, 0, v_toApplicative_1529_);
lean_closure_set(v___f_1532_, 1, v_r_1526_);
lean_closure_set(v___f_1532_, 2, v___x_1531_);
v___x_1533_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg(v_inst_1524_, v_e_u2081_1525_, v_a_1528_);
v___x_1534_ = lean_apply_4(v_toBind_1530_, lean_box(0), lean_box(0), v___x_1533_, v___f_1532_);
return v___x_1534_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___boxed(lean_object* v_inst_1535_, lean_object* v_e_u2081_1536_, lean_object* v_r_1537_, lean_object* v_kept_1538_, lean_object* v_a_1539_){
_start:
{
uint8_t v_kept_boxed_1540_; lean_object* v_res_1541_; 
v_kept_boxed_1540_ = lean_unbox(v_kept_1538_);
v_res_1541_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_1535_, v_e_u2081_1536_, v_r_1537_, v_kept_boxed_1540_, v_a_1539_);
return v_res_1541_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom(lean_object* v_m_1542_, lean_object* v_inst_1543_, lean_object* v_e_u2081_1544_, lean_object* v_r_1545_, uint8_t v_kept_1546_, lean_object* v_a_1547_, lean_object* v_a_1548_){
_start:
{
lean_object* v___x_1549_; 
v___x_1549_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_1543_, v_e_u2081_1544_, v_r_1545_, v_kept_1546_, v_a_1548_);
return v___x_1549_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___boxed(lean_object* v_m_1550_, lean_object* v_inst_1551_, lean_object* v_e_u2081_1552_, lean_object* v_r_1553_, lean_object* v_kept_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_){
_start:
{
uint8_t v_kept_boxed_1557_; lean_object* v_res_1558_; 
v_kept_boxed_1557_ = lean_unbox(v_kept_1554_);
v_res_1558_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom(v_m_1550_, v_inst_1551_, v_e_u2081_1552_, v_r_1553_, v_kept_boxed_1557_, v_a_1555_, v_a_1556_);
lean_dec_ref(v_a_1555_);
return v_res_1558_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__0(lean_object* v_fn_1559_, lean_object* v_toPure_1560_, lean_object* v_____x_1561_){
_start:
{
lean_object* v_fst_1562_; lean_object* v_snd_1563_; lean_object* v___x_1565_; uint8_t v_isShared_1566_; uint8_t v_isSharedCheck_1575_; 
v_fst_1562_ = lean_ctor_get(v_____x_1561_, 0);
v_snd_1563_ = lean_ctor_get(v_____x_1561_, 1);
v_isSharedCheck_1575_ = !lean_is_exclusive(v_____x_1561_);
if (v_isSharedCheck_1575_ == 0)
{
v___x_1565_ = v_____x_1561_;
v_isShared_1566_ = v_isSharedCheck_1575_;
goto v_resetjp_1564_;
}
else
{
lean_inc(v_snd_1563_);
lean_inc(v_fst_1562_);
lean_dec(v_____x_1561_);
v___x_1565_ = lean_box(0);
v_isShared_1566_ = v_isSharedCheck_1575_;
goto v_resetjp_1564_;
}
v_resetjp_1564_:
{
size_t v___x_1567_; size_t v___x_1568_; uint8_t v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1572_; 
v___x_1567_ = lean_ptr_addr(v_fn_1559_);
v___x_1568_ = lean_ptr_addr(v_fst_1562_);
lean_dec(v_fst_1562_);
v___x_1569_ = lean_usize_dec_eq(v___x_1567_, v___x_1568_);
v___x_1570_ = lean_box(v___x_1569_);
if (v_isShared_1566_ == 0)
{
lean_ctor_set(v___x_1565_, 0, v___x_1570_);
v___x_1572_ = v___x_1565_;
goto v_reusejp_1571_;
}
else
{
lean_object* v_reuseFailAlloc_1574_; 
v_reuseFailAlloc_1574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1574_, 0, v___x_1570_);
lean_ctor_set(v_reuseFailAlloc_1574_, 1, v_snd_1563_);
v___x_1572_ = v_reuseFailAlloc_1574_;
goto v_reusejp_1571_;
}
v_reusejp_1571_:
{
lean_object* v___x_1573_; 
v___x_1573_ = lean_apply_2(v_toPure_1560_, lean_box(0), v___x_1572_);
return v___x_1573_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__0___boxed(lean_object* v_fn_1576_, lean_object* v_toPure_1577_, lean_object* v_____x_1578_){
_start:
{
lean_object* v_res_1579_; 
v_res_1579_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__0(v_fn_1576_, v_toPure_1577_, v_____x_1578_);
lean_dec_ref(v_fn_1576_);
return v_res_1579_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__1(lean_object* v_a_1580_, lean_object* v_toPure_1581_, lean_object* v_a_1582_){
_start:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; 
v___x_1583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1583_, 0, v_a_1582_);
lean_ctor_set(v___x_1583_, 1, v_a_1580_);
v___x_1584_ = lean_apply_2(v_toPure_1581_, lean_box(0), v___x_1583_);
return v___x_1584_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(lean_object* v_inst_1585_, lean_object* v_inst_1586_, lean_object* v_fn_1587_, lean_object* v_pre_1588_, lean_object* v_a_1589_){
_start:
{
size_t v___x_1590_; size_t v___x_1591_; uint8_t v___x_1592_; 
v___x_1590_ = lean_ptr_addr(v_fn_1587_);
v___x_1591_ = lean_ptr_addr(v_pre_1588_);
v___x_1592_ = lean_usize_dec_eq(v___x_1590_, v___x_1591_);
if (v___x_1592_ == 0)
{
lean_object* v_toApplicative_1593_; lean_object* v_toBind_1594_; lean_object* v_toPure_1595_; lean_object* v___f_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___f_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; 
v_toApplicative_1593_ = lean_ctor_get(v_inst_1585_, 0);
lean_inc_ref(v_toApplicative_1593_);
v_toBind_1594_ = lean_ctor_get(v_inst_1585_, 1);
lean_inc_n(v_toBind_1594_, 2);
lean_dec_ref(v_inst_1585_);
v_toPure_1595_ = lean_ctor_get(v_toApplicative_1593_, 1);
lean_inc_n(v_toPure_1595_, 2);
lean_dec_ref(v_toApplicative_1593_);
v___f_1596_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1596_, 0, v_fn_1587_);
lean_closure_set(v___f_1596_, 1, v_toPure_1595_);
v___x_1597_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed), 8, 1);
lean_closure_set(v___x_1597_, 0, v_pre_1588_);
v___x_1598_ = lean_apply_2(v_inst_1586_, lean_box(0), v___x_1597_);
v___f_1599_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1599_, 0, v_a_1589_);
lean_closure_set(v___f_1599_, 1, v_toPure_1595_);
v___x_1600_ = lean_apply_4(v_toBind_1594_, lean_box(0), lean_box(0), v___x_1598_, v___f_1599_);
v___x_1601_ = lean_apply_4(v_toBind_1594_, lean_box(0), lean_box(0), v___x_1600_, v___f_1596_);
return v___x_1601_;
}
else
{
lean_object* v_toApplicative_1602_; lean_object* v___x_1604_; uint8_t v_isShared_1605_; uint8_t v_isSharedCheck_1612_; 
lean_dec_ref(v_pre_1588_);
lean_dec_ref(v_fn_1587_);
lean_dec(v_inst_1586_);
v_toApplicative_1602_ = lean_ctor_get(v_inst_1585_, 0);
v_isSharedCheck_1612_ = !lean_is_exclusive(v_inst_1585_);
if (v_isSharedCheck_1612_ == 0)
{
lean_object* v_unused_1613_; 
v_unused_1613_ = lean_ctor_get(v_inst_1585_, 1);
lean_dec(v_unused_1613_);
v___x_1604_ = v_inst_1585_;
v_isShared_1605_ = v_isSharedCheck_1612_;
goto v_resetjp_1603_;
}
else
{
lean_inc(v_toApplicative_1602_);
lean_dec(v_inst_1585_);
v___x_1604_ = lean_box(0);
v_isShared_1605_ = v_isSharedCheck_1612_;
goto v_resetjp_1603_;
}
v_resetjp_1603_:
{
lean_object* v_toPure_1606_; lean_object* v___x_1607_; lean_object* v___x_1609_; 
v_toPure_1606_ = lean_ctor_get(v_toApplicative_1602_, 1);
lean_inc(v_toPure_1606_);
lean_dec_ref(v_toApplicative_1602_);
v___x_1607_ = lean_box(v___x_1592_);
if (v_isShared_1605_ == 0)
{
lean_ctor_set(v___x_1604_, 1, v_a_1589_);
lean_ctor_set(v___x_1604_, 0, v___x_1607_);
v___x_1609_ = v___x_1604_;
goto v_reusejp_1608_;
}
else
{
lean_object* v_reuseFailAlloc_1611_; 
v_reuseFailAlloc_1611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1611_, 0, v___x_1607_);
lean_ctor_set(v_reuseFailAlloc_1611_, 1, v_a_1589_);
v___x_1609_ = v_reuseFailAlloc_1611_;
goto v_reusejp_1608_;
}
v_reusejp_1608_:
{
lean_object* v___x_1610_; 
v___x_1610_ = lean_apply_2(v_toPure_1606_, lean_box(0), v___x_1609_);
return v___x_1610_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst(lean_object* v_m_1614_, lean_object* v_inst_1615_, lean_object* v_inst_1616_, lean_object* v_fn_1617_, lean_object* v_pre_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_){
_start:
{
lean_object* v___x_1621_; 
v___x_1621_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(v_inst_1615_, v_inst_1616_, v_fn_1617_, v_pre_1618_, v_a_1620_);
return v___x_1621_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___boxed(lean_object* v_m_1622_, lean_object* v_inst_1623_, lean_object* v_inst_1624_, lean_object* v_fn_1625_, lean_object* v_pre_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_){
_start:
{
lean_object* v_res_1629_; 
v_res_1629_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst(v_m_1622_, v_inst_1623_, v_inst_1624_, v_fn_1625_, v_pre_1626_, v_a_1627_, v_a_1628_);
lean_dec_ref(v_a_1627_);
return v_res_1629_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__0(lean_object* v_fst_1630_, lean_object* v_toPure_1631_, lean_object* v_____x_1632_){
_start:
{
lean_object* v_snd_1633_; lean_object* v___x_1635_; uint8_t v_isShared_1636_; uint8_t v_isSharedCheck_1641_; 
v_snd_1633_ = lean_ctor_get(v_____x_1632_, 1);
v_isSharedCheck_1641_ = !lean_is_exclusive(v_____x_1632_);
if (v_isSharedCheck_1641_ == 0)
{
lean_object* v_unused_1642_; 
v_unused_1642_ = lean_ctor_get(v_____x_1632_, 0);
lean_dec(v_unused_1642_);
v___x_1635_ = v_____x_1632_;
v_isShared_1636_ = v_isSharedCheck_1641_;
goto v_resetjp_1634_;
}
else
{
lean_inc(v_snd_1633_);
lean_dec(v_____x_1632_);
v___x_1635_ = lean_box(0);
v_isShared_1636_ = v_isSharedCheck_1641_;
goto v_resetjp_1634_;
}
v_resetjp_1634_:
{
lean_object* v___x_1638_; 
if (v_isShared_1636_ == 0)
{
lean_ctor_set(v___x_1635_, 0, v_fst_1630_);
v___x_1638_ = v___x_1635_;
goto v_reusejp_1637_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v_fst_1630_);
lean_ctor_set(v_reuseFailAlloc_1640_, 1, v_snd_1633_);
v___x_1638_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1637_;
}
v_reusejp_1637_:
{
lean_object* v___x_1639_; 
v___x_1639_ = lean_apply_2(v_toPure_1631_, lean_box(0), v___x_1638_);
return v___x_1639_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__1(lean_object* v_toPure_1643_, lean_object* v_toBind_1644_, lean_object* v_____x_1645_){
_start:
{
lean_object* v_snd_1646_; lean_object* v_fst_1647_; lean_object* v___x_1649_; uint8_t v_isShared_1650_; uint8_t v_isSharedCheck_1670_; 
v_snd_1646_ = lean_ctor_get(v_____x_1645_, 1);
v_fst_1647_ = lean_ctor_get(v_____x_1645_, 0);
v_isSharedCheck_1670_ = !lean_is_exclusive(v_____x_1645_);
if (v_isSharedCheck_1670_ == 0)
{
v___x_1649_ = v_____x_1645_;
v_isShared_1650_ = v_isSharedCheck_1670_;
goto v_resetjp_1648_;
}
else
{
lean_inc(v_snd_1646_);
lean_inc(v_fst_1647_);
lean_dec(v_____x_1645_);
v___x_1649_ = lean_box(0);
v_isShared_1650_ = v_isSharedCheck_1670_;
goto v_resetjp_1648_;
}
v_resetjp_1648_:
{
lean_object* v_vars_1651_; lean_object* v_varMap_1652_; lean_object* v_maxTerms_1653_; lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1668_; 
v_vars_1651_ = lean_ctor_get(v_snd_1646_, 0);
v_varMap_1652_ = lean_ctor_get(v_snd_1646_, 1);
v_maxTerms_1653_ = lean_ctor_get(v_snd_1646_, 3);
v_isSharedCheck_1668_ = !lean_is_exclusive(v_snd_1646_);
if (v_isSharedCheck_1668_ == 0)
{
lean_object* v_unused_1669_; 
v_unused_1669_ = lean_ctor_get(v_snd_1646_, 2);
lean_dec(v_unused_1669_);
v___x_1655_ = v_snd_1646_;
v_isShared_1656_ = v_isSharedCheck_1668_;
goto v_resetjp_1654_;
}
else
{
lean_inc(v_maxTerms_1653_);
lean_inc(v_varMap_1652_);
lean_inc(v_vars_1651_);
lean_dec(v_snd_1646_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1668_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v___f_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1661_; 
lean_inc(v_toPure_1643_);
lean_inc(v_fst_1647_);
v___f_1657_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1657_, 0, v_fst_1647_);
lean_closure_set(v___f_1657_, 1, v_toPure_1643_);
v___x_1658_ = lean_box(0);
v___x_1659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1659_, 0, v_fst_1647_);
if (v_isShared_1656_ == 0)
{
lean_ctor_set(v___x_1655_, 2, v___x_1659_);
v___x_1661_ = v___x_1655_;
goto v_reusejp_1660_;
}
else
{
lean_object* v_reuseFailAlloc_1667_; 
v_reuseFailAlloc_1667_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1667_, 0, v_vars_1651_);
lean_ctor_set(v_reuseFailAlloc_1667_, 1, v_varMap_1652_);
lean_ctor_set(v_reuseFailAlloc_1667_, 2, v___x_1659_);
lean_ctor_set(v_reuseFailAlloc_1667_, 3, v_maxTerms_1653_);
v___x_1661_ = v_reuseFailAlloc_1667_;
goto v_reusejp_1660_;
}
v_reusejp_1660_:
{
lean_object* v___x_1663_; 
if (v_isShared_1650_ == 0)
{
lean_ctor_set(v___x_1649_, 1, v___x_1661_);
lean_ctor_set(v___x_1649_, 0, v___x_1658_);
v___x_1663_ = v___x_1649_;
goto v_reusejp_1662_;
}
else
{
lean_object* v_reuseFailAlloc_1666_; 
v_reuseFailAlloc_1666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1666_, 0, v___x_1658_);
lean_ctor_set(v_reuseFailAlloc_1666_, 1, v___x_1661_);
v___x_1663_ = v_reuseFailAlloc_1666_;
goto v_reusejp_1662_;
}
v_reusejp_1662_:
{
lean_object* v___x_1664_; lean_object* v___x_1665_; 
v___x_1664_ = lean_apply_2(v_toPure_1643_, lean_box(0), v___x_1663_);
v___x_1665_ = lean_apply_4(v_toBind_1644_, lean_box(0), lean_box(0), v___x_1664_, v___f_1657_);
return v___x_1665_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2(lean_object* v_snd_1671_, lean_object* v_toPure_1672_, lean_object* v_a_1673_){
_start:
{
lean_object* v___x_1674_; lean_object* v___x_1675_; 
v___x_1674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1674_, 0, v_a_1673_);
lean_ctor_set(v___x_1674_, 1, v_snd_1671_);
v___x_1675_ = lean_apply_2(v_toPure_1672_, lean_box(0), v___x_1674_);
return v___x_1675_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0(void){
_start:
{
lean_object* v___x_1676_; lean_object* v___x_1677_; 
v___x_1676_ = lean_unsigned_to_nat(0u);
v___x_1677_ = lean_nat_to_int(v___x_1676_);
return v___x_1677_;
}
}
static uint8_t _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__1(void){
_start:
{
lean_object* v___x_1678_; lean_object* v___x_1679_; uint8_t v___x_1680_; 
v___x_1678_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_1679_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0);
v___x_1680_ = lean_int_dec_le(v___x_1679_, v___x_1678_);
return v___x_1680_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__2(void){
_start:
{
lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; 
v___x_1681_ = lean_box(0);
v___x_1682_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2);
v___x_1683_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1683_, 0, v___x_1682_);
lean_ctor_set(v___x_1683_, 1, v___x_1681_);
return v___x_1683_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3(void){
_start:
{
lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; 
v___x_1684_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__2, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__2);
v___x_1685_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_1686_ = l_Lean_Expr_const___override(v___x_1685_, v___x_1684_);
return v___x_1686_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6(void){
_start:
{
lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; 
v___x_1690_ = lean_box(0);
v___x_1691_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5));
v___x_1692_ = l_Lean_Expr_const___override(v___x_1691_, v___x_1690_);
return v___x_1692_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9(void){
_start:
{
lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; 
v___x_1697_ = lean_box(0);
v___x_1698_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__8));
v___x_1699_ = l_Lean_Expr_const___override(v___x_1698_, v___x_1697_);
return v___x_1699_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10(void){
_start:
{
lean_object* v___x_1700_; lean_object* v___x_1701_; 
v___x_1700_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_1701_ = lean_int_neg(v___x_1700_);
return v___x_1701_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__11(void){
_start:
{
lean_object* v___x_1702_; lean_object* v___x_1703_; 
v___x_1702_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10);
v___x_1703_ = l_Int_toNat(v___x_1702_);
return v___x_1703_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__12(void){
_start:
{
lean_object* v___x_1704_; lean_object* v___x_1705_; 
v___x_1704_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__11, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__11_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__11);
v___x_1705_ = l_Lean_instToExprInt_mkNat(v___x_1704_);
return v___x_1705_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__13(void){
_start:
{
lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; 
v___x_1706_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__12, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__12_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__12);
v___x_1707_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9);
v___x_1708_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6);
v___x_1709_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3);
v___x_1710_ = l_Lean_mkApp3(v___x_1709_, v___x_1708_, v___x_1707_, v___x_1706_);
return v___x_1710_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__14(void){
_start:
{
lean_object* v___x_1711_; lean_object* v___x_1712_; 
v___x_1711_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_1712_ = l_Int_toNat(v___x_1711_);
return v___x_1712_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__15(void){
_start:
{
lean_object* v___x_1713_; lean_object* v___x_1714_; 
v___x_1713_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__14, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__14_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__14);
v___x_1714_ = l_Lean_instToExprInt_mkNat(v___x_1713_);
return v___x_1714_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__16(void){
_start:
{
lean_object* v___x_1715_; lean_object* v___x_1716_; 
v___x_1715_ = lean_unsigned_to_nat(1u);
v___x_1716_ = l_Lean_mkNatLit(v___x_1715_);
return v___x_1716_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3(lean_object* v_toPure_1717_, lean_object* v_inst_1718_, lean_object* v_toBind_1719_, lean_object* v___f_1720_, uint8_t v_isNat_1721_, lean_object* v_____x_1722_){
_start:
{
lean_object* v_fst_1723_; lean_object* v_snd_1724_; lean_object* v___x_1726_; uint8_t v_isShared_1727_; uint8_t v_isSharedCheck_1745_; 
v_fst_1723_ = lean_ctor_get(v_____x_1722_, 0);
v_snd_1724_ = lean_ctor_get(v_____x_1722_, 1);
v_isSharedCheck_1745_ = !lean_is_exclusive(v_____x_1722_);
if (v_isSharedCheck_1745_ == 0)
{
v___x_1726_ = v_____x_1722_;
v_isShared_1727_ = v_isSharedCheck_1745_;
goto v_resetjp_1725_;
}
else
{
lean_inc(v_snd_1724_);
lean_inc(v_fst_1723_);
lean_dec(v_____x_1722_);
v___x_1726_ = lean_box(0);
v_isShared_1727_ = v_isSharedCheck_1745_;
goto v_resetjp_1725_;
}
v_resetjp_1725_:
{
lean_object* v___y_1729_; lean_object* v_one_x3f_1735_; 
v_one_x3f_1735_ = lean_ctor_get(v_fst_1723_, 2);
lean_inc(v_one_x3f_1735_);
lean_dec(v_fst_1723_);
if (lean_obj_tag(v_one_x3f_1735_) == 1)
{
lean_object* v_val_1736_; lean_object* v___x_1738_; 
lean_dec(v___f_1720_);
lean_dec(v_toBind_1719_);
lean_dec(v_inst_1718_);
v_val_1736_ = lean_ctor_get(v_one_x3f_1735_, 0);
lean_inc(v_val_1736_);
lean_dec_ref_known(v_one_x3f_1735_, 1);
if (v_isShared_1727_ == 0)
{
lean_ctor_set(v___x_1726_, 0, v_val_1736_);
v___x_1738_ = v___x_1726_;
goto v_reusejp_1737_;
}
else
{
lean_object* v_reuseFailAlloc_1740_; 
v_reuseFailAlloc_1740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1740_, 0, v_val_1736_);
lean_ctor_set(v_reuseFailAlloc_1740_, 1, v_snd_1724_);
v___x_1738_ = v_reuseFailAlloc_1740_;
goto v_reusejp_1737_;
}
v_reusejp_1737_:
{
lean_object* v___x_1739_; 
v___x_1739_ = lean_apply_2(v_toPure_1717_, lean_box(0), v___x_1738_);
return v___x_1739_;
}
}
else
{
lean_dec(v_one_x3f_1735_);
lean_del_object(v___x_1726_);
if (v_isNat_1721_ == 0)
{
uint8_t v___x_1741_; 
v___x_1741_ = lean_uint8_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__1, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__1);
if (v___x_1741_ == 0)
{
lean_object* v___x_1742_; 
v___x_1742_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__13, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__13_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__13);
v___y_1729_ = v___x_1742_;
goto v___jp_1728_;
}
else
{
lean_object* v___x_1743_; 
v___x_1743_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__15, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__15_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__15);
v___y_1729_ = v___x_1743_;
goto v___jp_1728_;
}
}
else
{
lean_object* v___x_1744_; 
v___x_1744_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__16, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__16_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__16);
v___y_1729_ = v___x_1744_;
goto v___jp_1728_;
}
}
v___jp_1728_:
{
lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___f_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; 
lean_inc_ref(v___y_1729_);
v___x_1730_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed), 8, 1);
lean_closure_set(v___x_1730_, 0, v___y_1729_);
v___x_1731_ = lean_apply_2(v_inst_1718_, lean_box(0), v___x_1730_);
v___f_1732_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_1732_, 0, v_snd_1724_);
lean_closure_set(v___f_1732_, 1, v_toPure_1717_);
lean_inc(v_toBind_1719_);
v___x_1733_ = lean_apply_4(v_toBind_1719_, lean_box(0), lean_box(0), v___x_1731_, v___f_1732_);
v___x_1734_ = lean_apply_4(v_toBind_1719_, lean_box(0), lean_box(0), v___x_1733_, v___f_1720_);
return v___x_1734_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___boxed(lean_object* v_toPure_1746_, lean_object* v_inst_1747_, lean_object* v_toBind_1748_, lean_object* v___f_1749_, lean_object* v_isNat_1750_, lean_object* v_____x_1751_){
_start:
{
uint8_t v_isNat_boxed_1752_; lean_object* v_res_1753_; 
v_isNat_boxed_1752_ = lean_unbox(v_isNat_1750_);
v_res_1753_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3(v_toPure_1746_, v_inst_1747_, v_toBind_1748_, v___f_1749_, v_isNat_boxed_1752_, v_____x_1751_);
return v_res_1753_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg(lean_object* v_inst_1754_, lean_object* v_inst_1755_, uint8_t v_isNat_1756_, lean_object* v_a_1757_){
_start:
{
lean_object* v_toApplicative_1758_; lean_object* v_toBind_1759_; lean_object* v___x_1761_; uint8_t v_isShared_1762_; uint8_t v_isSharedCheck_1772_; 
v_toApplicative_1758_ = lean_ctor_get(v_inst_1754_, 0);
v_toBind_1759_ = lean_ctor_get(v_inst_1754_, 1);
v_isSharedCheck_1772_ = !lean_is_exclusive(v_inst_1754_);
if (v_isSharedCheck_1772_ == 0)
{
v___x_1761_ = v_inst_1754_;
v_isShared_1762_ = v_isSharedCheck_1772_;
goto v_resetjp_1760_;
}
else
{
lean_inc(v_toBind_1759_);
lean_inc(v_toApplicative_1758_);
lean_dec(v_inst_1754_);
v___x_1761_ = lean_box(0);
v_isShared_1762_ = v_isSharedCheck_1772_;
goto v_resetjp_1760_;
}
v_resetjp_1760_:
{
lean_object* v_toPure_1763_; lean_object* v___f_1764_; lean_object* v___x_1765_; lean_object* v___f_1766_; lean_object* v___x_1768_; 
v_toPure_1763_ = lean_ctor_get(v_toApplicative_1758_, 1);
lean_inc_n(v_toPure_1763_, 3);
lean_dec_ref(v_toApplicative_1758_);
lean_inc_n(v_toBind_1759_, 2);
v___f_1764_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1764_, 0, v_toPure_1763_);
lean_closure_set(v___f_1764_, 1, v_toBind_1759_);
v___x_1765_ = lean_box(v_isNat_1756_);
v___f_1766_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___boxed), 6, 5);
lean_closure_set(v___f_1766_, 0, v_toPure_1763_);
lean_closure_set(v___f_1766_, 1, v_inst_1755_);
lean_closure_set(v___f_1766_, 2, v_toBind_1759_);
lean_closure_set(v___f_1766_, 3, v___f_1764_);
lean_closure_set(v___f_1766_, 4, v___x_1765_);
lean_inc_ref(v_a_1757_);
if (v_isShared_1762_ == 0)
{
lean_ctor_set(v___x_1761_, 1, v_a_1757_);
lean_ctor_set(v___x_1761_, 0, v_a_1757_);
v___x_1768_ = v___x_1761_;
goto v_reusejp_1767_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v_a_1757_);
lean_ctor_set(v_reuseFailAlloc_1771_, 1, v_a_1757_);
v___x_1768_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1767_;
}
v_reusejp_1767_:
{
lean_object* v___x_1769_; lean_object* v___x_1770_; 
v___x_1769_ = lean_apply_2(v_toPure_1763_, lean_box(0), v___x_1768_);
v___x_1770_ = lean_apply_4(v_toBind_1759_, lean_box(0), lean_box(0), v___x_1769_, v___f_1766_);
return v___x_1770_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___boxed(lean_object* v_inst_1773_, lean_object* v_inst_1774_, lean_object* v_isNat_1775_, lean_object* v_a_1776_){
_start:
{
uint8_t v_isNat_boxed_1777_; lean_object* v_res_1778_; 
v_isNat_boxed_1777_ = lean_unbox(v_isNat_1775_);
v_res_1778_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg(v_inst_1773_, v_inst_1774_, v_isNat_boxed_1777_, v_a_1776_);
return v_res_1778_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne(lean_object* v_m_1779_, lean_object* v_inst_1780_, lean_object* v_inst_1781_, uint8_t v_isNat_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_){
_start:
{
lean_object* v___x_1785_; 
v___x_1785_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg(v_inst_1780_, v_inst_1781_, v_isNat_1782_, v_a_1784_);
return v___x_1785_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___boxed(lean_object* v_m_1786_, lean_object* v_inst_1787_, lean_object* v_inst_1788_, lean_object* v_isNat_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_){
_start:
{
uint8_t v_isNat_boxed_1792_; lean_object* v_res_1793_; 
v_isNat_boxed_1792_ = lean_unbox(v_isNat_1789_);
v_res_1793_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne(v_m_1786_, v_inst_1787_, v_inst_1788_, v_isNat_boxed_1792_, v_a_1790_, v_a_1791_);
lean_dec_ref(v_a_1790_);
return v_res_1793_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__0(lean_object* v_toPure_1794_, lean_object* v_val_1795_, lean_object* v_____x_1796_){
_start:
{
lean_object* v_fst_1797_; lean_object* v_snd_1798_; lean_object* v___x_1800_; uint8_t v_isShared_1801_; uint8_t v_isSharedCheck_1811_; 
v_fst_1797_ = lean_ctor_get(v_____x_1796_, 0);
v_snd_1798_ = lean_ctor_get(v_____x_1796_, 1);
v_isSharedCheck_1811_ = !lean_is_exclusive(v_____x_1796_);
if (v_isSharedCheck_1811_ == 0)
{
v___x_1800_ = v_____x_1796_;
v_isShared_1801_ = v_isSharedCheck_1811_;
goto v_resetjp_1799_;
}
else
{
lean_inc(v_snd_1798_);
lean_inc(v_fst_1797_);
lean_dec(v_____x_1796_);
v___x_1800_ = lean_box(0);
v_isShared_1801_ = v_isSharedCheck_1811_;
goto v_resetjp_1799_;
}
v_resetjp_1799_:
{
lean_object* v___y_1803_; uint8_t v___x_1808_; 
v___x_1808_ = lean_unbox(v_fst_1797_);
lean_dec(v_fst_1797_);
if (v___x_1808_ == 0)
{
lean_object* v___x_1809_; 
lean_dec(v_val_1795_);
v___x_1809_ = lean_box(0);
v___y_1803_ = v___x_1809_;
goto v___jp_1802_;
}
else
{
lean_object* v___x_1810_; 
v___x_1810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1810_, 0, v_val_1795_);
v___y_1803_ = v___x_1810_;
goto v___jp_1802_;
}
v___jp_1802_:
{
lean_object* v___x_1805_; 
if (v_isShared_1801_ == 0)
{
lean_ctor_set(v___x_1800_, 0, v___y_1803_);
v___x_1805_ = v___x_1800_;
goto v_reusejp_1804_;
}
else
{
lean_object* v_reuseFailAlloc_1807_; 
v_reuseFailAlloc_1807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1807_, 0, v___y_1803_);
lean_ctor_set(v_reuseFailAlloc_1807_, 1, v_snd_1798_);
v___x_1805_ = v_reuseFailAlloc_1807_;
goto v_reusejp_1804_;
}
v_reusejp_1804_:
{
lean_object* v___x_1806_; 
v___x_1806_ = lean_apply_2(v_toPure_1794_, lean_box(0), v___x_1805_);
return v___x_1806_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1(lean_object* v_a_1812_, lean_object* v_toPure_1813_, uint8_t v_a_1814_){
_start:
{
lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; 
v___x_1815_ = lean_box(v_a_1814_);
v___x_1816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1816_, 0, v___x_1815_);
lean_ctor_set(v___x_1816_, 1, v_a_1812_);
v___x_1817_ = lean_apply_2(v_toPure_1813_, lean_box(0), v___x_1816_);
return v___x_1817_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1___boxed(lean_object* v_a_1818_, lean_object* v_toPure_1819_, lean_object* v_a_1820_){
_start:
{
uint8_t v_a_boxed_1821_; lean_object* v_res_1822_; 
v_a_boxed_1821_ = lean_unbox(v_a_1820_);
v_res_1822_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1(v_a_1818_, v_toPure_1819_, v_a_boxed_1821_);
return v_res_1822_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg(lean_object* v_inst_1826_, lean_object* v_inst_1827_, lean_object* v_e_1828_, lean_object* v_a_1829_){
_start:
{
lean_object* v___y_1831_; lean_object* v___y_1845_; lean_object* v___x_1858_; uint8_t v___x_1859_; 
v___x_1858_ = l_Lean_Expr_cleanupAnnotations(v_e_1828_);
v___x_1859_ = l_Lean_Expr_isApp(v___x_1858_);
if (v___x_1859_ == 0)
{
lean_dec_ref(v___x_1858_);
lean_dec(v_inst_1827_);
v___y_1831_ = v_a_1829_;
goto v___jp_1830_;
}
else
{
lean_object* v___x_1860_; uint8_t v___x_1861_; 
v___x_1860_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1858_);
v___x_1861_ = l_Lean_Expr_isApp(v___x_1860_);
if (v___x_1861_ == 0)
{
lean_dec_ref(v___x_1860_);
lean_dec_ref(v___x_1858_);
lean_dec(v_inst_1827_);
v___y_1831_ = v_a_1829_;
goto v___jp_1830_;
}
else
{
lean_object* v___x_1862_; uint8_t v___x_1863_; 
v___x_1862_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1860_);
v___x_1863_ = l_Lean_Expr_isApp(v___x_1862_);
if (v___x_1863_ == 0)
{
lean_dec_ref(v___x_1862_);
lean_dec_ref(v___x_1860_);
lean_dec_ref(v___x_1858_);
lean_dec(v_inst_1827_);
v___y_1831_ = v_a_1829_;
goto v___jp_1830_;
}
else
{
lean_object* v___x_1864_; lean_object* v___x_1865_; uint8_t v___x_1866_; 
v___x_1864_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1862_);
v___x_1865_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22));
v___x_1866_ = l_Lean_Expr_isConstOf(v___x_1864_, v___x_1865_);
lean_dec_ref(v___x_1864_);
if (v___x_1866_ == 0)
{
lean_dec_ref(v___x_1862_);
lean_dec_ref(v___x_1860_);
lean_dec_ref(v___x_1858_);
lean_dec(v_inst_1827_);
v___y_1831_ = v_a_1829_;
goto v___jp_1830_;
}
else
{
lean_object* v_arg_1867_; 
v_arg_1867_ = lean_ctor_get(v___x_1860_, 1);
lean_inc_ref(v_arg_1867_);
lean_dec_ref(v___x_1860_);
if (lean_ptr_tag(v_arg_1867_) == 9)
{
lean_object* v_a_1868_; 
v_a_1868_ = lean_ctor_get(v_arg_1867_, 0);
lean_inc_ref(v_a_1868_);
lean_dec_ref_known(v_arg_1867_, 1);
if (lean_ptr_tag(v_a_1868_) == 0)
{
lean_object* v_val_1869_; lean_object* v_arg_1870_; lean_object* v_arg_1871_; lean_object* v___x_1872_; uint8_t v___x_1873_; 
v_val_1869_ = lean_ctor_get(v_a_1868_, 0);
lean_inc(v_val_1869_);
lean_dec_ref_known(v_a_1868_, 1);
v_arg_1870_ = lean_ctor_get(v___x_1858_, 1);
lean_inc_ref(v_arg_1870_);
lean_dec_ref(v___x_1858_);
v_arg_1871_ = lean_ctor_get(v___x_1862_, 1);
lean_inc_ref(v_arg_1871_);
lean_dec_ref(v___x_1862_);
v___x_1872_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_1873_ = l_Lean_Expr_isConstOf(v_arg_1871_, v___x_1872_);
if (v___x_1873_ == 0)
{
lean_object* v___x_1874_; uint8_t v___x_1875_; 
v___x_1874_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5));
v___x_1875_ = l_Lean_Expr_isConstOf(v_arg_1871_, v___x_1874_);
lean_dec_ref(v_arg_1871_);
if (v___x_1875_ == 0)
{
lean_object* v_toApplicative_1876_; lean_object* v___x_1878_; uint8_t v_isShared_1879_; uint8_t v_isSharedCheck_1886_; 
lean_dec_ref(v_arg_1870_);
lean_dec(v_val_1869_);
lean_dec(v_inst_1827_);
v_toApplicative_1876_ = lean_ctor_get(v_inst_1826_, 0);
v_isSharedCheck_1886_ = !lean_is_exclusive(v_inst_1826_);
if (v_isSharedCheck_1886_ == 0)
{
lean_object* v_unused_1887_; 
v_unused_1887_ = lean_ctor_get(v_inst_1826_, 1);
lean_dec(v_unused_1887_);
v___x_1878_ = v_inst_1826_;
v_isShared_1879_ = v_isSharedCheck_1886_;
goto v_resetjp_1877_;
}
else
{
lean_inc(v_toApplicative_1876_);
lean_dec(v_inst_1826_);
v___x_1878_ = lean_box(0);
v_isShared_1879_ = v_isSharedCheck_1886_;
goto v_resetjp_1877_;
}
v_resetjp_1877_:
{
lean_object* v_toPure_1880_; lean_object* v___x_1881_; lean_object* v___x_1883_; 
v_toPure_1880_ = lean_ctor_get(v_toApplicative_1876_, 1);
lean_inc(v_toPure_1880_);
lean_dec_ref(v_toApplicative_1876_);
v___x_1881_ = lean_box(0);
if (v_isShared_1879_ == 0)
{
lean_ctor_set(v___x_1878_, 1, v_a_1829_);
lean_ctor_set(v___x_1878_, 0, v___x_1881_);
v___x_1883_ = v___x_1878_;
goto v_reusejp_1882_;
}
else
{
lean_object* v_reuseFailAlloc_1885_; 
v_reuseFailAlloc_1885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1885_, 0, v___x_1881_);
lean_ctor_set(v_reuseFailAlloc_1885_, 1, v_a_1829_);
v___x_1883_ = v_reuseFailAlloc_1885_;
goto v_reusejp_1882_;
}
v_reusejp_1882_:
{
lean_object* v___x_1884_; 
v___x_1884_ = lean_apply_2(v_toPure_1880_, lean_box(0), v___x_1883_);
return v___x_1884_;
}
}
}
else
{
lean_object* v_toApplicative_1888_; lean_object* v_toBind_1889_; lean_object* v_toPure_1890_; lean_object* v___f_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___f_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; 
v_toApplicative_1888_ = lean_ctor_get(v_inst_1826_, 0);
lean_inc_ref(v_toApplicative_1888_);
v_toBind_1889_ = lean_ctor_get(v_inst_1826_, 1);
lean_inc_n(v_toBind_1889_, 2);
lean_dec_ref(v_inst_1826_);
v_toPure_1890_ = lean_ctor_get(v_toApplicative_1888_, 1);
lean_inc_n(v_toPure_1890_, 2);
lean_dec_ref(v_toApplicative_1888_);
v___f_1891_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1891_, 0, v_toPure_1890_);
lean_closure_set(v___f_1891_, 1, v_val_1869_);
v___x_1892_ = lean_alloc_closure((void*)(l_Lean_Meta_Structural_isInstOfNatInt___boxed), 6, 1);
lean_closure_set(v___x_1892_, 0, v_arg_1870_);
v___x_1893_ = lean_apply_2(v_inst_1827_, lean_box(0), v___x_1892_);
v___f_1894_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_1894_, 0, v_a_1829_);
lean_closure_set(v___f_1894_, 1, v_toPure_1890_);
v___x_1895_ = lean_apply_4(v_toBind_1889_, lean_box(0), lean_box(0), v___x_1893_, v___f_1894_);
v___x_1896_ = lean_apply_4(v_toBind_1889_, lean_box(0), lean_box(0), v___x_1895_, v___f_1891_);
return v___x_1896_;
}
}
else
{
lean_object* v_toApplicative_1897_; lean_object* v_toBind_1898_; lean_object* v_toPure_1899_; lean_object* v___f_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___f_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; 
lean_dec_ref(v_arg_1871_);
v_toApplicative_1897_ = lean_ctor_get(v_inst_1826_, 0);
lean_inc_ref(v_toApplicative_1897_);
v_toBind_1898_ = lean_ctor_get(v_inst_1826_, 1);
lean_inc_n(v_toBind_1898_, 2);
lean_dec_ref(v_inst_1826_);
v_toPure_1899_ = lean_ctor_get(v_toApplicative_1897_, 1);
lean_inc_n(v_toPure_1899_, 2);
lean_dec_ref(v_toApplicative_1897_);
v___f_1900_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1900_, 0, v_toPure_1899_);
lean_closure_set(v___f_1900_, 1, v_val_1869_);
v___x_1901_ = lean_alloc_closure((void*)(l_Lean_Meta_Structural_isInstOfNatNat___boxed), 6, 1);
lean_closure_set(v___x_1901_, 0, v_arg_1870_);
v___x_1902_ = lean_apply_2(v_inst_1827_, lean_box(0), v___x_1901_);
v___f_1903_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_1903_, 0, v_a_1829_);
lean_closure_set(v___f_1903_, 1, v_toPure_1899_);
v___x_1904_ = lean_apply_4(v_toBind_1898_, lean_box(0), lean_box(0), v___x_1902_, v___f_1903_);
v___x_1905_ = lean_apply_4(v_toBind_1898_, lean_box(0), lean_box(0), v___x_1904_, v___f_1900_);
return v___x_1905_;
}
}
else
{
lean_dec_ref(v_a_1868_);
lean_dec_ref(v___x_1862_);
lean_dec_ref(v___x_1858_);
lean_dec(v_inst_1827_);
v___y_1845_ = v_a_1829_;
goto v___jp_1844_;
}
}
else
{
lean_dec_ref(v_arg_1867_);
lean_dec_ref(v___x_1862_);
lean_dec_ref(v___x_1858_);
lean_dec(v_inst_1827_);
v___y_1845_ = v_a_1829_;
goto v___jp_1844_;
}
}
}
}
}
v___jp_1830_:
{
lean_object* v_toApplicative_1832_; lean_object* v___x_1834_; uint8_t v_isShared_1835_; uint8_t v_isSharedCheck_1842_; 
v_toApplicative_1832_ = lean_ctor_get(v_inst_1826_, 0);
v_isSharedCheck_1842_ = !lean_is_exclusive(v_inst_1826_);
if (v_isSharedCheck_1842_ == 0)
{
lean_object* v_unused_1843_; 
v_unused_1843_ = lean_ctor_get(v_inst_1826_, 1);
lean_dec(v_unused_1843_);
v___x_1834_ = v_inst_1826_;
v_isShared_1835_ = v_isSharedCheck_1842_;
goto v_resetjp_1833_;
}
else
{
lean_inc(v_toApplicative_1832_);
lean_dec(v_inst_1826_);
v___x_1834_ = lean_box(0);
v_isShared_1835_ = v_isSharedCheck_1842_;
goto v_resetjp_1833_;
}
v_resetjp_1833_:
{
lean_object* v_toPure_1836_; lean_object* v___x_1837_; lean_object* v___x_1839_; 
v_toPure_1836_ = lean_ctor_get(v_toApplicative_1832_, 1);
lean_inc(v_toPure_1836_);
lean_dec_ref(v_toApplicative_1832_);
v___x_1837_ = lean_box(0);
if (v_isShared_1835_ == 0)
{
lean_ctor_set(v___x_1834_, 1, v___y_1831_);
lean_ctor_set(v___x_1834_, 0, v___x_1837_);
v___x_1839_ = v___x_1834_;
goto v_reusejp_1838_;
}
else
{
lean_object* v_reuseFailAlloc_1841_; 
v_reuseFailAlloc_1841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1841_, 0, v___x_1837_);
lean_ctor_set(v_reuseFailAlloc_1841_, 1, v___y_1831_);
v___x_1839_ = v_reuseFailAlloc_1841_;
goto v_reusejp_1838_;
}
v_reusejp_1838_:
{
lean_object* v___x_1840_; 
v___x_1840_ = lean_apply_2(v_toPure_1836_, lean_box(0), v___x_1839_);
return v___x_1840_;
}
}
}
v___jp_1844_:
{
lean_object* v_toApplicative_1846_; lean_object* v___x_1848_; uint8_t v_isShared_1849_; uint8_t v_isSharedCheck_1856_; 
v_toApplicative_1846_ = lean_ctor_get(v_inst_1826_, 0);
v_isSharedCheck_1856_ = !lean_is_exclusive(v_inst_1826_);
if (v_isSharedCheck_1856_ == 0)
{
lean_object* v_unused_1857_; 
v_unused_1857_ = lean_ctor_get(v_inst_1826_, 1);
lean_dec(v_unused_1857_);
v___x_1848_ = v_inst_1826_;
v_isShared_1849_ = v_isSharedCheck_1856_;
goto v_resetjp_1847_;
}
else
{
lean_inc(v_toApplicative_1846_);
lean_dec(v_inst_1826_);
v___x_1848_ = lean_box(0);
v_isShared_1849_ = v_isSharedCheck_1856_;
goto v_resetjp_1847_;
}
v_resetjp_1847_:
{
lean_object* v_toPure_1850_; lean_object* v___x_1851_; lean_object* v___x_1853_; 
v_toPure_1850_ = lean_ctor_get(v_toApplicative_1846_, 1);
lean_inc(v_toPure_1850_);
lean_dec_ref(v_toApplicative_1846_);
v___x_1851_ = lean_box(0);
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 1, v___y_1845_);
lean_ctor_set(v___x_1848_, 0, v___x_1851_);
v___x_1853_ = v___x_1848_;
goto v_reusejp_1852_;
}
else
{
lean_object* v_reuseFailAlloc_1855_; 
v_reuseFailAlloc_1855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1855_, 0, v___x_1851_);
lean_ctor_set(v_reuseFailAlloc_1855_, 1, v___y_1845_);
v___x_1853_ = v_reuseFailAlloc_1855_;
goto v_reusejp_1852_;
}
v_reusejp_1852_:
{
lean_object* v___x_1854_; 
v___x_1854_ = lean_apply_2(v_toPure_1850_, lean_box(0), v___x_1853_);
return v___x_1854_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___boxed(lean_object* v_inst_1906_, lean_object* v_inst_1907_, lean_object* v_e_1908_, lean_object* v_a_1909_){
_start:
{
lean_object* v_res_1910_; 
v_res_1910_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg(v_inst_1906_, v_inst_1907_, v_e_1908_, v_a_1909_);
lean_dec_ref(v_e_1908_);
return v_res_1910_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f(lean_object* v_m_1911_, lean_object* v_inst_1912_, lean_object* v_inst_1913_, lean_object* v_e_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_){
_start:
{
lean_object* v___x_1917_; 
v___x_1917_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg(v_inst_1912_, v_inst_1913_, v_e_1914_, v_a_1916_);
return v___x_1917_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___boxed(lean_object* v_m_1918_, lean_object* v_inst_1919_, lean_object* v_inst_1920_, lean_object* v_e_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_){
_start:
{
lean_object* v_res_1924_; 
v_res_1924_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f(v_m_1918_, v_inst_1919_, v_inst_1920_, v_e_1921_, v_a_1922_, v_a_1923_);
lean_dec_ref(v_a_1922_);
lean_dec_ref(v_e_1921_);
return v_res_1924_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted(lean_object* v_e_1925_){
_start:
{
lean_object* v___x_1926_; lean_object* v___x_1927_; uint8_t v___x_1928_; 
v___x_1926_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31));
v___x_1927_ = lean_unsigned_to_nat(6u);
v___x_1928_ = l_Lean_Expr_isAppOfArity(v_e_1925_, v___x_1926_, v___x_1927_);
if (v___x_1928_ == 0)
{
lean_object* v___x_1929_; uint8_t v___x_1930_; 
v___x_1929_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6));
v___x_1930_ = l_Lean_Expr_isAppOfArity(v_e_1925_, v___x_1929_, v___x_1927_);
if (v___x_1930_ == 0)
{
lean_object* v___x_1931_; lean_object* v___x_1932_; uint8_t v___x_1933_; 
v___x_1931_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_1932_ = lean_unsigned_to_nat(3u);
v___x_1933_ = l_Lean_Expr_isAppOfArity(v_e_1925_, v___x_1931_, v___x_1932_);
if (v___x_1933_ == 0)
{
lean_object* v___x_1934_; uint8_t v___x_1935_; 
v___x_1934_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6));
v___x_1935_ = l_Lean_Expr_isAppOfArity(v_e_1925_, v___x_1934_, v___x_1927_);
if (v___x_1935_ == 0)
{
lean_object* v___x_1936_; uint8_t v___x_1937_; 
v___x_1936_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22));
v___x_1937_ = l_Lean_Expr_isAppOfArity(v_e_1925_, v___x_1936_, v___x_1932_);
if (v___x_1937_ == 0)
{
lean_object* v___x_1938_; lean_object* v___x_1939_; uint8_t v___x_1940_; 
v___x_1938_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__43));
v___x_1939_ = lean_unsigned_to_nat(2u);
v___x_1940_ = l_Lean_Expr_isAppOfArity(v_e_1925_, v___x_1938_, v___x_1939_);
return v___x_1940_;
}
else
{
return v___x_1937_;
}
}
else
{
return v___x_1935_;
}
}
else
{
return v___x_1933_;
}
}
else
{
return v___x_1930_;
}
}
else
{
return v___x_1928_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted___boxed(lean_object* v_e_1941_){
_start:
{
uint8_t v_res_1942_; lean_object* v_r_1943_; 
v_res_1942_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted(v_e_1941_);
lean_dec_ref(v_e_1941_);
v_r_1943_ = lean_box(v_res_1942_);
return v_r_1943_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg(lean_object* v_e_1944_, lean_object* v_fa_1945_, lean_object* v_f_1946_, lean_object* v_a_1947_, lean_object* v_b_1948_, lean_object* v_ra_1949_, lean_object* v_rb_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_, lean_object* v_a_1955_, lean_object* v_a_1956_){
_start:
{
lean_object* v___x_1958_; 
lean_inc_ref(v_fa_1945_);
v___x_1958_ = l_Lean_Meta_Sym_Simp_mkCongrArg___redArg(v_fa_1945_, v_f_1946_, v_a_1947_, v_ra_1949_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_);
if (lean_ptr_tag(v___x_1958_) == 0)
{
lean_object* v_a_1959_; lean_object* v___x_1960_; 
v_a_1959_ = lean_ctor_get(v___x_1958_, 0);
lean_inc(v_a_1959_);
lean_dec_ref_known(v___x_1958_, 1);
v___x_1960_ = l_Lean_Meta_Sym_Simp_mkCongr___redArg(v_e_1944_, v_fa_1945_, v_b_1948_, v_a_1959_, v_rb_1950_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_);
return v___x_1960_;
}
else
{
lean_dec_ref(v_rb_1950_);
lean_dec_ref(v_b_1948_);
lean_dec_ref(v_fa_1945_);
lean_dec_ref(v_e_1944_);
return v___x_1958_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg___boxed(lean_object* v_e_1961_, lean_object* v_fa_1962_, lean_object* v_f_1963_, lean_object* v_a_1964_, lean_object* v_b_1965_, lean_object* v_ra_1966_, lean_object* v_rb_1967_, lean_object* v_a_1968_, lean_object* v_a_1969_, lean_object* v_a_1970_, lean_object* v_a_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_, lean_object* v_a_1974_){
_start:
{
lean_object* v_res_1975_; 
v_res_1975_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg(v_e_1961_, v_fa_1962_, v_f_1963_, v_a_1964_, v_b_1965_, v_ra_1966_, v_rb_1967_, v_a_1968_, v_a_1969_, v_a_1970_, v_a_1971_, v_a_1972_, v_a_1973_);
lean_dec(v_a_1973_);
lean_dec_ref(v_a_1972_);
lean_dec(v_a_1971_);
lean_dec_ref(v_a_1970_);
lean_dec(v_a_1969_);
lean_dec_ref(v_a_1968_);
return v_res_1975_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin(lean_object* v_e_1976_, lean_object* v_fa_1977_, lean_object* v_f_1978_, lean_object* v_a_1979_, lean_object* v_b_1980_, lean_object* v_ra_1981_, lean_object* v_rb_1982_, lean_object* v_h_u2081_1983_, lean_object* v_h_u2082_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_){
_start:
{
lean_object* v___x_1992_; 
v___x_1992_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg(v_e_1976_, v_fa_1977_, v_f_1978_, v_a_1979_, v_b_1980_, v_ra_1981_, v_rb_1982_, v_a_1985_, v_a_1986_, v_a_1987_, v_a_1988_, v_a_1989_, v_a_1990_);
return v___x_1992_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___boxed(lean_object* v_e_1993_, lean_object* v_fa_1994_, lean_object* v_f_1995_, lean_object* v_a_1996_, lean_object* v_b_1997_, lean_object* v_ra_1998_, lean_object* v_rb_1999_, lean_object* v_h_u2081_2000_, lean_object* v_h_u2082_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_, lean_object* v_a_2004_, lean_object* v_a_2005_, lean_object* v_a_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_){
_start:
{
lean_object* v_res_2009_; 
v_res_2009_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin(v_e_1993_, v_fa_1994_, v_f_1995_, v_a_1996_, v_b_1997_, v_ra_1998_, v_rb_1999_, v_h_u2081_2000_, v_h_u2082_2001_, v_a_2002_, v_a_2003_, v_a_2004_, v_a_2005_, v_a_2006_, v_a_2007_);
lean_dec(v_a_2007_);
lean_dec_ref(v_a_2006_);
lean_dec(v_a_2005_);
lean_dec_ref(v_a_2004_);
lean_dec(v_a_2003_);
lean_dec_ref(v_a_2002_);
return v_res_2009_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly_go(lean_object* v_mod_2010_, lean_object* v_term_2011_, lean_object* v_a_2012_){
_start:
{
if (!lean_is_scalar(v_a_2012_))
{
lean_object* v_p_2016_; 
v_p_2016_ = lean_ctor_get(v_a_2012_, 2);
if (lean_obj_tag(v_p_2016_) == 0)
{
lean_object* v_k_2017_; lean_object* v_v_2018_; lean_object* v___x_2019_; 
lean_dec_ref(v_mod_2010_);
v_k_2017_ = lean_ctor_get(v_a_2012_, 0);
lean_inc(v_k_2017_);
v_v_2018_ = lean_ctor_get(v_a_2012_, 1);
lean_inc(v_v_2018_);
lean_dec_ref_known(v_a_2012_, 3);
v___x_2019_ = lean_apply_2(v_term_2011_, v_k_2017_, v_v_2018_);
return v___x_2019_;
}
else
{
lean_object* v_k_2020_; lean_object* v_v_2021_; lean_object* v___x_2022_; lean_object* v_fst_2023_; lean_object* v_snd_2024_; lean_object* v___x_2026_; uint8_t v_isShared_2027_; uint8_t v_isSharedCheck_2043_; 
lean_inc(v_p_2016_);
v_k_2020_ = lean_ctor_get(v_a_2012_, 0);
lean_inc(v_k_2020_);
v_v_2021_ = lean_ctor_get(v_a_2012_, 1);
lean_inc(v_v_2021_);
lean_dec_ref_known(v_a_2012_, 3);
lean_inc_ref(v_term_2011_);
v___x_2022_ = lean_apply_2(v_term_2011_, v_k_2020_, v_v_2021_);
v_fst_2023_ = lean_ctor_get(v___x_2022_, 0);
v_snd_2024_ = lean_ctor_get(v___x_2022_, 1);
v_isSharedCheck_2043_ = !lean_is_exclusive(v___x_2022_);
if (v_isSharedCheck_2043_ == 0)
{
v___x_2026_ = v___x_2022_;
v_isShared_2027_ = v_isSharedCheck_2043_;
goto v_resetjp_2025_;
}
else
{
lean_inc(v_snd_2024_);
lean_inc(v_fst_2023_);
lean_dec(v___x_2022_);
v___x_2026_ = lean_box(0);
v_isShared_2027_ = v_isSharedCheck_2043_;
goto v_resetjp_2025_;
}
v_resetjp_2025_:
{
lean_object* v___x_2028_; lean_object* v_fst_2029_; lean_object* v_snd_2030_; lean_object* v___x_2032_; uint8_t v_isShared_2033_; uint8_t v_isSharedCheck_2042_; 
lean_inc_ref(v_mod_2010_);
v___x_2028_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly_go(v_mod_2010_, v_term_2011_, v_p_2016_);
v_fst_2029_ = lean_ctor_get(v___x_2028_, 0);
v_snd_2030_ = lean_ctor_get(v___x_2028_, 1);
v_isSharedCheck_2042_ = !lean_is_exclusive(v___x_2028_);
if (v_isSharedCheck_2042_ == 0)
{
v___x_2032_ = v___x_2028_;
v_isShared_2033_ = v_isSharedCheck_2042_;
goto v_resetjp_2031_;
}
else
{
lean_inc(v_snd_2030_);
lean_inc(v_fst_2029_);
lean_dec(v___x_2028_);
v___x_2032_ = lean_box(0);
v_isShared_2033_ = v_isSharedCheck_2042_;
goto v_resetjp_2031_;
}
v_resetjp_2031_:
{
lean_object* v_addFn_2034_; lean_object* v___x_2036_; 
v_addFn_2034_ = lean_ctor_get(v_mod_2010_, 4);
lean_inc_ref(v_addFn_2034_);
lean_dec_ref(v_mod_2010_);
if (v_isShared_2027_ == 0)
{
lean_ctor_set_tag(v___x_2026_, 2);
lean_ctor_set(v___x_2026_, 1, v_fst_2029_);
v___x_2036_ = v___x_2026_;
goto v_reusejp_2035_;
}
else
{
lean_object* v_reuseFailAlloc_2041_; 
v_reuseFailAlloc_2041_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2041_, 0, v_fst_2023_);
lean_ctor_set(v_reuseFailAlloc_2041_, 1, v_fst_2029_);
v___x_2036_ = v_reuseFailAlloc_2041_;
goto v_reusejp_2035_;
}
v_reusejp_2035_:
{
lean_object* v___x_2037_; lean_object* v___x_2039_; 
v___x_2037_ = l_Lean_mkAppB(v_addFn_2034_, v_snd_2024_, v_snd_2030_);
if (v_isShared_2033_ == 0)
{
lean_ctor_set(v___x_2032_, 1, v___x_2037_);
lean_ctor_set(v___x_2032_, 0, v___x_2036_);
v___x_2039_ = v___x_2032_;
goto v_reusejp_2038_;
}
else
{
lean_object* v_reuseFailAlloc_2040_; 
v_reuseFailAlloc_2040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2040_, 0, v___x_2036_);
lean_ctor_set(v_reuseFailAlloc_2040_, 1, v___x_2037_);
v___x_2039_ = v_reuseFailAlloc_2040_;
goto v_reusejp_2038_;
}
v_reusejp_2038_:
{
return v___x_2039_;
}
}
}
}
}
}
else
{
lean_object* v_zeroNum_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; 
lean_dec_ref(v_term_2011_);
v_zeroNum_2013_ = lean_ctor_get(v_mod_2010_, 6);
lean_inc_ref(v_zeroNum_2013_);
lean_dec_ref(v_mod_2010_);
v___x_2014_ = lean_box(0);
v___x_2015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2015_, 0, v___x_2014_);
lean_ctor_set(v___x_2015_, 1, v_zeroNum_2013_);
return v___x_2015_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly___lam__0(lean_object* v_mod_2044_, lean_object* v___x_2045_, lean_object* v_vars_2046_, lean_object* v_one_x3f_2047_, lean_object* v_k_2048_, lean_object* v_x_2049_){
_start:
{
lean_object* v_type_2050_; uint8_t v_integers_2051_; lean_object* v_natSMulFn_2052_; lean_object* v_intSMulFn_x3f_2053_; lean_object* v_a_2054_; lean_object* v___y_2056_; lean_object* v___y_2057_; lean_object* v___y_2058_; lean_object* v___y_2062_; lean_object* v___y_2084_; 
v_type_2050_ = lean_ctor_get(v_mod_2044_, 1);
lean_inc_ref(v_type_2050_);
v_integers_2051_ = lean_ctor_get_uint8(v_mod_2044_, sizeof(void*)*11);
v_natSMulFn_2052_ = lean_ctor_get(v_mod_2044_, 5);
lean_inc_ref(v_natSMulFn_2052_);
v_intSMulFn_x3f_2053_ = lean_ctor_get(v_mod_2044_, 10);
lean_inc(v_intSMulFn_x3f_2053_);
lean_dec_ref(v_mod_2044_);
v_a_2054_ = lean_array_get_borrowed(v___x_2045_, v_vars_2046_, v_x_2049_);
if (v_integers_2051_ == 0)
{
lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; 
v___x_2107_ = lean_nat_abs(v_k_2048_);
lean_inc(v_x_2049_);
v___x_2108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2108_, 0, v_x_2049_);
v___x_2109_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2109_, 0, v___x_2107_);
lean_ctor_set(v___x_2109_, 1, v___x_2108_);
v___y_2084_ = v___x_2109_;
goto v___jp_2083_;
}
else
{
lean_object* v___x_2110_; lean_object* v___x_2111_; 
lean_inc(v_x_2049_);
v___x_2110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2110_, 0, v_x_2049_);
lean_inc(v_k_2048_);
v___x_2111_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_2111_, 0, v_k_2048_);
lean_ctor_set(v___x_2111_, 1, v___x_2110_);
v___y_2084_ = v___x_2111_;
goto v___jp_2083_;
}
v___jp_2055_:
{
lean_object* v___x_2059_; lean_object* v___x_2060_; 
lean_inc(v_a_2054_);
v___x_2059_ = l_Lean_mkAppB(v___y_2057_, v___y_2058_, v_a_2054_);
v___x_2060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2060_, 0, v___y_2056_);
lean_ctor_set(v___x_2060_, 1, v___x_2059_);
return v___x_2060_;
}
v___jp_2061_:
{
lean_object* v___x_2063_; uint8_t v___x_2064_; 
v___x_2063_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_2064_ = lean_int_dec_eq(v_k_2048_, v___x_2063_);
if (v___x_2064_ == 0)
{
lean_dec(v_x_2049_);
if (!lean_is_scalar(v_intSMulFn_x3f_2053_))
{
lean_object* v_val_2069_; lean_object* v___x_2070_; uint8_t v___x_2071_; 
lean_dec_ref(v_natSMulFn_2052_);
v_val_2069_ = lean_ctor_get(v_intSMulFn_x3f_2053_, 0);
lean_inc(v_val_2069_);
lean_dec_ref_known(v_intSMulFn_x3f_2053_, 1);
v___x_2070_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0);
v___x_2071_ = lean_int_dec_le(v___x_2070_, v_k_2048_);
if (v___x_2071_ == 0)
{
lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; 
v___x_2072_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3);
v___x_2073_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6);
v___x_2074_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9);
v___x_2075_ = lean_int_neg(v_k_2048_);
lean_dec(v_k_2048_);
v___x_2076_ = l_Int_toNat(v___x_2075_);
lean_dec(v___x_2075_);
v___x_2077_ = l_Lean_instToExprInt_mkNat(v___x_2076_);
v___x_2078_ = l_Lean_mkApp3(v___x_2072_, v___x_2073_, v___x_2074_, v___x_2077_);
v___y_2056_ = v___y_2062_;
v___y_2057_ = v_val_2069_;
v___y_2058_ = v___x_2078_;
goto v___jp_2055_;
}
else
{
lean_object* v___x_2079_; lean_object* v___x_2080_; 
v___x_2079_ = l_Int_toNat(v_k_2048_);
lean_dec(v_k_2048_);
v___x_2080_ = l_Lean_instToExprInt_mkNat(v___x_2079_);
v___y_2056_ = v___y_2062_;
v___y_2057_ = v_val_2069_;
v___y_2058_ = v___x_2080_;
goto v___jp_2055_;
}
}
else
{
lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; 
v___x_2065_ = lean_nat_abs(v_k_2048_);
lean_dec(v_k_2048_);
v___x_2066_ = l_Lean_mkNatLit(v___x_2065_);
lean_inc(v_a_2054_);
v___x_2067_ = l_Lean_mkAppB(v_natSMulFn_2052_, v___x_2066_, v_a_2054_);
v___x_2068_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2068_, 0, v___y_2062_);
lean_ctor_set(v___x_2068_, 1, v___x_2067_);
return v___x_2068_;
}
}
else
{
lean_object* v___x_2081_; lean_object* v___x_2082_; 
lean_dec(v___y_2062_);
lean_dec(v_intSMulFn_x3f_2053_);
lean_dec_ref(v_natSMulFn_2052_);
lean_dec(v_k_2048_);
v___x_2081_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2081_, 0, v_x_2049_);
lean_inc(v_a_2054_);
v___x_2082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2082_, 0, v___x_2081_);
lean_ctor_set(v___x_2082_, 1, v_a_2054_);
return v___x_2082_;
}
}
v___jp_2083_:
{
if (!lean_is_scalar(v_one_x3f_2047_))
{
lean_object* v_val_2085_; size_t v___x_2086_; size_t v___x_2087_; uint8_t v___x_2088_; 
v_val_2085_ = lean_ctor_get(v_one_x3f_2047_, 0);
v___x_2086_ = lean_ptr_addr(v_val_2085_);
v___x_2087_ = lean_ptr_addr(v_a_2054_);
v___x_2088_ = lean_usize_dec_eq(v___x_2086_, v___x_2087_);
if (v___x_2088_ == 0)
{
lean_dec_ref(v_type_2050_);
v___y_2062_ = v___y_2084_;
goto v___jp_2061_;
}
else
{
lean_object* v___x_2089_; uint8_t v___x_2090_; 
lean_dec(v_intSMulFn_x3f_2053_);
lean_dec_ref(v_natSMulFn_2052_);
lean_dec(v_x_2049_);
v___x_2089_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_2090_ = l_Lean_Expr_isConstOf(v_type_2050_, v___x_2089_);
lean_dec_ref(v_type_2050_);
if (v___x_2090_ == 0)
{
lean_object* v___x_2091_; uint8_t v___x_2092_; 
v___x_2091_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0);
v___x_2092_ = lean_int_dec_le(v___x_2091_, v_k_2048_);
if (v___x_2092_ == 0)
{
lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; 
v___x_2093_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3);
v___x_2094_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6);
v___x_2095_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9);
v___x_2096_ = lean_int_neg(v_k_2048_);
lean_dec(v_k_2048_);
v___x_2097_ = l_Int_toNat(v___x_2096_);
lean_dec(v___x_2096_);
v___x_2098_ = l_Lean_instToExprInt_mkNat(v___x_2097_);
v___x_2099_ = l_Lean_mkApp3(v___x_2093_, v___x_2094_, v___x_2095_, v___x_2098_);
v___x_2100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2100_, 0, v___y_2084_);
lean_ctor_set(v___x_2100_, 1, v___x_2099_);
return v___x_2100_;
}
else
{
lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; 
v___x_2101_ = l_Int_toNat(v_k_2048_);
lean_dec(v_k_2048_);
v___x_2102_ = l_Lean_instToExprInt_mkNat(v___x_2101_);
v___x_2103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2103_, 0, v___y_2084_);
lean_ctor_set(v___x_2103_, 1, v___x_2102_);
return v___x_2103_;
}
}
else
{
lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; 
v___x_2104_ = lean_nat_abs(v_k_2048_);
lean_dec(v_k_2048_);
v___x_2105_ = l_Lean_mkNatLit(v___x_2104_);
v___x_2106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2106_, 0, v___y_2084_);
lean_ctor_set(v___x_2106_, 1, v___x_2105_);
return v___x_2106_;
}
}
}
else
{
lean_dec_ref(v_type_2050_);
v___y_2062_ = v___y_2084_;
goto v___jp_2061_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly___lam__0___boxed(lean_object* v_mod_2112_, lean_object* v___x_2113_, lean_object* v_vars_2114_, lean_object* v_one_x3f_2115_, lean_object* v_k_2116_, lean_object* v_x_2117_){
_start:
{
lean_object* v_res_2118_; 
v_res_2118_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly___lam__0(v_mod_2112_, v___x_2113_, v_vars_2114_, v_one_x3f_2115_, v_k_2116_, v_x_2117_);
lean_dec(v_one_x3f_2115_);
lean_dec_ref(v_vars_2114_);
lean_dec_ref(v___x_2113_);
return v_res_2118_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly(lean_object* v_mod_2119_, lean_object* v_vars_2120_, lean_object* v_one_x3f_2121_, lean_object* v_p_2122_){
_start:
{
lean_object* v___x_2123_; lean_object* v_term_2124_; lean_object* v___x_2125_; 
v___x_2123_ = l_Lean_instInhabitedExpr;
lean_inc_ref(v_mod_2119_);
v_term_2124_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly___lam__0___boxed), 6, 4);
lean_closure_set(v_term_2124_, 0, v_mod_2119_);
lean_closure_set(v_term_2124_, 1, v___x_2123_);
lean_closure_set(v_term_2124_, 2, v_vars_2120_);
lean_closure_set(v_term_2124_, 3, v_one_x3f_2121_);
v___x_2125_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly_go(v_mod_2119_, v_term_2124_, v_p_2122_);
return v___x_2125_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__3(void){
_start:
{
lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; 
v___x_2134_ = lean_box(0);
v___x_2135_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__2));
v___x_2136_ = l_Lean_mkConst(v___x_2135_, v___x_2134_);
return v___x_2136_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__6(void){
_start:
{
lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; 
v___x_2144_ = lean_box(0);
v___x_2145_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__5));
v___x_2146_ = l_Lean_mkConst(v___x_2145_, v___x_2144_);
return v___x_2146_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__9(void){
_start:
{
lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; 
v___x_2154_ = lean_box(0);
v___x_2155_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__8));
v___x_2156_ = l_Lean_mkConst(v___x_2155_, v___x_2154_);
return v___x_2156_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__12(void){
_start:
{
lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; 
v___x_2164_ = lean_box(0);
v___x_2165_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__11));
v___x_2166_ = l_Lean_mkConst(v___x_2165_, v___x_2164_);
return v___x_2166_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__14(void){
_start:
{
lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; 
v___x_2173_ = lean_box(0);
v___x_2174_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__13));
v___x_2175_ = l_Lean_mkConst(v___x_2174_, v___x_2173_);
return v___x_2175_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__17(void){
_start:
{
lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; 
v___x_2183_ = lean_box(0);
v___x_2184_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__16));
v___x_2185_ = l_Lean_mkConst(v___x_2184_, v___x_2183_);
return v___x_2185_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__20(void){
_start:
{
lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; 
v___x_2193_ = lean_box(0);
v___x_2194_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__19));
v___x_2195_ = l_Lean_mkConst(v___x_2194_, v___x_2193_);
return v___x_2195_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(lean_object* v_x_2196_){
_start:
{
switch(lean_obj_tag(v_x_2196_))
{
case 0:
{
lean_object* v___x_2197_; 
v___x_2197_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__3);
return v___x_2197_;
}
case 1:
{
lean_object* v_i_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; 
v_i_2198_ = lean_ctor_get(v_x_2196_, 0);
lean_inc(v_i_2198_);
lean_dec_ref_known(v_x_2196_, 1);
v___x_2199_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__6, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__6);
v___x_2200_ = l_Lean_mkRawNatLit(v_i_2198_);
v___x_2201_ = l_Lean_Expr_app___override(v___x_2199_, v___x_2200_);
return v___x_2201_;
}
case 2:
{
lean_object* v_a_2202_; lean_object* v_b_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; 
v_a_2202_ = lean_ctor_get(v_x_2196_, 0);
lean_inc(v_a_2202_);
v_b_2203_ = lean_ctor_get(v_x_2196_, 1);
lean_inc(v_b_2203_);
lean_dec_ref_known(v_x_2196_, 2);
v___x_2204_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__9, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__9_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__9);
v___x_2205_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_2202_);
v___x_2206_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_b_2203_);
v___x_2207_ = l_Lean_mkAppB(v___x_2204_, v___x_2205_, v___x_2206_);
return v___x_2207_;
}
case 3:
{
lean_object* v_a_2208_; lean_object* v_b_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; 
v_a_2208_ = lean_ctor_get(v_x_2196_, 0);
lean_inc(v_a_2208_);
v_b_2209_ = lean_ctor_get(v_x_2196_, 1);
lean_inc(v_b_2209_);
lean_dec_ref_known(v_x_2196_, 2);
v___x_2210_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__12, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__12_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__12);
v___x_2211_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_2208_);
v___x_2212_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_b_2209_);
v___x_2213_ = l_Lean_mkAppB(v___x_2210_, v___x_2211_, v___x_2212_);
return v___x_2213_;
}
case 4:
{
lean_object* v_a_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; 
v_a_2214_ = lean_ctor_get(v_x_2196_, 0);
lean_inc(v_a_2214_);
lean_dec_ref_known(v_x_2196_, 1);
v___x_2215_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__14, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__14_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__14);
v___x_2216_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_2214_);
v___x_2217_ = l_Lean_Expr_app___override(v___x_2215_, v___x_2216_);
return v___x_2217_;
}
case 5:
{
lean_object* v_k_2218_; lean_object* v_a_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; 
v_k_2218_ = lean_ctor_get(v_x_2196_, 0);
lean_inc(v_k_2218_);
v_a_2219_ = lean_ctor_get(v_x_2196_, 1);
lean_inc(v_a_2219_);
lean_dec_ref_known(v_x_2196_, 2);
v___x_2220_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__17, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__17_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__17);
v___x_2221_ = l_Lean_mkRawNatLit(v_k_2218_);
v___x_2222_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_2219_);
v___x_2223_ = l_Lean_mkAppB(v___x_2220_, v___x_2221_, v___x_2222_);
return v___x_2223_;
}
default: 
{
lean_object* v_k_2224_; lean_object* v_a_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; 
v_k_2224_ = lean_ctor_get(v_x_2196_, 0);
lean_inc(v_k_2224_);
v_a_2225_ = lean_ctor_get(v_x_2196_, 1);
lean_inc(v_a_2225_);
lean_dec_ref_known(v_x_2196_, 2);
v___x_2226_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__20, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__20_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__20);
v___x_2227_ = l_Lean_Meta_Sym_Arith_mkIntLitK(v_k_2224_);
lean_dec(v_k_2224_);
v___x_2228_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_2225_);
v___x_2229_ = l_Lean_mkAppB(v___x_2226_, v___x_2227_, v___x_2228_);
return v___x_2229_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__0(lean_object* v___y_2230_){
_start:
{
lean_inc_ref(v___y_2230_);
return v___y_2230_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__0___boxed(lean_object* v___y_2231_){
_start:
{
lean_object* v_res_2232_; 
v_res_2232_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__0(v___y_2231_);
lean_dec_ref(v___y_2231_);
return v_res_2232_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__1(lean_object* v_vars_2233_, lean_object* v_x_2234_){
_start:
{
lean_object* v___x_2235_; 
v___x_2235_ = lean_array_fget_borrowed(v_vars_2233_, v_x_2234_);
lean_inc(v___x_2235_);
return v___x_2235_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__1___boxed(lean_object* v_vars_2236_, lean_object* v_x_2237_){
_start:
{
lean_object* v_res_2238_; 
v_res_2238_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__1(v_vars_2236_, v_x_2237_);
lean_dec(v_x_2237_);
lean_dec_ref(v_vars_2236_);
return v_res_2238_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate(lean_object* v_mod_2255_, lean_object* v_vars_2256_, lean_object* v_lhs_2257_, lean_object* v_rhs_2258_, lean_object* v_lhsRe_2259_, lean_object* v_rhsRe_2260_, lean_object* v_a_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_){
_start:
{
lean_object* v___y_2267_; lean_object* v___y_2268_; lean_object* v_ctx_2287_; lean_object* v___x_2291_; lean_object* v___x_2292_; uint8_t v___x_2293_; 
v___x_2291_ = lean_unsigned_to_nat(0u);
v___x_2292_ = lean_array_get_size(v_vars_2256_);
v___x_2293_ = lean_nat_dec_lt(v___x_2291_, v___x_2292_);
if (v___x_2293_ == 0)
{
lean_object* v_type_2294_; lean_object* v_zeroNum_2295_; lean_object* v___f_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; 
lean_dec_ref(v_vars_2256_);
v_type_2294_ = lean_ctor_get(v_mod_2255_, 1);
v_zeroNum_2295_ = lean_ctor_get(v_mod_2255_, 6);
v___f_2296_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__6));
lean_inc_ref(v_zeroNum_2295_);
v___x_2297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2297_, 0, v_zeroNum_2295_);
lean_inc_ref(v_type_2294_);
v___x_2298_ = l_Lean_RArray_toExpr___redArg(v_type_2294_, v___f_2296_, v___x_2297_, v_a_2261_, v_a_2262_, v_a_2263_, v_a_2264_);
if (lean_ptr_tag(v___x_2298_) == 0)
{
lean_object* v_a_2299_; 
v_a_2299_ = lean_ctor_get(v___x_2298_, 0);
lean_inc(v_a_2299_);
lean_dec_ref_known(v___x_2298_, 1);
v_ctx_2287_ = v_a_2299_;
goto v___jp_2286_;
}
else
{
lean_dec(v_rhsRe_2260_);
lean_dec(v_lhsRe_2259_);
lean_dec_ref(v_rhs_2258_);
lean_dec_ref(v_lhs_2257_);
lean_dec_ref(v_mod_2255_);
return v___x_2298_;
}
}
else
{
lean_object* v_type_2300_; lean_object* v___f_2301_; lean_object* v___f_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; 
v_type_2300_ = lean_ctor_get(v_mod_2255_, 1);
v___f_2301_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2301_, 0, v_vars_2256_);
v___f_2302_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__6));
v___x_2303_ = l_Lean_RArray_ofFn___redArg(v___x_2292_, v___f_2301_);
lean_inc_ref(v_type_2300_);
v___x_2304_ = l_Lean_RArray_toExpr___redArg(v_type_2300_, v___f_2302_, v___x_2303_, v_a_2261_, v_a_2262_, v_a_2263_, v_a_2264_);
if (lean_ptr_tag(v___x_2304_) == 0)
{
lean_object* v_a_2305_; 
v_a_2305_ = lean_ctor_get(v___x_2304_, 0);
lean_inc(v_a_2305_);
lean_dec_ref_known(v___x_2304_, 1);
v_ctx_2287_ = v_a_2305_;
goto v___jp_2286_;
}
else
{
lean_dec(v_rhsRe_2260_);
lean_dec(v_lhsRe_2259_);
lean_dec_ref(v_rhs_2258_);
lean_dec_ref(v_lhs_2257_);
lean_dec_ref(v_mod_2255_);
return v___x_2304_;
}
}
v___jp_2266_:
{
lean_object* v_type_2269_; lean_object* v_u_2270_; lean_object* v_inst_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v_h_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; 
v_type_2269_ = lean_ctor_get(v_mod_2255_, 1);
lean_inc_ref_n(v_type_2269_, 2);
v_u_2270_ = lean_ctor_get(v_mod_2255_, 2);
lean_inc_n(v_u_2270_, 2);
v_inst_2271_ = lean_ctor_get(v_mod_2255_, 3);
lean_inc_ref(v_inst_2271_);
lean_dec_ref(v_mod_2255_);
v___x_2272_ = lean_box(0);
v___x_2273_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2273_, 0, v_u_2270_);
lean_ctor_set(v___x_2273_, 1, v___x_2272_);
lean_inc(v___y_2268_);
v___x_2274_ = l_Lean_mkConst(v___y_2268_, v___x_2273_);
v___x_2275_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_lhsRe_2259_);
v___x_2276_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_rhsRe_2260_);
v___x_2277_ = l_Lean_eagerReflBoolTrue;
v_h_2278_ = l_Lean_mkApp6(v___x_2274_, v_type_2269_, v_inst_2271_, v___y_2267_, v___x_2275_, v___x_2276_, v___x_2277_);
v___x_2279_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__1));
v___x_2280_ = l_Lean_Level_succ___override(v_u_2270_);
v___x_2281_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2281_, 0, v___x_2280_);
lean_ctor_set(v___x_2281_, 1, v___x_2272_);
v___x_2282_ = l_Lean_mkConst(v___x_2279_, v___x_2281_);
v___x_2283_ = l_Lean_mkApp3(v___x_2282_, v_type_2269_, v_lhs_2257_, v_rhs_2258_);
v___x_2284_ = l_Lean_Meta_mkExpectedPropHint(v_h_2278_, v___x_2283_);
v___x_2285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2285_, 0, v___x_2284_);
return v___x_2285_;
}
v___jp_2286_:
{
uint8_t v_integers_2288_; 
v_integers_2288_ = lean_ctor_get_uint8(v_mod_2255_, sizeof(void*)*11);
if (v_integers_2288_ == 0)
{
lean_object* v___x_2289_; 
v___x_2289_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__3));
v___y_2267_ = v_ctx_2287_;
v___y_2268_ = v___x_2289_;
goto v___jp_2266_;
}
else
{
lean_object* v___x_2290_; 
v___x_2290_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__5));
v___y_2267_ = v_ctx_2287_;
v___y_2268_ = v___x_2290_;
goto v___jp_2266_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___boxed(lean_object* v_mod_2306_, lean_object* v_vars_2307_, lean_object* v_lhs_2308_, lean_object* v_rhs_2309_, lean_object* v_lhsRe_2310_, lean_object* v_rhsRe_2311_, lean_object* v_a_2312_, lean_object* v_a_2313_, lean_object* v_a_2314_, lean_object* v_a_2315_, lean_object* v_a_2316_){
_start:
{
lean_object* v_res_2317_; 
v_res_2317_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate(v_mod_2306_, v_vars_2307_, v_lhs_2308_, v_rhs_2309_, v_lhsRe_2310_, v_rhsRe_2311_, v_a_2312_, v_a_2313_, v_a_2314_, v_a_2315_);
lean_dec(v_a_2315_);
lean_dec_ref(v_a_2314_);
lean_dec(v_a_2313_);
lean_dec_ref(v_a_2312_);
return v_res_2317_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__0(lean_object* v_x1_2318_, lean_object* v_x2_2319_, lean_object* v_x3_2320_){
_start:
{
lean_object* v___x_2321_; 
v___x_2321_ = lean_array_push(v_x1_2318_, v_x2_2319_);
return v___x_2321_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__1(lean_object* v___x_2322_, lean_object* v_vars_2323_, lean_object* v_i_2324_, lean_object* v_j_2325_){
_start:
{
lean_object* v___x_2326_; lean_object* v___x_2327_; uint8_t v___x_2328_; 
v___x_2326_ = lean_array_get_borrowed(v___x_2322_, v_vars_2323_, v_j_2325_);
v___x_2327_ = lean_array_get_borrowed(v___x_2322_, v_vars_2323_, v_i_2324_);
v___x_2328_ = lean_expr_lt(v___x_2326_, v___x_2327_);
return v___x_2328_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__1___boxed(lean_object* v___x_2329_, lean_object* v_vars_2330_, lean_object* v_i_2331_, lean_object* v_j_2332_){
_start:
{
uint8_t v_res_2333_; lean_object* v_r_2334_; 
v_res_2333_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__1(v___x_2329_, v_vars_2330_, v_i_2331_, v_j_2332_);
lean_dec(v_j_2332_);
lean_dec(v_i_2331_);
lean_dec_ref(v_vars_2330_);
lean_dec_ref(v___x_2329_);
v_r_2334_ = lean_box(v_res_2333_);
return v_r_2334_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__2(lean_object* v___x_2335_, lean_object* v_vars_2336_, lean_object* v_x_2337_){
_start:
{
lean_object* v___x_2338_; 
v___x_2338_ = lean_array_get_borrowed(v___x_2335_, v_vars_2336_, v_x_2337_);
lean_inc(v___x_2338_);
return v___x_2338_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__2___boxed(lean_object* v___x_2339_, lean_object* v_vars_2340_, lean_object* v_x_2341_){
_start:
{
lean_object* v_res_2342_; 
v_res_2342_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__2(v___x_2339_, v_vars_2340_, v_x_2341_);
lean_dec(v_x_2341_);
lean_dec_ref(v_vars_2340_);
lean_dec_ref(v___x_2339_);
return v_res_2342_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__3(lean_object* v___x_2343_, lean_object* v___f_2344_, lean_object* v_acc_2345_, lean_object* v_l_2346_){
_start:
{
lean_object* v___x_2347_; 
v___x_2347_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_2343_, v___f_2344_, v_acc_2345_, v_l_2346_);
return v___x_2347_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__0(void){
_start:
{
lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; 
v___x_2348_ = lean_box(0);
v___x_2349_ = lean_unsigned_to_nat(16u);
v___x_2350_ = lean_mk_array(v___x_2349_, v___x_2348_);
return v___x_2350_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__1(void){
_start:
{
lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; 
v___x_2351_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__0);
v___x_2352_ = lean_unsigned_to_nat(0u);
v___x_2353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2353_, 0, v___x_2352_);
lean_ctor_set(v___x_2353_, 1, v___x_2351_);
return v___x_2353_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4(lean_object* v_re_2373_, lean_object* v___x_2374_, lean_object* v_toPure_2375_, lean_object* v___f_2376_, lean_object* v_____x_2377_){
_start:
{
lean_object* v_fst_2378_; lean_object* v_snd_2379_; lean_object* v___x_2381_; uint8_t v_isShared_2382_; uint8_t v_isSharedCheck_2436_; 
v_fst_2378_ = lean_ctor_get(v_____x_2377_, 0);
v_snd_2379_ = lean_ctor_get(v_____x_2377_, 1);
v_isSharedCheck_2436_ = !lean_is_exclusive(v_____x_2377_);
if (v_isSharedCheck_2436_ == 0)
{
v___x_2381_ = v_____x_2377_;
v_isShared_2382_ = v_isSharedCheck_2436_;
goto v_resetjp_2380_;
}
else
{
lean_inc(v_snd_2379_);
lean_inc(v_fst_2378_);
lean_dec(v_____x_2377_);
v___x_2381_ = lean_box(0);
v_isShared_2382_ = v_isSharedCheck_2436_;
goto v_resetjp_2380_;
}
v_resetjp_2380_:
{
lean_object* v_vars_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v_size_2387_; lean_object* v_buckets_2388_; lean_object* v___x_2390_; uint8_t v_isShared_2391_; uint8_t v_isSharedCheck_2435_; 
v_vars_2383_ = lean_ctor_get(v_fst_2378_, 0);
lean_inc_ref(v_vars_2383_);
lean_dec(v_fst_2378_);
v___x_2384_ = lean_unsigned_to_nat(0u);
v___x_2385_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__1, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__1);
v___x_2386_ = l_Lean_Grind_Linarith_Expr_collectVars(v_re_2373_, v___x_2385_);
v_size_2387_ = lean_ctor_get(v___x_2386_, 0);
v_buckets_2388_ = lean_ctor_get(v___x_2386_, 1);
v_isSharedCheck_2435_ = !lean_is_exclusive(v___x_2386_);
if (v_isSharedCheck_2435_ == 0)
{
v___x_2390_ = v___x_2386_;
v_isShared_2391_ = v_isSharedCheck_2435_;
goto v_resetjp_2389_;
}
else
{
lean_inc(v_buckets_2388_);
lean_inc(v_size_2387_);
lean_dec(v___x_2386_);
v___x_2390_ = lean_box(0);
v_isShared_2391_ = v_isSharedCheck_2435_;
goto v_resetjp_2389_;
}
v_resetjp_2389_:
{
lean_object* v___f_2392_; lean_object* v___f_2393_; lean_object* v___y_2395_; lean_object* v___y_2409_; lean_object* v___y_2410_; lean_object* v___y_2411_; lean_object* v___y_2412_; lean_object* v___y_2415_; lean_object* v___y_2416_; lean_object* v___y_2417_; lean_object* v___y_2418_; lean_object* v___y_2421_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; uint8_t v___x_2430_; 
lean_inc_ref(v_vars_2383_);
lean_inc_ref(v___x_2374_);
v___f_2392_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2392_, 0, v___x_2374_);
lean_closure_set(v___f_2392_, 1, v_vars_2383_);
v___f_2393_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_2393_, 0, v___x_2374_);
lean_closure_set(v___f_2393_, 1, v_vars_2383_);
v___x_2427_ = lean_mk_empty_array_with_capacity(v_size_2387_);
lean_dec(v_size_2387_);
v___x_2428_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__11));
v___x_2429_ = lean_array_get_size(v_buckets_2388_);
v___x_2430_ = lean_nat_dec_lt(v___x_2384_, v___x_2429_);
if (v___x_2430_ == 0)
{
lean_dec_ref(v_buckets_2388_);
lean_dec_ref(v___f_2376_);
v___y_2421_ = v___x_2427_;
goto v___jp_2420_;
}
else
{
lean_object* v___f_2431_; size_t v___x_2432_; size_t v___x_2433_; lean_object* v___x_2434_; 
v___f_2431_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__3), 4, 2);
lean_closure_set(v___f_2431_, 0, v___x_2428_);
lean_closure_set(v___f_2431_, 1, v___f_2376_);
v___x_2432_ = ((size_t)0ULL);
v___x_2433_ = lean_usize_of_nat(v___x_2429_);
v___x_2434_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2428_, v___f_2431_, v_buckets_2388_, v___x_2432_, v___x_2433_, v___x_2427_);
v___y_2421_ = v___x_2434_;
goto v___jp_2420_;
}
v___jp_2394_:
{
lean_object* v___x_2396_; lean_object* v___x_2397_; size_t v_sz_2398_; size_t v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2402_; 
v___x_2396_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__11));
v___x_2397_ = l_Lean_Meta_Grind_mkVarRename(v___y_2395_);
v_sz_2398_ = lean_array_size(v___y_2395_);
v___x_2399_ = ((size_t)0ULL);
v___x_2400_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2396_, v___f_2393_, v_sz_2398_, v___x_2399_, v___y_2395_);
if (v_isShared_2382_ == 0)
{
lean_ctor_set(v___x_2381_, 1, v___x_2400_);
lean_ctor_set(v___x_2381_, 0, v___x_2397_);
v___x_2402_ = v___x_2381_;
goto v_reusejp_2401_;
}
else
{
lean_object* v_reuseFailAlloc_2407_; 
v_reuseFailAlloc_2407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2407_, 0, v___x_2397_);
lean_ctor_set(v_reuseFailAlloc_2407_, 1, v___x_2400_);
v___x_2402_ = v_reuseFailAlloc_2407_;
goto v_reusejp_2401_;
}
v_reusejp_2401_:
{
lean_object* v___x_2404_; 
if (v_isShared_2391_ == 0)
{
lean_ctor_set(v___x_2390_, 1, v_snd_2379_);
lean_ctor_set(v___x_2390_, 0, v___x_2402_);
v___x_2404_ = v___x_2390_;
goto v_reusejp_2403_;
}
else
{
lean_object* v_reuseFailAlloc_2406_; 
v_reuseFailAlloc_2406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2406_, 0, v___x_2402_);
lean_ctor_set(v_reuseFailAlloc_2406_, 1, v_snd_2379_);
v___x_2404_ = v_reuseFailAlloc_2406_;
goto v_reusejp_2403_;
}
v_reusejp_2403_:
{
lean_object* v___x_2405_; 
v___x_2405_ = lean_apply_2(v_toPure_2375_, lean_box(0), v___x_2404_);
return v___x_2405_;
}
}
}
v___jp_2408_:
{
lean_object* v___x_2413_; 
v___x_2413_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2392_, v___y_2410_, v___y_2409_, v___y_2411_, v___y_2412_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2412_);
lean_dec(v___y_2410_);
v___y_2395_ = v___x_2413_;
goto v___jp_2394_;
}
v___jp_2414_:
{
uint8_t v___x_2419_; 
v___x_2419_ = lean_nat_dec_le(v___y_2418_, v___y_2415_);
if (v___x_2419_ == 0)
{
lean_dec(v___y_2415_);
lean_inc(v___y_2418_);
v___y_2409_ = v___y_2416_;
v___y_2410_ = v___y_2417_;
v___y_2411_ = v___y_2418_;
v___y_2412_ = v___y_2418_;
goto v___jp_2408_;
}
else
{
v___y_2409_ = v___y_2416_;
v___y_2410_ = v___y_2417_;
v___y_2411_ = v___y_2418_;
v___y_2412_ = v___y_2415_;
goto v___jp_2408_;
}
}
v___jp_2420_:
{
lean_object* v___x_2422_; uint8_t v___x_2423_; 
v___x_2422_ = lean_array_get_size(v___y_2421_);
v___x_2423_ = lean_nat_dec_eq(v___x_2422_, v___x_2384_);
if (v___x_2423_ == 0)
{
lean_object* v___x_2424_; lean_object* v___x_2425_; uint8_t v___x_2426_; 
v___x_2424_ = lean_unsigned_to_nat(1u);
v___x_2425_ = lean_nat_sub(v___x_2422_, v___x_2424_);
v___x_2426_ = lean_nat_dec_le(v___x_2384_, v___x_2425_);
if (v___x_2426_ == 0)
{
lean_inc(v___x_2425_);
v___y_2415_ = v___x_2425_;
v___y_2416_ = v___y_2421_;
v___y_2417_ = v___x_2422_;
v___y_2418_ = v___x_2425_;
goto v___jp_2414_;
}
else
{
v___y_2415_ = v___x_2425_;
v___y_2416_ = v___y_2421_;
v___y_2417_ = v___x_2422_;
v___y_2418_ = v___x_2384_;
goto v___jp_2414_;
}
}
else
{
lean_dec_ref(v___f_2392_);
v___y_2395_ = v___y_2421_;
goto v___jp_2394_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg(lean_object* v_inst_2438_, lean_object* v_re_2439_, lean_object* v_a_2440_){
_start:
{
lean_object* v_toApplicative_2441_; lean_object* v_toBind_2442_; lean_object* v___x_2444_; uint8_t v_isShared_2445_; uint8_t v_isSharedCheck_2455_; 
v_toApplicative_2441_ = lean_ctor_get(v_inst_2438_, 0);
v_toBind_2442_ = lean_ctor_get(v_inst_2438_, 1);
v_isSharedCheck_2455_ = !lean_is_exclusive(v_inst_2438_);
if (v_isSharedCheck_2455_ == 0)
{
v___x_2444_ = v_inst_2438_;
v_isShared_2445_ = v_isSharedCheck_2455_;
goto v_resetjp_2443_;
}
else
{
lean_inc(v_toBind_2442_);
lean_inc(v_toApplicative_2441_);
lean_dec(v_inst_2438_);
v___x_2444_ = lean_box(0);
v_isShared_2445_ = v_isSharedCheck_2455_;
goto v_resetjp_2443_;
}
v_resetjp_2443_:
{
lean_object* v_toPure_2446_; lean_object* v___f_2447_; lean_object* v___x_2448_; lean_object* v___f_2449_; lean_object* v___x_2451_; 
v_toPure_2446_ = lean_ctor_get(v_toApplicative_2441_, 1);
lean_inc_n(v_toPure_2446_, 2);
lean_dec_ref(v_toApplicative_2441_);
v___f_2447_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___closed__0));
v___x_2448_ = l_Lean_instInhabitedExpr;
v___f_2449_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4), 5, 4);
lean_closure_set(v___f_2449_, 0, v_re_2439_);
lean_closure_set(v___f_2449_, 1, v___x_2448_);
lean_closure_set(v___f_2449_, 2, v_toPure_2446_);
lean_closure_set(v___f_2449_, 3, v___f_2447_);
lean_inc_ref(v_a_2440_);
if (v_isShared_2445_ == 0)
{
lean_ctor_set(v___x_2444_, 1, v_a_2440_);
lean_ctor_set(v___x_2444_, 0, v_a_2440_);
v___x_2451_ = v___x_2444_;
goto v_reusejp_2450_;
}
else
{
lean_object* v_reuseFailAlloc_2454_; 
v_reuseFailAlloc_2454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2454_, 0, v_a_2440_);
lean_ctor_set(v_reuseFailAlloc_2454_, 1, v_a_2440_);
v___x_2451_ = v_reuseFailAlloc_2454_;
goto v_reusejp_2450_;
}
v_reusejp_2450_:
{
lean_object* v___x_2452_; lean_object* v___x_2453_; 
v___x_2452_ = lean_apply_2(v_toPure_2446_, lean_box(0), v___x_2451_);
v___x_2453_ = lean_apply_4(v_toBind_2442_, lean_box(0), lean_box(0), v___x_2452_, v___f_2449_);
return v___x_2453_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars(lean_object* v_m_2456_, lean_object* v_inst_2457_, lean_object* v_re_2458_, lean_object* v_a_2459_, lean_object* v_a_2460_){
_start:
{
lean_object* v___x_2461_; 
v___x_2461_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg(v_inst_2457_, v_re_2458_, v_a_2460_);
return v___x_2461_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___boxed(lean_object* v_m_2462_, lean_object* v_inst_2463_, lean_object* v_re_2464_, lean_object* v_a_2465_, lean_object* v_a_2466_){
_start:
{
lean_object* v_res_2467_; 
v_res_2467_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars(v_m_2462_, v_inst_2463_, v_re_2464_, v_a_2465_, v_a_2466_);
lean_dec_ref(v_a_2465_);
return v_res_2467_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg(lean_object* v_a_2468_, lean_object* v_x_2469_){
_start:
{
if (!lean_is_scalar(v_x_2469_))
{
lean_object* v_key_2471_; lean_object* v_value_2472_; lean_object* v_tail_2473_; uint8_t v___x_2474_; 
v_key_2471_ = lean_ctor_get(v_x_2469_, 0);
v_value_2472_ = lean_ctor_get(v_x_2469_, 1);
v_tail_2473_ = lean_ctor_get(v_x_2469_, 2);
v___x_2474_ = lean_nat_dec_eq(v_key_2471_, v_a_2468_);
if (v___x_2474_ == 0)
{
v_x_2469_ = v_tail_2473_;
goto _start;
}
else
{
lean_object* v___x_2476_; 
lean_inc(v_value_2472_);
v___x_2476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2476_, 0, v_value_2472_);
return v___x_2476_;
}
}
else
{
lean_object* v___x_2470_; 
v___x_2470_ = lean_box(0);
return v___x_2470_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg___boxed(lean_object* v_a_2477_, lean_object* v_x_2478_){
_start:
{
lean_object* v_res_2479_; 
v_res_2479_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg(v_a_2477_, v_x_2478_);
lean_dec(v_x_2478_);
lean_dec(v_a_2477_);
return v_res_2479_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg(lean_object* v_m_2480_, lean_object* v_a_2481_){
_start:
{
lean_object* v_buckets_2482_; lean_object* v___x_2483_; uint64_t v___x_2484_; uint64_t v___x_2485_; uint64_t v___x_2486_; uint64_t v_fold_2487_; uint64_t v___x_2488_; uint64_t v___x_2489_; uint64_t v___x_2490_; size_t v___x_2491_; size_t v___x_2492_; size_t v___x_2493_; size_t v___x_2494_; size_t v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; 
v_buckets_2482_ = lean_ctor_get(v_m_2480_, 1);
v___x_2483_ = lean_array_get_size(v_buckets_2482_);
v___x_2484_ = lean_uint64_of_nat(v_a_2481_);
v___x_2485_ = 32ULL;
v___x_2486_ = lean_uint64_shift_right(v___x_2484_, v___x_2485_);
v_fold_2487_ = lean_uint64_xor(v___x_2484_, v___x_2486_);
v___x_2488_ = 16ULL;
v___x_2489_ = lean_uint64_shift_right(v_fold_2487_, v___x_2488_);
v___x_2490_ = lean_uint64_xor(v_fold_2487_, v___x_2489_);
v___x_2491_ = lean_uint64_to_usize(v___x_2490_);
v___x_2492_ = lean_usize_of_nat(v___x_2483_);
v___x_2493_ = ((size_t)1ULL);
v___x_2494_ = lean_usize_sub(v___x_2492_, v___x_2493_);
v___x_2495_ = lean_usize_land(v___x_2491_, v___x_2494_);
v___x_2496_ = lean_array_uget_borrowed(v_buckets_2482_, v___x_2495_);
v___x_2497_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg(v_a_2481_, v___x_2496_);
return v___x_2497_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg___boxed(lean_object* v_m_2498_, lean_object* v_a_2499_){
_start:
{
lean_object* v_res_2500_; 
v_res_2500_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg(v_m_2498_, v_a_2499_);
lean_dec(v_a_2499_);
lean_dec_ref(v_m_2498_);
return v_res_2500_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms(lean_object* v_f_2501_, lean_object* v_a_2502_, lean_object* v_a_2503_){
_start:
{
if (!lean_is_scalar(v_a_2502_))
{
lean_object* v_k_2504_; lean_object* v_v_2505_; lean_object* v_p_2506_; lean_object* v___y_2508_; lean_object* v___x_2512_; 
v_k_2504_ = lean_ctor_get(v_a_2502_, 0);
v_v_2505_ = lean_ctor_get(v_a_2502_, 1);
v_p_2506_ = lean_ctor_get(v_a_2502_, 2);
v___x_2512_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg(v_f_2501_, v_v_2505_);
if (!lean_is_scalar(v___x_2512_))
{
lean_object* v_val_2514_; 
v_val_2514_ = lean_ctor_get(v___x_2512_, 0);
lean_inc(v_val_2514_);
lean_dec_ref_known(v___x_2512_, 1);
v___y_2508_ = v_val_2514_;
goto v___jp_2507_;
}
else
{
lean_object* v___x_2513_; 
v___x_2513_ = lean_unsigned_to_nat(0u);
v___y_2508_ = v___x_2513_;
goto v___jp_2507_;
}
v___jp_2507_:
{
lean_object* v___x_2509_; lean_object* v___x_2510_; 
lean_inc(v_k_2504_);
v___x_2509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2509_, 0, v_k_2504_);
lean_ctor_set(v___x_2509_, 1, v___y_2508_);
v___x_2510_ = lean_array_push(v_a_2503_, v___x_2509_);
v_a_2502_ = v_p_2506_;
v_a_2503_ = v___x_2510_;
goto _start;
}
}
else
{
return v_a_2503_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms___boxed(lean_object* v_f_2515_, lean_object* v_a_2516_, lean_object* v_a_2517_){
_start:
{
lean_object* v_res_2518_; 
v_res_2518_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms(v_f_2515_, v_a_2516_, v_a_2517_);
lean_dec(v_a_2516_);
lean_dec_ref(v_f_2515_);
return v_res_2518_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0(lean_object* v_00_u03b2_2519_, lean_object* v_m_2520_, lean_object* v_a_2521_){
_start:
{
lean_object* v___x_2522_; 
v___x_2522_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg(v_m_2520_, v_a_2521_);
return v___x_2522_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___boxed(lean_object* v_00_u03b2_2523_, lean_object* v_m_2524_, lean_object* v_a_2525_){
_start:
{
lean_object* v_res_2526_; 
v_res_2526_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0(v_00_u03b2_2523_, v_m_2524_, v_a_2525_);
lean_dec(v_a_2525_);
lean_dec_ref(v_m_2524_);
return v_res_2526_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0(lean_object* v_00_u03b2_2527_, lean_object* v_a_2528_, lean_object* v_x_2529_){
_start:
{
lean_object* v___x_2530_; 
v___x_2530_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg(v_a_2528_, v_x_2529_);
return v___x_2530_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2531_, lean_object* v_a_2532_, lean_object* v_x_2533_){
_start:
{
lean_object* v_res_2534_; 
v_res_2534_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0(v_00_u03b2_2531_, v_a_2532_, v_x_2533_);
lean_dec(v_x_2533_);
lean_dec(v_a_2532_);
return v_res_2534_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0(lean_object* v_as_2535_, size_t v_i_2536_, size_t v_stop_2537_, lean_object* v_b_2538_){
_start:
{
uint8_t v___x_2539_; 
v___x_2539_ = lean_usize_dec_eq(v_i_2536_, v_stop_2537_);
if (v___x_2539_ == 0)
{
lean_object* v___x_2540_; lean_object* v_fst_2541_; lean_object* v_snd_2542_; lean_object* v___x_2543_; size_t v___x_2544_; size_t v___x_2545_; 
v___x_2540_ = lean_array_uget_borrowed(v_as_2535_, v_i_2536_);
v_fst_2541_ = lean_ctor_get(v___x_2540_, 0);
v_snd_2542_ = lean_ctor_get(v___x_2540_, 1);
lean_inc(v_snd_2542_);
lean_inc(v_fst_2541_);
v___x_2543_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2543_, 0, v_fst_2541_);
lean_ctor_set(v___x_2543_, 1, v_snd_2542_);
lean_ctor_set(v___x_2543_, 2, v_b_2538_);
v___x_2544_ = ((size_t)1ULL);
v___x_2545_ = lean_usize_add(v_i_2536_, v___x_2544_);
v_i_2536_ = v___x_2545_;
v_b_2538_ = v___x_2543_;
goto _start;
}
else
{
return v_b_2538_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0___boxed(lean_object* v_as_2547_, lean_object* v_i_2548_, lean_object* v_stop_2549_, lean_object* v_b_2550_){
_start:
{
size_t v_i_boxed_2551_; size_t v_stop_boxed_2552_; lean_object* v_res_2553_; 
v_i_boxed_2551_ = lean_unbox_usize(v_i_2548_);
lean_dec(v_i_2548_);
v_stop_boxed_2552_ = lean_unbox_usize(v_stop_2549_);
lean_dec(v_stop_2549_);
v_res_2553_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0(v_as_2547_, v_i_boxed_2551_, v_stop_boxed_2552_, v_b_2550_);
lean_dec_ref(v_as_2547_);
return v_res_2553_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___lam__0(lean_object* v_a_2554_, lean_object* v_b_2555_){
_start:
{
lean_object* v_snd_2556_; lean_object* v_snd_2557_; uint8_t v___x_2558_; 
v_snd_2556_ = lean_ctor_get(v_a_2554_, 1);
v_snd_2557_ = lean_ctor_get(v_b_2555_, 1);
v___x_2558_ = lean_nat_dec_lt(v_snd_2556_, v_snd_2557_);
return v___x_2558_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___lam__0___boxed(lean_object* v_a_2559_, lean_object* v_b_2560_){
_start:
{
uint8_t v_res_2561_; lean_object* v_r_2562_; 
v_res_2561_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___lam__0(v_a_2559_, v_b_2560_);
lean_dec_ref(v_b_2560_);
lean_dec_ref(v_a_2559_);
v_r_2562_ = lean_box(v_res_2561_);
return v_r_2562_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1___redArg(lean_object* v_hi_2563_, lean_object* v_pivot_2564_, lean_object* v_as_2565_, lean_object* v_i_2566_, lean_object* v_k_2567_){
_start:
{
uint8_t v___x_2568_; 
v___x_2568_ = lean_nat_dec_lt(v_k_2567_, v_hi_2563_);
if (v___x_2568_ == 0)
{
lean_object* v___x_2569_; lean_object* v___x_2570_; 
lean_dec(v_k_2567_);
v___x_2569_ = lean_array_fswap(v_as_2565_, v_i_2566_, v_hi_2563_);
v___x_2570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2570_, 0, v_i_2566_);
lean_ctor_set(v___x_2570_, 1, v___x_2569_);
return v___x_2570_;
}
else
{
lean_object* v___x_2571_; lean_object* v_snd_2572_; lean_object* v_snd_2573_; uint8_t v___x_2574_; 
v___x_2571_ = lean_array_fget_borrowed(v_as_2565_, v_k_2567_);
v_snd_2572_ = lean_ctor_get(v___x_2571_, 1);
v_snd_2573_ = lean_ctor_get(v_pivot_2564_, 1);
v___x_2574_ = lean_nat_dec_lt(v_snd_2572_, v_snd_2573_);
if (v___x_2574_ == 0)
{
lean_object* v___x_2575_; lean_object* v___x_2576_; 
v___x_2575_ = lean_unsigned_to_nat(1u);
v___x_2576_ = lean_nat_add(v_k_2567_, v___x_2575_);
lean_dec(v_k_2567_);
v_k_2567_ = v___x_2576_;
goto _start;
}
else
{
lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; 
v___x_2578_ = lean_array_fswap(v_as_2565_, v_i_2566_, v_k_2567_);
v___x_2579_ = lean_unsigned_to_nat(1u);
v___x_2580_ = lean_nat_add(v_i_2566_, v___x_2579_);
lean_dec(v_i_2566_);
v___x_2581_ = lean_nat_add(v_k_2567_, v___x_2579_);
lean_dec(v_k_2567_);
v_as_2565_ = v___x_2578_;
v_i_2566_ = v___x_2580_;
v_k_2567_ = v___x_2581_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1___redArg___boxed(lean_object* v_hi_2583_, lean_object* v_pivot_2584_, lean_object* v_as_2585_, lean_object* v_i_2586_, lean_object* v_k_2587_){
_start:
{
lean_object* v_res_2588_; 
v_res_2588_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1___redArg(v_hi_2583_, v_pivot_2584_, v_as_2585_, v_i_2586_, v_k_2587_);
lean_dec_ref(v_pivot_2584_);
lean_dec(v_hi_2583_);
return v_res_2588_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(lean_object* v_n_2589_, lean_object* v_as_2590_, lean_object* v_lo_2591_, lean_object* v_hi_2592_){
_start:
{
lean_object* v___y_2594_; uint8_t v___x_2604_; 
v___x_2604_ = lean_nat_dec_lt(v_lo_2591_, v_hi_2592_);
if (v___x_2604_ == 0)
{
lean_dec(v_lo_2591_);
return v_as_2590_;
}
else
{
lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v_mid_2607_; lean_object* v___y_2609_; lean_object* v___y_2615_; lean_object* v___x_2620_; lean_object* v___x_2621_; uint8_t v___x_2622_; 
v___x_2605_ = lean_nat_add(v_lo_2591_, v_hi_2592_);
v___x_2606_ = lean_unsigned_to_nat(1u);
v_mid_2607_ = lean_nat_shiftr(v___x_2605_, v___x_2606_);
lean_dec(v___x_2605_);
v___x_2620_ = lean_array_fget_borrowed(v_as_2590_, v_mid_2607_);
v___x_2621_ = lean_array_fget_borrowed(v_as_2590_, v_lo_2591_);
v___x_2622_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___lam__0(v___x_2620_, v___x_2621_);
if (v___x_2622_ == 0)
{
v___y_2615_ = v_as_2590_;
goto v___jp_2614_;
}
else
{
lean_object* v___x_2623_; 
v___x_2623_ = lean_array_fswap(v_as_2590_, v_lo_2591_, v_mid_2607_);
v___y_2615_ = v___x_2623_;
goto v___jp_2614_;
}
v___jp_2608_:
{
lean_object* v___x_2610_; lean_object* v___x_2611_; uint8_t v___x_2612_; 
v___x_2610_ = lean_array_fget_borrowed(v___y_2609_, v_mid_2607_);
v___x_2611_ = lean_array_fget_borrowed(v___y_2609_, v_hi_2592_);
v___x_2612_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___lam__0(v___x_2610_, v___x_2611_);
if (v___x_2612_ == 0)
{
lean_dec(v_mid_2607_);
v___y_2594_ = v___y_2609_;
goto v___jp_2593_;
}
else
{
lean_object* v___x_2613_; 
v___x_2613_ = lean_array_fswap(v___y_2609_, v_mid_2607_, v_hi_2592_);
lean_dec(v_mid_2607_);
v___y_2594_ = v___x_2613_;
goto v___jp_2593_;
}
}
v___jp_2614_:
{
lean_object* v___x_2616_; lean_object* v___x_2617_; uint8_t v___x_2618_; 
v___x_2616_ = lean_array_fget_borrowed(v___y_2615_, v_hi_2592_);
v___x_2617_ = lean_array_fget_borrowed(v___y_2615_, v_lo_2591_);
v___x_2618_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___lam__0(v___x_2616_, v___x_2617_);
if (v___x_2618_ == 0)
{
v___y_2609_ = v___y_2615_;
goto v___jp_2608_;
}
else
{
lean_object* v___x_2619_; 
v___x_2619_ = lean_array_fswap(v___y_2615_, v_lo_2591_, v_hi_2592_);
v___y_2609_ = v___x_2619_;
goto v___jp_2608_;
}
}
}
v___jp_2593_:
{
lean_object* v_pivot_2595_; lean_object* v___x_2596_; lean_object* v_fst_2597_; lean_object* v_snd_2598_; uint8_t v___x_2599_; 
v_pivot_2595_ = lean_array_fget(v___y_2594_, v_hi_2592_);
lean_inc_n(v_lo_2591_, 2);
v___x_2596_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1___redArg(v_hi_2592_, v_pivot_2595_, v___y_2594_, v_lo_2591_, v_lo_2591_);
lean_dec(v_pivot_2595_);
v_fst_2597_ = lean_ctor_get(v___x_2596_, 0);
lean_inc(v_fst_2597_);
v_snd_2598_ = lean_ctor_get(v___x_2596_, 1);
lean_inc(v_snd_2598_);
lean_dec_ref(v___x_2596_);
v___x_2599_ = lean_nat_dec_le(v_hi_2592_, v_fst_2597_);
if (v___x_2599_ == 0)
{
lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; 
v___x_2600_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(v_n_2589_, v_snd_2598_, v_lo_2591_, v_fst_2597_);
v___x_2601_ = lean_unsigned_to_nat(1u);
v___x_2602_ = lean_nat_add(v_fst_2597_, v___x_2601_);
lean_dec(v_fst_2597_);
v_as_2590_ = v___x_2600_;
v_lo_2591_ = v___x_2602_;
goto _start;
}
else
{
lean_dec(v_fst_2597_);
lean_dec(v_lo_2591_);
return v_snd_2598_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___boxed(lean_object* v_n_2624_, lean_object* v_as_2625_, lean_object* v_lo_2626_, lean_object* v_hi_2627_){
_start:
{
lean_object* v_res_2628_; 
v_res_2628_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(v_n_2624_, v_as_2625_, v_lo_2626_, v_hi_2627_);
lean_dec(v_hi_2627_);
lean_dec(v_n_2624_);
return v_res_2628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(lean_object* v_p_2631_, lean_object* v_f_2632_){
_start:
{
lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___y_2636_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___y_2646_; lean_object* v___y_2647_; uint8_t v___x_2649_; 
v___x_2633_ = lean_box(0);
v___x_2634_ = lean_unsigned_to_nat(0u);
v___x_2642_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___closed__0));
v___x_2643_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms(v_f_2632_, v_p_2631_, v___x_2642_);
v___x_2644_ = lean_array_get_size(v___x_2643_);
v___x_2649_ = lean_nat_dec_eq(v___x_2644_, v___x_2634_);
if (v___x_2649_ == 0)
{
lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___y_2653_; uint8_t v___x_2655_; 
v___x_2650_ = lean_unsigned_to_nat(1u);
v___x_2651_ = lean_nat_sub(v___x_2644_, v___x_2650_);
v___x_2655_ = lean_nat_dec_le(v___x_2634_, v___x_2651_);
if (v___x_2655_ == 0)
{
lean_inc(v___x_2651_);
v___y_2653_ = v___x_2651_;
goto v___jp_2652_;
}
else
{
v___y_2653_ = v___x_2634_;
goto v___jp_2652_;
}
v___jp_2652_:
{
uint8_t v___x_2654_; 
v___x_2654_ = lean_nat_dec_le(v___y_2653_, v___x_2651_);
if (v___x_2654_ == 0)
{
lean_dec(v___x_2651_);
lean_inc(v___y_2653_);
v___y_2646_ = v___y_2653_;
v___y_2647_ = v___y_2653_;
goto v___jp_2645_;
}
else
{
v___y_2646_ = v___y_2653_;
v___y_2647_ = v___x_2651_;
goto v___jp_2645_;
}
}
}
else
{
v___y_2636_ = v___x_2643_;
goto v___jp_2635_;
}
v___jp_2635_:
{
lean_object* v___x_2637_; uint8_t v___x_2638_; 
v___x_2637_ = lean_array_get_size(v___y_2636_);
v___x_2638_ = lean_nat_dec_lt(v___x_2634_, v___x_2637_);
if (v___x_2638_ == 0)
{
lean_dec_ref(v___y_2636_);
return v___x_2633_;
}
else
{
size_t v___x_2639_; size_t v___x_2640_; lean_object* v___x_2641_; 
v___x_2639_ = ((size_t)0ULL);
v___x_2640_ = lean_usize_of_nat(v___x_2637_);
v___x_2641_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0(v___y_2636_, v___x_2639_, v___x_2640_, v___x_2633_);
lean_dec_ref(v___y_2636_);
return v___x_2641_;
}
}
v___jp_2645_:
{
lean_object* v___x_2648_; 
v___x_2648_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(v___x_2644_, v___x_2643_, v___y_2646_, v___y_2647_);
lean_dec(v___y_2647_);
v___y_2636_ = v___x_2648_;
goto v___jp_2635_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___boxed(lean_object* v_p_2656_, lean_object* v_f_2657_){
_start:
{
lean_object* v_res_2658_; 
v_res_2658_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(v_p_2656_, v_f_2657_);
lean_dec_ref(v_f_2657_);
lean_dec(v_p_2656_);
return v_res_2658_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1(lean_object* v_n_2659_, lean_object* v_as_2660_, lean_object* v_lo_2661_, lean_object* v_hi_2662_, lean_object* v_w_2663_, lean_object* v_hlo_2664_, lean_object* v_hhi_2665_){
_start:
{
lean_object* v___x_2666_; 
v___x_2666_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(v_n_2659_, v_as_2660_, v_lo_2661_, v_hi_2662_);
return v___x_2666_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___boxed(lean_object* v_n_2667_, lean_object* v_as_2668_, lean_object* v_lo_2669_, lean_object* v_hi_2670_, lean_object* v_w_2671_, lean_object* v_hlo_2672_, lean_object* v_hhi_2673_){
_start:
{
lean_object* v_res_2674_; 
v_res_2674_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1(v_n_2667_, v_as_2668_, v_lo_2669_, v_hi_2670_, v_w_2671_, v_hlo_2672_, v_hhi_2673_);
lean_dec(v_hi_2670_);
lean_dec(v_n_2667_);
return v_res_2674_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1(lean_object* v_n_2675_, lean_object* v_lo_2676_, lean_object* v_hi_2677_, lean_object* v_hhi_2678_, lean_object* v_pivot_2679_, lean_object* v_as_2680_, lean_object* v_i_2681_, lean_object* v_k_2682_, lean_object* v_ilo_2683_, lean_object* v_ik_2684_, lean_object* v_w_2685_){
_start:
{
lean_object* v___x_2686_; 
v___x_2686_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1___redArg(v_hi_2677_, v_pivot_2679_, v_as_2680_, v_i_2681_, v_k_2682_);
return v___x_2686_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1___boxed(lean_object* v_n_2687_, lean_object* v_lo_2688_, lean_object* v_hi_2689_, lean_object* v_hhi_2690_, lean_object* v_pivot_2691_, lean_object* v_as_2692_, lean_object* v_i_2693_, lean_object* v_k_2694_, lean_object* v_ilo_2695_, lean_object* v_ik_2696_, lean_object* v_w_2697_){
_start:
{
lean_object* v_res_2698_; 
v_res_2698_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1(v_n_2687_, v_lo_2688_, v_hi_2689_, v_hhi_2690_, v_pivot_2691_, v_as_2692_, v_i_2693_, v_k_2694_, v_ilo_2695_, v_ik_2696_, v_w_2697_);
lean_dec_ref(v_pivot_2691_);
lean_dec(v_hi_2689_);
lean_dec(v_lo_2688_);
lean_dec(v_n_2687_);
return v_res_2698_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__0(lean_object* v_fst_2699_, uint8_t v___x_2700_, uint8_t v___x_2701_, lean_object* v_toPure_2702_, lean_object* v_____x_2703_){
_start:
{
lean_object* v_fst_2704_; lean_object* v_snd_2705_; lean_object* v___x_2707_; uint8_t v_isShared_2708_; uint8_t v_isSharedCheck_2714_; 
v_fst_2704_ = lean_ctor_get(v_____x_2703_, 0);
v_snd_2705_ = lean_ctor_get(v_____x_2703_, 1);
v_isSharedCheck_2714_ = !lean_is_exclusive(v_____x_2703_);
if (v_isSharedCheck_2714_ == 0)
{
v___x_2707_ = v_____x_2703_;
v_isShared_2708_ = v_isSharedCheck_2714_;
goto v_resetjp_2706_;
}
else
{
lean_inc(v_snd_2705_);
lean_inc(v_fst_2704_);
lean_dec(v_____x_2703_);
v___x_2707_ = lean_box(0);
v_isShared_2708_ = v_isSharedCheck_2714_;
goto v_resetjp_2706_;
}
v_resetjp_2706_:
{
lean_object* v___x_2709_; lean_object* v___x_2711_; 
v___x_2709_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2709_, 0, v_fst_2699_);
lean_ctor_set(v___x_2709_, 1, v_fst_2704_);
lean_ctor_set_uint8(v___x_2709_, sizeof(void*)*2, v___x_2700_);
lean_ctor_set_uint8(v___x_2709_, sizeof(void*)*2 + 1, v___x_2701_);
if (v_isShared_2708_ == 0)
{
lean_ctor_set(v___x_2707_, 0, v___x_2709_);
v___x_2711_ = v___x_2707_;
goto v_reusejp_2710_;
}
else
{
lean_object* v_reuseFailAlloc_2713_; 
v_reuseFailAlloc_2713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2713_, 0, v___x_2709_);
lean_ctor_set(v_reuseFailAlloc_2713_, 1, v_snd_2705_);
v___x_2711_ = v_reuseFailAlloc_2713_;
goto v_reusejp_2710_;
}
v_reusejp_2710_:
{
lean_object* v___x_2712_; 
v___x_2712_ = lean_apply_2(v_toPure_2702_, lean_box(0), v___x_2711_);
return v___x_2712_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__0___boxed(lean_object* v_fst_2715_, lean_object* v___x_2716_, lean_object* v___x_2717_, lean_object* v_toPure_2718_, lean_object* v_____x_2719_){
_start:
{
uint8_t v___x_2449__boxed_2720_; uint8_t v___x_2450__boxed_2721_; lean_object* v_res_2722_; 
v___x_2449__boxed_2720_ = lean_unbox(v___x_2716_);
v___x_2450__boxed_2721_ = lean_unbox(v___x_2717_);
v_res_2722_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__0(v_fst_2715_, v___x_2449__boxed_2720_, v___x_2450__boxed_2721_, v_toPure_2718_, v_____x_2719_);
return v_res_2722_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__2(lean_object* v_e_u2081_2723_, uint8_t v___x_2724_, lean_object* v_toPure_2725_, lean_object* v_re_2726_, lean_object* v_fst_2727_, lean_object* v_fst_2728_, lean_object* v_snd_2729_, lean_object* v_fst_2730_, lean_object* v_inst_2731_, lean_object* v_toBind_2732_, uint8_t v___x_2733_, lean_object* v_____x_2734_){
_start:
{
lean_object* v_fst_2735_; lean_object* v_snd_2736_; lean_object* v___x_2738_; uint8_t v_isShared_2739_; uint8_t v_isSharedCheck_2757_; 
v_fst_2735_ = lean_ctor_get(v_____x_2734_, 0);
v_snd_2736_ = lean_ctor_get(v_____x_2734_, 1);
v_isSharedCheck_2757_ = !lean_is_exclusive(v_____x_2734_);
if (v_isSharedCheck_2757_ == 0)
{
v___x_2738_ = v_____x_2734_;
v_isShared_2739_ = v_isSharedCheck_2757_;
goto v_resetjp_2737_;
}
else
{
lean_inc(v_snd_2736_);
lean_inc(v_fst_2735_);
lean_dec(v_____x_2734_);
v___x_2738_ = lean_box(0);
v_isShared_2739_ = v_isSharedCheck_2757_;
goto v_resetjp_2737_;
}
v_resetjp_2737_:
{
size_t v___x_2740_; size_t v___x_2741_; uint8_t v___x_2742_; 
v___x_2740_ = lean_ptr_addr(v_e_u2081_2723_);
v___x_2741_ = lean_ptr_addr(v_fst_2735_);
v___x_2742_ = lean_usize_dec_eq(v___x_2740_, v___x_2741_);
if (v___x_2742_ == 0)
{
lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___f_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v___f_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; 
lean_del_object(v___x_2738_);
v___x_2743_ = lean_box(v___x_2724_);
v___x_2744_ = lean_box(v___x_2742_);
lean_inc(v_toPure_2725_);
lean_inc(v_fst_2735_);
v___f_2745_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2745_, 0, v_fst_2735_);
lean_closure_set(v___f_2745_, 1, v___x_2743_);
lean_closure_set(v___f_2745_, 2, v___x_2744_);
lean_closure_set(v___f_2745_, 3, v_toPure_2725_);
v___x_2746_ = l_Lean_Grind_Linarith_Expr_renameVars(v_re_2726_, v_fst_2727_);
v___x_2747_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___boxed), 11, 6);
lean_closure_set(v___x_2747_, 0, v_fst_2728_);
lean_closure_set(v___x_2747_, 1, v_snd_2729_);
lean_closure_set(v___x_2747_, 2, v_e_u2081_2723_);
lean_closure_set(v___x_2747_, 3, v_fst_2735_);
lean_closure_set(v___x_2747_, 4, v___x_2746_);
lean_closure_set(v___x_2747_, 5, v_fst_2730_);
v___x_2748_ = lean_apply_2(v_inst_2731_, lean_box(0), v___x_2747_);
v___f_2749_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2749_, 0, v_snd_2736_);
lean_closure_set(v___f_2749_, 1, v_toPure_2725_);
lean_inc(v_toBind_2732_);
v___x_2750_ = lean_apply_4(v_toBind_2732_, lean_box(0), lean_box(0), v___x_2748_, v___f_2749_);
v___x_2751_ = lean_apply_4(v_toBind_2732_, lean_box(0), lean_box(0), v___x_2750_, v___f_2745_);
return v___x_2751_;
}
else
{
lean_object* v___x_2752_; lean_object* v___x_2754_; 
lean_dec(v_fst_2735_);
lean_dec(v_toBind_2732_);
lean_dec(v_inst_2731_);
lean_dec(v_fst_2730_);
lean_dec_ref(v_snd_2729_);
lean_dec_ref(v_fst_2728_);
lean_dec(v_re_2726_);
lean_dec_ref(v_e_u2081_2723_);
v___x_2752_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2752_, 0, v___x_2724_);
lean_ctor_set_uint8(v___x_2752_, 1, v___x_2733_);
if (v_isShared_2739_ == 0)
{
lean_ctor_set(v___x_2738_, 0, v___x_2752_);
v___x_2754_ = v___x_2738_;
goto v_reusejp_2753_;
}
else
{
lean_object* v_reuseFailAlloc_2756_; 
v_reuseFailAlloc_2756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2756_, 0, v___x_2752_);
lean_ctor_set(v_reuseFailAlloc_2756_, 1, v_snd_2736_);
v___x_2754_ = v_reuseFailAlloc_2756_;
goto v_reusejp_2753_;
}
v_reusejp_2753_:
{
lean_object* v___x_2755_; 
v___x_2755_ = lean_apply_2(v_toPure_2725_, lean_box(0), v___x_2754_);
return v___x_2755_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__2___boxed(lean_object* v_e_u2081_2758_, lean_object* v___x_2759_, lean_object* v_toPure_2760_, lean_object* v_re_2761_, lean_object* v_fst_2762_, lean_object* v_fst_2763_, lean_object* v_snd_2764_, lean_object* v_fst_2765_, lean_object* v_inst_2766_, lean_object* v_toBind_2767_, lean_object* v___x_2768_, lean_object* v_____x_2769_){
_start:
{
uint8_t v___x_2482__boxed_2770_; uint8_t v___x_2488__boxed_2771_; lean_object* v_res_2772_; 
v___x_2482__boxed_2770_ = lean_unbox(v___x_2759_);
v___x_2488__boxed_2771_ = lean_unbox(v___x_2768_);
v_res_2772_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__2(v_e_u2081_2758_, v___x_2482__boxed_2770_, v_toPure_2760_, v_re_2761_, v_fst_2762_, v_fst_2763_, v_snd_2764_, v_fst_2765_, v_inst_2766_, v_toBind_2767_, v___x_2488__boxed_2771_, v_____x_2769_);
lean_dec_ref(v_fst_2762_);
return v_res_2772_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__3(lean_object* v_p_2773_, lean_object* v_fst_2774_, lean_object* v_fst_2775_, lean_object* v_snd_2776_, lean_object* v_e_u2081_2777_, uint8_t v___x_2778_, lean_object* v_toPure_2779_, lean_object* v_re_2780_, lean_object* v_inst_2781_, lean_object* v_toBind_2782_, uint8_t v___x_2783_, lean_object* v_inst_2784_, lean_object* v_____x_2785_){
_start:
{
lean_object* v_fst_2786_; lean_object* v_snd_2787_; lean_object* v_one_x3f_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v_fst_2791_; lean_object* v_snd_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___f_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; lean_object* v___f_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; 
v_fst_2786_ = lean_ctor_get(v_____x_2785_, 0);
lean_inc(v_fst_2786_);
v_snd_2787_ = lean_ctor_get(v_____x_2785_, 1);
lean_inc(v_snd_2787_);
lean_dec_ref(v_____x_2785_);
v_one_x3f_2788_ = lean_ctor_get(v_fst_2786_, 2);
lean_inc(v_one_x3f_2788_);
lean_dec(v_fst_2786_);
v___x_2789_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(v_p_2773_, v_fst_2774_);
lean_inc_ref(v_snd_2776_);
lean_inc_ref(v_fst_2775_);
v___x_2790_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly(v_fst_2775_, v_snd_2776_, v_one_x3f_2788_, v___x_2789_);
v_fst_2791_ = lean_ctor_get(v___x_2790_, 0);
lean_inc(v_fst_2791_);
v_snd_2792_ = lean_ctor_get(v___x_2790_, 1);
lean_inc(v_snd_2792_);
lean_dec_ref(v___x_2790_);
v___x_2793_ = lean_box(v___x_2778_);
v___x_2794_ = lean_box(v___x_2783_);
lean_inc_n(v_toBind_2782_, 2);
lean_inc(v_toPure_2779_);
v___f_2795_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__2___boxed), 12, 11);
lean_closure_set(v___f_2795_, 0, v_e_u2081_2777_);
lean_closure_set(v___f_2795_, 1, v___x_2793_);
lean_closure_set(v___f_2795_, 2, v_toPure_2779_);
lean_closure_set(v___f_2795_, 3, v_re_2780_);
lean_closure_set(v___f_2795_, 4, v_fst_2774_);
lean_closure_set(v___f_2795_, 5, v_fst_2775_);
lean_closure_set(v___f_2795_, 6, v_snd_2776_);
lean_closure_set(v___f_2795_, 7, v_fst_2791_);
lean_closure_set(v___f_2795_, 8, v_inst_2781_);
lean_closure_set(v___f_2795_, 9, v_toBind_2782_);
lean_closure_set(v___f_2795_, 10, v___x_2794_);
v___x_2796_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_shareCommon___boxed), 8, 1);
lean_closure_set(v___x_2796_, 0, v_snd_2792_);
v___x_2797_ = lean_apply_2(v_inst_2784_, lean_box(0), v___x_2796_);
v___f_2798_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2798_, 0, v_snd_2787_);
lean_closure_set(v___f_2798_, 1, v_toPure_2779_);
v___x_2799_ = lean_apply_4(v_toBind_2782_, lean_box(0), lean_box(0), v___x_2797_, v___f_2798_);
v___x_2800_ = lean_apply_4(v_toBind_2782_, lean_box(0), lean_box(0), v___x_2799_, v___f_2795_);
return v___x_2800_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__3___boxed(lean_object* v_p_2801_, lean_object* v_fst_2802_, lean_object* v_fst_2803_, lean_object* v_snd_2804_, lean_object* v_e_u2081_2805_, lean_object* v___x_2806_, lean_object* v_toPure_2807_, lean_object* v_re_2808_, lean_object* v_inst_2809_, lean_object* v_toBind_2810_, lean_object* v___x_2811_, lean_object* v_inst_2812_, lean_object* v_____x_2813_){
_start:
{
uint8_t v___x_2555__boxed_2814_; uint8_t v___x_2557__boxed_2815_; lean_object* v_res_2816_; 
v___x_2555__boxed_2814_ = lean_unbox(v___x_2806_);
v___x_2557__boxed_2815_ = lean_unbox(v___x_2811_);
v_res_2816_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__3(v_p_2801_, v_fst_2802_, v_fst_2803_, v_snd_2804_, v_e_u2081_2805_, v___x_2555__boxed_2814_, v_toPure_2807_, v_re_2808_, v_inst_2809_, v_toBind_2810_, v___x_2557__boxed_2815_, v_inst_2812_, v_____x_2813_);
lean_dec(v_p_2801_);
return v_res_2816_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__1(lean_object* v_p_2817_, lean_object* v_fst_2818_, lean_object* v_e_u2081_2819_, uint8_t v___x_2820_, lean_object* v_toPure_2821_, lean_object* v_re_2822_, lean_object* v_inst_2823_, lean_object* v_toBind_2824_, uint8_t v___x_2825_, lean_object* v_inst_2826_, lean_object* v_____x_2827_){
_start:
{
lean_object* v_fst_2828_; lean_object* v_snd_2829_; lean_object* v_fst_2830_; lean_object* v_snd_2831_; lean_object* v___x_2833_; uint8_t v_isShared_2834_; uint8_t v_isSharedCheck_2843_; 
v_fst_2828_ = lean_ctor_get(v_____x_2827_, 0);
lean_inc(v_fst_2828_);
v_snd_2829_ = lean_ctor_get(v_____x_2827_, 1);
lean_inc(v_snd_2829_);
lean_dec_ref(v_____x_2827_);
v_fst_2830_ = lean_ctor_get(v_fst_2828_, 0);
v_snd_2831_ = lean_ctor_get(v_fst_2828_, 1);
v_isSharedCheck_2843_ = !lean_is_exclusive(v_fst_2828_);
if (v_isSharedCheck_2843_ == 0)
{
v___x_2833_ = v_fst_2828_;
v_isShared_2834_ = v_isSharedCheck_2843_;
goto v_resetjp_2832_;
}
else
{
lean_inc(v_snd_2831_);
lean_inc(v_fst_2830_);
lean_dec(v_fst_2828_);
v___x_2833_ = lean_box(0);
v_isShared_2834_ = v_isSharedCheck_2843_;
goto v_resetjp_2832_;
}
v_resetjp_2832_:
{
lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___f_2837_; lean_object* v___x_2839_; 
v___x_2835_ = lean_box(v___x_2820_);
v___x_2836_ = lean_box(v___x_2825_);
lean_inc(v_toBind_2824_);
lean_inc(v_toPure_2821_);
v___f_2837_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__3___boxed), 13, 12);
lean_closure_set(v___f_2837_, 0, v_p_2817_);
lean_closure_set(v___f_2837_, 1, v_fst_2830_);
lean_closure_set(v___f_2837_, 2, v_fst_2818_);
lean_closure_set(v___f_2837_, 3, v_snd_2831_);
lean_closure_set(v___f_2837_, 4, v_e_u2081_2819_);
lean_closure_set(v___f_2837_, 5, v___x_2835_);
lean_closure_set(v___f_2837_, 6, v_toPure_2821_);
lean_closure_set(v___f_2837_, 7, v_re_2822_);
lean_closure_set(v___f_2837_, 8, v_inst_2823_);
lean_closure_set(v___f_2837_, 9, v_toBind_2824_);
lean_closure_set(v___f_2837_, 10, v___x_2836_);
lean_closure_set(v___f_2837_, 11, v_inst_2826_);
lean_inc(v_snd_2829_);
if (v_isShared_2834_ == 0)
{
lean_ctor_set(v___x_2833_, 1, v_snd_2829_);
lean_ctor_set(v___x_2833_, 0, v_snd_2829_);
v___x_2839_ = v___x_2833_;
goto v_reusejp_2838_;
}
else
{
lean_object* v_reuseFailAlloc_2842_; 
v_reuseFailAlloc_2842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2842_, 0, v_snd_2829_);
lean_ctor_set(v_reuseFailAlloc_2842_, 1, v_snd_2829_);
v___x_2839_ = v_reuseFailAlloc_2842_;
goto v_reusejp_2838_;
}
v_reusejp_2838_:
{
lean_object* v___x_2840_; lean_object* v___x_2841_; 
v___x_2840_ = lean_apply_2(v_toPure_2821_, lean_box(0), v___x_2839_);
v___x_2841_ = lean_apply_4(v_toBind_2824_, lean_box(0), lean_box(0), v___x_2840_, v___f_2837_);
return v___x_2841_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__1___boxed(lean_object* v_p_2844_, lean_object* v_fst_2845_, lean_object* v_e_u2081_2846_, lean_object* v___x_2847_, lean_object* v_toPure_2848_, lean_object* v_re_2849_, lean_object* v_inst_2850_, lean_object* v_toBind_2851_, lean_object* v___x_2852_, lean_object* v_inst_2853_, lean_object* v_____x_2854_){
_start:
{
uint8_t v___x_2605__boxed_2855_; uint8_t v___x_2607__boxed_2856_; lean_object* v_res_2857_; 
v___x_2605__boxed_2855_ = lean_unbox(v___x_2847_);
v___x_2607__boxed_2856_ = lean_unbox(v___x_2852_);
v_res_2857_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__1(v_p_2844_, v_fst_2845_, v_e_u2081_2846_, v___x_2605__boxed_2855_, v_toPure_2848_, v_re_2849_, v_inst_2850_, v_toBind_2851_, v___x_2607__boxed_2856_, v_inst_2853_, v_____x_2854_);
return v_res_2857_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__4(lean_object* v_p_2858_, lean_object* v_e_u2081_2859_, uint8_t v___x_2860_, lean_object* v_toPure_2861_, lean_object* v_re_2862_, lean_object* v_inst_2863_, lean_object* v_toBind_2864_, uint8_t v___x_2865_, lean_object* v_inst_2866_, lean_object* v_inst_2867_, lean_object* v_____x_2868_){
_start:
{
lean_object* v_fst_2869_; lean_object* v_snd_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; lean_object* v___f_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; 
v_fst_2869_ = lean_ctor_get(v_____x_2868_, 0);
lean_inc(v_fst_2869_);
v_snd_2870_ = lean_ctor_get(v_____x_2868_, 1);
lean_inc(v_snd_2870_);
lean_dec_ref(v_____x_2868_);
v___x_2871_ = lean_box(v___x_2860_);
v___x_2872_ = lean_box(v___x_2865_);
lean_inc(v_toBind_2864_);
lean_inc(v_re_2862_);
v___f_2873_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__1___boxed), 11, 10);
lean_closure_set(v___f_2873_, 0, v_p_2858_);
lean_closure_set(v___f_2873_, 1, v_fst_2869_);
lean_closure_set(v___f_2873_, 2, v_e_u2081_2859_);
lean_closure_set(v___f_2873_, 3, v___x_2871_);
lean_closure_set(v___f_2873_, 4, v_toPure_2861_);
lean_closure_set(v___f_2873_, 5, v_re_2862_);
lean_closure_set(v___f_2873_, 6, v_inst_2863_);
lean_closure_set(v___f_2873_, 7, v_toBind_2864_);
lean_closure_set(v___f_2873_, 8, v___x_2872_);
lean_closure_set(v___f_2873_, 9, v_inst_2866_);
v___x_2874_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg(v_inst_2867_, v_re_2862_, v_snd_2870_);
v___x_2875_ = lean_apply_4(v_toBind_2864_, lean_box(0), lean_box(0), v___x_2874_, v___f_2873_);
return v___x_2875_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__4___boxed(lean_object* v_p_2876_, lean_object* v_e_u2081_2877_, lean_object* v___x_2878_, lean_object* v_toPure_2879_, lean_object* v_re_2880_, lean_object* v_inst_2881_, lean_object* v_toBind_2882_, lean_object* v___x_2883_, lean_object* v_inst_2884_, lean_object* v_inst_2885_, lean_object* v_____x_2886_){
_start:
{
uint8_t v___x_2654__boxed_2887_; uint8_t v___x_2656__boxed_2888_; lean_object* v_res_2889_; 
v___x_2654__boxed_2887_ = lean_unbox(v___x_2878_);
v___x_2656__boxed_2888_ = lean_unbox(v___x_2883_);
v_res_2889_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__4(v_p_2876_, v_e_u2081_2877_, v___x_2654__boxed_2887_, v_toPure_2879_, v_re_2880_, v_inst_2881_, v_toBind_2882_, v___x_2656__boxed_2888_, v_inst_2884_, v_inst_2885_, v_____x_2886_);
return v_res_2889_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg(lean_object* v_inst_2890_, lean_object* v_inst_2891_, lean_object* v_inst_2892_, lean_object* v_e_u2081_2893_, lean_object* v_n_2894_, lean_object* v_a_2895_, lean_object* v_a_2896_){
_start:
{
lean_object* v_re_2897_; 
v_re_2897_ = lean_ctor_get(v_n_2894_, 1);
if (lean_obj_tag(v_re_2897_) == 1)
{
lean_object* v_toApplicative_2898_; lean_object* v___x_2900_; uint8_t v_isShared_2901_; uint8_t v_isSharedCheck_2910_; 
lean_dec_ref(v_e_u2081_2893_);
lean_dec(v_inst_2892_);
lean_dec(v_inst_2891_);
v_toApplicative_2898_ = lean_ctor_get(v_inst_2890_, 0);
v_isSharedCheck_2910_ = !lean_is_exclusive(v_inst_2890_);
if (v_isSharedCheck_2910_ == 0)
{
lean_object* v_unused_2911_; 
v_unused_2911_ = lean_ctor_get(v_inst_2890_, 1);
lean_dec(v_unused_2911_);
v___x_2900_ = v_inst_2890_;
v_isShared_2901_ = v_isSharedCheck_2910_;
goto v_resetjp_2899_;
}
else
{
lean_inc(v_toApplicative_2898_);
lean_dec(v_inst_2890_);
v___x_2900_ = lean_box(0);
v_isShared_2901_ = v_isSharedCheck_2910_;
goto v_resetjp_2899_;
}
v_resetjp_2899_:
{
uint8_t v_kept_2902_; lean_object* v_toPure_2903_; uint8_t v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2907_; 
v_kept_2902_ = lean_ctor_get_uint8(v_n_2894_, sizeof(void*)*3);
lean_dec_ref(v_n_2894_);
v_toPure_2903_ = lean_ctor_get(v_toApplicative_2898_, 1);
lean_inc(v_toPure_2903_);
lean_dec_ref(v_toApplicative_2898_);
v___x_2904_ = 0;
v___x_2905_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2905_, 0, v_kept_2902_);
lean_ctor_set_uint8(v___x_2905_, 1, v___x_2904_);
if (v_isShared_2901_ == 0)
{
lean_ctor_set(v___x_2900_, 1, v_a_2896_);
lean_ctor_set(v___x_2900_, 0, v___x_2905_);
v___x_2907_ = v___x_2900_;
goto v_reusejp_2906_;
}
else
{
lean_object* v_reuseFailAlloc_2909_; 
v_reuseFailAlloc_2909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2909_, 0, v___x_2905_);
lean_ctor_set(v_reuseFailAlloc_2909_, 1, v_a_2896_);
v___x_2907_ = v_reuseFailAlloc_2909_;
goto v_reusejp_2906_;
}
v_reusejp_2906_:
{
lean_object* v___x_2908_; 
v___x_2908_ = lean_apply_2(v_toPure_2903_, lean_box(0), v___x_2907_);
return v___x_2908_;
}
}
}
else
{
lean_object* v_toApplicative_2912_; lean_object* v_p_2913_; lean_object* v_toBind_2914_; lean_object* v_toPure_2915_; uint8_t v___x_2916_; uint8_t v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___f_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; lean_object* v___x_2923_; 
lean_inc(v_re_2897_);
v_toApplicative_2912_ = lean_ctor_get(v_inst_2890_, 0);
v_p_2913_ = lean_ctor_get(v_n_2894_, 2);
lean_inc(v_p_2913_);
lean_dec_ref(v_n_2894_);
v_toBind_2914_ = lean_ctor_get(v_inst_2890_, 1);
lean_inc_n(v_toBind_2914_, 2);
v_toPure_2915_ = lean_ctor_get(v_toApplicative_2912_, 1);
lean_inc_n(v_toPure_2915_, 2);
v___x_2916_ = 0;
v___x_2917_ = 1;
v___x_2918_ = lean_box(v___x_2917_);
v___x_2919_ = lean_box(v___x_2916_);
v___f_2920_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__4___boxed), 11, 10);
lean_closure_set(v___f_2920_, 0, v_p_2913_);
lean_closure_set(v___f_2920_, 1, v_e_u2081_2893_);
lean_closure_set(v___f_2920_, 2, v___x_2918_);
lean_closure_set(v___f_2920_, 3, v_toPure_2915_);
lean_closure_set(v___f_2920_, 4, v_re_2897_);
lean_closure_set(v___f_2920_, 5, v_inst_2892_);
lean_closure_set(v___f_2920_, 6, v_toBind_2914_);
lean_closure_set(v___f_2920_, 7, v___x_2919_);
lean_closure_set(v___f_2920_, 8, v_inst_2891_);
lean_closure_set(v___f_2920_, 9, v_inst_2890_);
lean_inc_ref(v_a_2895_);
v___x_2921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2921_, 0, v_a_2895_);
lean_ctor_set(v___x_2921_, 1, v_a_2896_);
v___x_2922_ = lean_apply_2(v_toPure_2915_, lean_box(0), v___x_2921_);
v___x_2923_ = lean_apply_4(v_toBind_2914_, lean_box(0), lean_box(0), v___x_2922_, v___f_2920_);
return v___x_2923_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___boxed(lean_object* v_inst_2924_, lean_object* v_inst_2925_, lean_object* v_inst_2926_, lean_object* v_e_u2081_2927_, lean_object* v_n_2928_, lean_object* v_a_2929_, lean_object* v_a_2930_){
_start:
{
lean_object* v_res_2931_; 
v_res_2931_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg(v_inst_2924_, v_inst_2925_, v_inst_2926_, v_e_u2081_2927_, v_n_2928_, v_a_2929_, v_a_2930_);
lean_dec_ref(v_a_2929_);
return v_res_2931_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify(lean_object* v_m_2932_, lean_object* v_inst_2933_, lean_object* v_inst_2934_, lean_object* v_inst_2935_, lean_object* v_e_u2081_2936_, lean_object* v_n_2937_, lean_object* v_a_2938_, lean_object* v_a_2939_){
_start:
{
lean_object* v___x_2940_; 
v___x_2940_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg(v_inst_2933_, v_inst_2934_, v_inst_2935_, v_e_u2081_2936_, v_n_2937_, v_a_2938_, v_a_2939_);
return v___x_2940_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___boxed(lean_object* v_m_2941_, lean_object* v_inst_2942_, lean_object* v_inst_2943_, lean_object* v_inst_2944_, lean_object* v_e_u2081_2945_, lean_object* v_n_2946_, lean_object* v_a_2947_, lean_object* v_a_2948_){
_start:
{
lean_object* v_res_2949_; 
v_res_2949_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify(v_m_2941_, v_inst_2942_, v_inst_2943_, v_inst_2944_, v_e_u2081_2945_, v_n_2946_, v_a_2947_, v_a_2948_);
lean_dec_ref(v_a_2947_);
return v_res_2949_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___lam__0(lean_object* v_snd_2950_, lean_object* v_toPure_2951_, lean_object* v_a_2952_){
_start:
{
lean_object* v___x_2953_; lean_object* v___x_2954_; 
v___x_2953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2953_, 0, v_a_2952_);
lean_ctor_set(v___x_2953_, 1, v_snd_2950_);
v___x_2954_ = lean_apply_2(v_toPure_2951_, lean_box(0), v___x_2953_);
return v___x_2954_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___lam__1(lean_object* v_toApplicative_2955_, lean_object* v_e_2956_, lean_object* v_e_u2081_2957_, lean_object* v_r_2958_, lean_object* v_inst_2959_, lean_object* v_toBind_2960_, lean_object* v_____x_2961_){
_start:
{
lean_object* v_fst_2962_; lean_object* v_snd_2963_; lean_object* v_toPure_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___f_2967_; lean_object* v___x_2968_; 
v_fst_2962_ = lean_ctor_get(v_____x_2961_, 0);
lean_inc(v_fst_2962_);
v_snd_2963_ = lean_ctor_get(v_____x_2961_, 1);
lean_inc(v_snd_2963_);
lean_dec_ref(v_____x_2961_);
v_toPure_2964_ = lean_ctor_get(v_toApplicative_2955_, 1);
lean_inc(v_toPure_2964_);
lean_dec_ref(v_toApplicative_2955_);
v___x_2965_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults___boxed), 11, 4);
lean_closure_set(v___x_2965_, 0, v_e_2956_);
lean_closure_set(v___x_2965_, 1, v_e_u2081_2957_);
lean_closure_set(v___x_2965_, 2, v_r_2958_);
lean_closure_set(v___x_2965_, 3, v_fst_2962_);
v___x_2966_ = lean_apply_2(v_inst_2959_, lean_box(0), v___x_2965_);
v___f_2967_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2967_, 0, v_snd_2963_);
lean_closure_set(v___f_2967_, 1, v_toPure_2964_);
v___x_2968_ = lean_apply_4(v_toBind_2960_, lean_box(0), lean_box(0), v___x_2966_, v___f_2967_);
return v___x_2968_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(lean_object* v_inst_2969_, lean_object* v_inst_2970_, lean_object* v_inst_2971_, lean_object* v_e_2972_, lean_object* v_n_2973_, lean_object* v_a_2974_, lean_object* v_a_2975_){
_start:
{
lean_object* v_r_2976_; lean_object* v_toApplicative_2977_; lean_object* v_toBind_2978_; lean_object* v_e_u2081_2979_; lean_object* v___f_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; 
v_r_2976_ = lean_ctor_get(v_n_2973_, 0);
v_toApplicative_2977_ = lean_ctor_get(v_inst_2969_, 0);
v_toBind_2978_ = lean_ctor_get(v_inst_2969_, 1);
lean_inc_n(v_toBind_2978_, 2);
v_e_u2081_2979_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_e_2972_, v_r_2976_);
lean_inc(v_inst_2970_);
lean_inc_ref(v_r_2976_);
lean_inc_ref(v_e_u2081_2979_);
lean_inc_ref(v_toApplicative_2977_);
v___f_2980_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___lam__1), 7, 6);
lean_closure_set(v___f_2980_, 0, v_toApplicative_2977_);
lean_closure_set(v___f_2980_, 1, v_e_2972_);
lean_closure_set(v___f_2980_, 2, v_e_u2081_2979_);
lean_closure_set(v___f_2980_, 3, v_r_2976_);
lean_closure_set(v___f_2980_, 4, v_inst_2970_);
lean_closure_set(v___f_2980_, 5, v_toBind_2978_);
v___x_2981_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg(v_inst_2969_, v_inst_2970_, v_inst_2971_, v_e_u2081_2979_, v_n_2973_, v_a_2974_, v_a_2975_);
v___x_2982_ = lean_apply_4(v_toBind_2978_, lean_box(0), lean_box(0), v___x_2981_, v___f_2980_);
return v___x_2982_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___boxed(lean_object* v_inst_2983_, lean_object* v_inst_2984_, lean_object* v_inst_2985_, lean_object* v_e_2986_, lean_object* v_n_2987_, lean_object* v_a_2988_, lean_object* v_a_2989_){
_start:
{
lean_object* v_res_2990_; 
v_res_2990_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_2983_, v_inst_2984_, v_inst_2985_, v_e_2986_, v_n_2987_, v_a_2988_, v_a_2989_);
lean_dec_ref(v_a_2988_);
return v_res_2990_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode(lean_object* v_m_2991_, lean_object* v_inst_2992_, lean_object* v_inst_2993_, lean_object* v_inst_2994_, lean_object* v_e_2995_, lean_object* v_n_2996_, lean_object* v_a_2997_, lean_object* v_a_2998_){
_start:
{
lean_object* v___x_2999_; 
v___x_2999_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_2992_, v_inst_2993_, v_inst_2994_, v_e_2995_, v_n_2996_, v_a_2997_, v_a_2998_);
return v___x_2999_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___boxed(lean_object* v_m_3000_, lean_object* v_inst_3001_, lean_object* v_inst_3002_, lean_object* v_inst_3003_, lean_object* v_e_3004_, lean_object* v_n_3005_, lean_object* v_a_3006_, lean_object* v_a_3007_){
_start:
{
lean_object* v_res_3008_; 
v_res_3008_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode(v_m_3000_, v_inst_3001_, v_inst_3002_, v_inst_3003_, v_e_3004_, v_n_3005_, v_a_3006_, v_a_3007_);
lean_dec_ref(v_a_3006_);
return v_res_3008_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__0(lean_object* v_re_3009_, lean_object* v_p_3010_, uint8_t v_kept_3011_, lean_object* v_toPure_3012_, lean_object* v_____x_3013_){
_start:
{
lean_object* v_fst_3014_; lean_object* v_snd_3015_; lean_object* v___x_3017_; uint8_t v_isShared_3018_; uint8_t v_isSharedCheck_3024_; 
v_fst_3014_ = lean_ctor_get(v_____x_3013_, 0);
v_snd_3015_ = lean_ctor_get(v_____x_3013_, 1);
v_isSharedCheck_3024_ = !lean_is_exclusive(v_____x_3013_);
if (v_isSharedCheck_3024_ == 0)
{
v___x_3017_ = v_____x_3013_;
v_isShared_3018_ = v_isSharedCheck_3024_;
goto v_resetjp_3016_;
}
else
{
lean_inc(v_snd_3015_);
lean_inc(v_fst_3014_);
lean_dec(v_____x_3013_);
v___x_3017_ = lean_box(0);
v_isShared_3018_ = v_isSharedCheck_3024_;
goto v_resetjp_3016_;
}
v_resetjp_3016_:
{
lean_object* v___x_3019_; lean_object* v___x_3021_; 
v___x_3019_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3019_, 0, v_fst_3014_);
lean_ctor_set(v___x_3019_, 1, v_re_3009_);
lean_ctor_set(v___x_3019_, 2, v_p_3010_);
lean_ctor_set_uint8(v___x_3019_, sizeof(void*)*3, v_kept_3011_);
if (v_isShared_3018_ == 0)
{
lean_ctor_set(v___x_3017_, 0, v___x_3019_);
v___x_3021_ = v___x_3017_;
goto v_reusejp_3020_;
}
else
{
lean_object* v_reuseFailAlloc_3023_; 
v_reuseFailAlloc_3023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3023_, 0, v___x_3019_);
lean_ctor_set(v_reuseFailAlloc_3023_, 1, v_snd_3015_);
v___x_3021_ = v_reuseFailAlloc_3023_;
goto v_reusejp_3020_;
}
v_reusejp_3020_:
{
lean_object* v___x_3022_; 
v___x_3022_ = lean_apply_2(v_toPure_3012_, lean_box(0), v___x_3021_);
return v___x_3022_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__0___boxed(lean_object* v_re_3025_, lean_object* v_p_3026_, lean_object* v_kept_3027_, lean_object* v_toPure_3028_, lean_object* v_____x_3029_){
_start:
{
uint8_t v_kept_boxed_3030_; lean_object* v_res_3031_; 
v_kept_boxed_3030_ = lean_unbox(v_kept_3027_);
v_res_3031_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__0(v_re_3025_, v_p_3026_, v_kept_boxed_3030_, v_toPure_3028_, v_____x_3029_);
return v_res_3031_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__1(lean_object* v_a_3032_, lean_object* v_toPure_3033_, lean_object* v_a_3034_){
_start:
{
lean_object* v___x_3035_; lean_object* v___x_3036_; 
v___x_3035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3035_, 0, v_a_3034_);
lean_ctor_set(v___x_3035_, 1, v_a_3032_);
v___x_3036_ = lean_apply_2(v_toPure_3033_, lean_box(0), v___x_3035_);
return v___x_3036_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(lean_object* v_inst_3037_, lean_object* v_inst_3038_, lean_object* v_e_3039_, lean_object* v_e_u2082_3040_, lean_object* v_r_u2081_3041_, lean_object* v_n_3042_, lean_object* v_a_3043_){
_start:
{
lean_object* v_toApplicative_3044_; lean_object* v_r_3045_; lean_object* v_re_3046_; lean_object* v_p_3047_; uint8_t v_kept_3048_; lean_object* v_toBind_3049_; lean_object* v_toPure_3050_; lean_object* v___x_3051_; lean_object* v___f_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___f_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; 
v_toApplicative_3044_ = lean_ctor_get(v_inst_3037_, 0);
lean_inc_ref(v_toApplicative_3044_);
v_r_3045_ = lean_ctor_get(v_n_3042_, 0);
lean_inc_ref(v_r_3045_);
v_re_3046_ = lean_ctor_get(v_n_3042_, 1);
lean_inc(v_re_3046_);
v_p_3047_ = lean_ctor_get(v_n_3042_, 2);
lean_inc(v_p_3047_);
v_kept_3048_ = lean_ctor_get_uint8(v_n_3042_, sizeof(void*)*3);
lean_dec_ref(v_n_3042_);
v_toBind_3049_ = lean_ctor_get(v_inst_3037_, 1);
lean_inc_n(v_toBind_3049_, 2);
lean_dec_ref(v_inst_3037_);
v_toPure_3050_ = lean_ctor_get(v_toApplicative_3044_, 1);
lean_inc_n(v_toPure_3050_, 2);
lean_dec_ref(v_toApplicative_3044_);
v___x_3051_ = lean_box(v_kept_3048_);
v___f_3052_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_3052_, 0, v_re_3046_);
lean_closure_set(v___f_3052_, 1, v_p_3047_);
lean_closure_set(v___f_3052_, 2, v___x_3051_);
lean_closure_set(v___f_3052_, 3, v_toPure_3050_);
v___x_3053_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults___boxed), 11, 4);
lean_closure_set(v___x_3053_, 0, v_e_3039_);
lean_closure_set(v___x_3053_, 1, v_e_u2082_3040_);
lean_closure_set(v___x_3053_, 2, v_r_u2081_3041_);
lean_closure_set(v___x_3053_, 3, v_r_3045_);
v___x_3054_ = lean_apply_2(v_inst_3038_, lean_box(0), v___x_3053_);
v___f_3055_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3055_, 0, v_a_3043_);
lean_closure_set(v___f_3055_, 1, v_toPure_3050_);
v___x_3056_ = lean_apply_4(v_toBind_3049_, lean_box(0), lean_box(0), v___x_3054_, v___f_3055_);
v___x_3057_ = lean_apply_4(v_toBind_3049_, lean_box(0), lean_box(0), v___x_3056_, v___f_3052_);
return v___x_3057_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode(lean_object* v_m_3058_, lean_object* v_inst_3059_, lean_object* v_inst_3060_, lean_object* v_e_3061_, lean_object* v_e_u2082_3062_, lean_object* v_r_u2081_3063_, lean_object* v_n_3064_, lean_object* v_a_3065_, lean_object* v_a_3066_){
_start:
{
lean_object* v___x_3067_; 
v___x_3067_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(v_inst_3059_, v_inst_3060_, v_e_3061_, v_e_u2082_3062_, v_r_u2081_3063_, v_n_3064_, v_a_3066_);
return v___x_3067_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___boxed(lean_object* v_m_3068_, lean_object* v_inst_3069_, lean_object* v_inst_3070_, lean_object* v_e_3071_, lean_object* v_e_u2082_3072_, lean_object* v_r_u2081_3073_, lean_object* v_n_3074_, lean_object* v_a_3075_, lean_object* v_a_3076_){
_start:
{
lean_object* v_res_3077_; 
v_res_3077_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode(v_m_3068_, v_inst_3069_, v_inst_3070_, v_e_3071_, v_e_u2082_3072_, v_r_u2081_3073_, v_n_3074_, v_a_3075_, v_a_3076_);
lean_dec_ref(v_a_3075_);
return v_res_3077_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__0(lean_object* v_k_3078_, lean_object* v_toPure_3079_, uint8_t v_integers_3080_, lean_object* v_____x_3081_){
_start:
{
lean_object* v_fst_3082_; lean_object* v_snd_3083_; lean_object* v___x_3085_; uint8_t v_isShared_3086_; uint8_t v_isSharedCheck_3104_; 
v_fst_3082_ = lean_ctor_get(v_____x_3081_, 0);
v_snd_3083_ = lean_ctor_get(v_____x_3081_, 1);
v_isSharedCheck_3104_ = !lean_is_exclusive(v_____x_3081_);
if (v_isSharedCheck_3104_ == 0)
{
v___x_3085_ = v_____x_3081_;
v_isShared_3086_ = v_isSharedCheck_3104_;
goto v_resetjp_3084_;
}
else
{
lean_inc(v_snd_3083_);
lean_inc(v_fst_3082_);
lean_dec(v_____x_3081_);
v___x_3085_ = lean_box(0);
v_isShared_3086_ = v_isSharedCheck_3104_;
goto v_resetjp_3084_;
}
v_resetjp_3084_:
{
lean_object* v___y_3088_; 
if (v_integers_3080_ == 0)
{
lean_object* v___x_3099_; lean_object* v___x_3100_; 
lean_inc(v_fst_3082_);
v___x_3099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3099_, 0, v_fst_3082_);
lean_inc(v_k_3078_);
v___x_3100_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3100_, 0, v_k_3078_);
lean_ctor_set(v___x_3100_, 1, v___x_3099_);
v___y_3088_ = v___x_3100_;
goto v___jp_3087_;
}
else
{
lean_object* v___x_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; 
lean_inc(v_k_3078_);
v___x_3101_ = lean_nat_to_int(v_k_3078_);
lean_inc(v_fst_3082_);
v___x_3102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3102_, 0, v_fst_3082_);
v___x_3103_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_3103_, 0, v___x_3101_);
lean_ctor_set(v___x_3103_, 1, v___x_3102_);
v___y_3088_ = v___x_3103_;
goto v___jp_3087_;
}
v___jp_3087_:
{
uint8_t v___x_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3096_; 
v___x_3089_ = 0;
v___x_3090_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__0));
v___x_3091_ = lean_nat_to_int(v_k_3078_);
v___x_3092_ = lean_box(0);
v___x_3093_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3093_, 0, v___x_3091_);
lean_ctor_set(v___x_3093_, 1, v_fst_3082_);
lean_ctor_set(v___x_3093_, 2, v___x_3092_);
v___x_3094_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3094_, 0, v___x_3090_);
lean_ctor_set(v___x_3094_, 1, v___y_3088_);
lean_ctor_set(v___x_3094_, 2, v___x_3093_);
lean_ctor_set_uint8(v___x_3094_, sizeof(void*)*3, v___x_3089_);
if (v_isShared_3086_ == 0)
{
lean_ctor_set(v___x_3085_, 0, v___x_3094_);
v___x_3096_ = v___x_3085_;
goto v_reusejp_3095_;
}
else
{
lean_object* v_reuseFailAlloc_3098_; 
v_reuseFailAlloc_3098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3098_, 0, v___x_3094_);
lean_ctor_set(v_reuseFailAlloc_3098_, 1, v_snd_3083_);
v___x_3096_ = v_reuseFailAlloc_3098_;
goto v_reusejp_3095_;
}
v_reusejp_3095_:
{
lean_object* v___x_3097_; 
v___x_3097_ = lean_apply_2(v_toPure_3079_, lean_box(0), v___x_3096_);
return v___x_3097_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__0___boxed(lean_object* v_k_3105_, lean_object* v_toPure_3106_, lean_object* v_integers_3107_, lean_object* v_____x_3108_){
_start:
{
uint8_t v_integers_boxed_3109_; lean_object* v_res_3110_; 
v_integers_boxed_3109_ = lean_unbox(v_integers_3107_);
v_res_3110_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__0(v_k_3105_, v_toPure_3106_, v_integers_boxed_3109_, v_____x_3108_);
return v_res_3110_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__1(lean_object* v_inst_3111_, lean_object* v_toBind_3112_, lean_object* v___f_3113_, lean_object* v_____x_3114_){
_start:
{
lean_object* v_fst_3115_; lean_object* v_snd_3116_; lean_object* v___x_3117_; lean_object* v___x_3118_; 
v_fst_3115_ = lean_ctor_get(v_____x_3114_, 0);
lean_inc(v_fst_3115_);
v_snd_3116_ = lean_ctor_get(v_____x_3114_, 1);
lean_inc(v_snd_3116_);
lean_dec_ref(v_____x_3114_);
v___x_3117_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg(v_inst_3111_, v_fst_3115_, v_snd_3116_);
v___x_3118_ = lean_apply_4(v_toBind_3112_, lean_box(0), lean_box(0), v___x_3117_, v___f_3113_);
return v___x_3118_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__2(lean_object* v_k_3119_, lean_object* v_toPure_3120_, lean_object* v_inst_3121_, lean_object* v_toBind_3122_, lean_object* v_inst_3123_, lean_object* v_____x_3124_){
_start:
{
lean_object* v_fst_3125_; lean_object* v_snd_3126_; lean_object* v_type_3127_; uint8_t v_integers_3128_; lean_object* v___x_3129_; lean_object* v___f_3130_; lean_object* v___f_3131_; lean_object* v___x_3132_; uint8_t v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; 
v_fst_3125_ = lean_ctor_get(v_____x_3124_, 0);
lean_inc(v_fst_3125_);
v_snd_3126_ = lean_ctor_get(v_____x_3124_, 1);
lean_inc(v_snd_3126_);
lean_dec_ref(v_____x_3124_);
v_type_3127_ = lean_ctor_get(v_fst_3125_, 1);
lean_inc_ref(v_type_3127_);
v_integers_3128_ = lean_ctor_get_uint8(v_fst_3125_, sizeof(void*)*11);
lean_dec(v_fst_3125_);
v___x_3129_ = lean_box(v_integers_3128_);
v___f_3130_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3130_, 0, v_k_3119_);
lean_closure_set(v___f_3130_, 1, v_toPure_3120_);
lean_closure_set(v___f_3130_, 2, v___x_3129_);
lean_inc(v_toBind_3122_);
lean_inc_ref(v_inst_3121_);
v___f_3131_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__1), 4, 3);
lean_closure_set(v___f_3131_, 0, v_inst_3121_);
lean_closure_set(v___f_3131_, 1, v_toBind_3122_);
lean_closure_set(v___f_3131_, 2, v___f_3130_);
v___x_3132_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_3133_ = l_Lean_Expr_isConstOf(v_type_3127_, v___x_3132_);
lean_dec_ref(v_type_3127_);
v___x_3134_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg(v_inst_3121_, v_inst_3123_, v___x_3133_, v_snd_3126_);
v___x_3135_ = lean_apply_4(v_toBind_3122_, lean_box(0), lean_box(0), v___x_3134_, v___f_3131_);
return v___x_3135_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg(lean_object* v_inst_3136_, lean_object* v_inst_3137_, lean_object* v_k_3138_, lean_object* v_a_3139_, lean_object* v_a_3140_){
_start:
{
lean_object* v_toApplicative_3141_; lean_object* v_toBind_3142_; lean_object* v_toPure_3143_; lean_object* v___f_3144_; lean_object* v___x_3145_; lean_object* v___x_3146_; lean_object* v___x_3147_; 
v_toApplicative_3141_ = lean_ctor_get(v_inst_3136_, 0);
v_toBind_3142_ = lean_ctor_get(v_inst_3136_, 1);
lean_inc_n(v_toBind_3142_, 2);
v_toPure_3143_ = lean_ctor_get(v_toApplicative_3141_, 1);
lean_inc_n(v_toPure_3143_, 2);
v___f_3144_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__2), 6, 5);
lean_closure_set(v___f_3144_, 0, v_k_3138_);
lean_closure_set(v___f_3144_, 1, v_toPure_3143_);
lean_closure_set(v___f_3144_, 2, v_inst_3136_);
lean_closure_set(v___f_3144_, 3, v_toBind_3142_);
lean_closure_set(v___f_3144_, 4, v_inst_3137_);
lean_inc_ref(v_a_3139_);
v___x_3145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3145_, 0, v_a_3139_);
lean_ctor_set(v___x_3145_, 1, v_a_3140_);
v___x_3146_ = lean_apply_2(v_toPure_3143_, lean_box(0), v___x_3145_);
v___x_3147_ = lean_apply_4(v_toBind_3142_, lean_box(0), lean_box(0), v___x_3146_, v___f_3144_);
return v___x_3147_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___boxed(lean_object* v_inst_3148_, lean_object* v_inst_3149_, lean_object* v_k_3150_, lean_object* v_a_3151_, lean_object* v_a_3152_){
_start:
{
lean_object* v_res_3153_; 
v_res_3153_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg(v_inst_3148_, v_inst_3149_, v_k_3150_, v_a_3151_, v_a_3152_);
lean_dec_ref(v_a_3151_);
return v_res_3153_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode(lean_object* v_m_3154_, lean_object* v_inst_3155_, lean_object* v_inst_3156_, lean_object* v_k_3157_, lean_object* v_a_3158_, lean_object* v_a_3159_){
_start:
{
lean_object* v___x_3160_; 
v___x_3160_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg(v_inst_3155_, v_inst_3156_, v_k_3157_, v_a_3158_, v_a_3159_);
return v___x_3160_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___boxed(lean_object* v_m_3161_, lean_object* v_inst_3162_, lean_object* v_inst_3163_, lean_object* v_k_3164_, lean_object* v_a_3165_, lean_object* v_a_3166_){
_start:
{
lean_object* v_res_3167_; 
v_res_3167_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode(v_m_3161_, v_inst_3162_, v_inst_3163_, v_k_3164_, v_a_3165_, v_a_3166_);
lean_dec_ref(v_a_3165_);
return v_res_3167_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__0(lean_object* v_inst_3168_, lean_object* v_inst_3169_, lean_object* v_e_3170_, lean_object* v___x_3171_, lean_object* v_r_3172_, lean_object* v_____x_3173_){
_start:
{
lean_object* v_fst_3174_; lean_object* v_snd_3175_; lean_object* v___x_3176_; 
v_fst_3174_ = lean_ctor_get(v_____x_3173_, 0);
lean_inc(v_fst_3174_);
v_snd_3175_ = lean_ctor_get(v_____x_3173_, 1);
lean_inc(v_snd_3175_);
lean_dec_ref(v_____x_3173_);
v___x_3176_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(v_inst_3168_, v_inst_3169_, v_e_3170_, v___x_3171_, v_r_3172_, v_fst_3174_, v_snd_3175_);
return v___x_3176_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__11(lean_object* v_a_3177_, lean_object* v_b_3178_){
_start:
{
lean_object* v___x_3179_; 
v___x_3179_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3179_, 0, v_a_3177_);
lean_ctor_set(v___x_3179_, 1, v_b_3178_);
return v___x_3179_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__8(lean_object* v_pa_3180_, lean_object* v_pb_3181_){
_start:
{
lean_object* v___x_3182_; lean_object* v___x_3183_; lean_object* v___x_3184_; 
v___x_3182_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10);
v___x_3183_ = l_Lean_Grind_Linarith_Poly_mul(v_pb_3181_, v___x_3182_);
v___x_3184_ = l_Lean_Grind_Linarith_Poly_combine(v_pa_3180_, v___x_3183_);
return v___x_3184_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__5(lean_object* v_k_3185_, lean_object* v_re_3186_){
_start:
{
lean_object* v___x_3187_; lean_object* v___x_3188_; 
v___x_3187_ = l_Int_toNat(v_k_3185_);
v___x_3188_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3188_, 0, v___x_3187_);
lean_ctor_set(v___x_3188_, 1, v_re_3186_);
return v___x_3188_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__5___boxed(lean_object* v_k_3189_, lean_object* v_re_3190_){
_start:
{
lean_object* v_res_3191_; 
v_res_3191_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__5(v_k_3189_, v_re_3190_);
lean_dec(v_k_3189_);
return v_res_3191_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__10(lean_object* v_e_3192_, lean_object* v_inst_3193_, lean_object* v_____x_3194_){
_start:
{
lean_object* v_fst_3195_; lean_object* v_snd_3196_; lean_object* v___x_3197_; uint8_t v___x_3198_; lean_object* v___x_3199_; 
v_fst_3195_ = lean_ctor_get(v_____x_3194_, 0);
lean_inc(v_fst_3195_);
v_snd_3196_ = lean_ctor_get(v_____x_3194_, 1);
lean_inc(v_snd_3196_);
lean_dec_ref(v_____x_3194_);
v___x_3197_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_e_3192_, v_fst_3195_);
v___x_3198_ = 1;
v___x_3199_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_3193_, v___x_3197_, v_fst_3195_, v___x_3198_, v_snd_3196_);
return v___x_3199_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__10___boxed(lean_object* v_e_3200_, lean_object* v_inst_3201_, lean_object* v_____x_3202_){
_start:
{
lean_object* v_res_3203_; 
v_res_3203_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__10(v_e_3200_, v_inst_3201_, v_____x_3202_);
lean_dec_ref(v_e_3200_);
return v_res_3203_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__3(lean_object* v___y_3204_, lean_object* v_toPure_3205_, lean_object* v_a_3206_){
_start:
{
lean_object* v___x_3207_; lean_object* v___x_3208_; 
v___x_3207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3207_, 0, v_a_3206_);
lean_ctor_set(v___x_3207_, 1, v___y_3204_);
v___x_3208_ = lean_apply_2(v_toPure_3205_, lean_box(0), v___x_3207_);
return v___x_3208_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__4(lean_object* v_e_3209_, lean_object* v_inst_3210_, lean_object* v_toPure_3211_, lean_object* v_toBind_3212_, lean_object* v___f_3213_, lean_object* v_fa_3214_, lean_object* v_f_3215_, lean_object* v_a_3216_, lean_object* v_b_3217_, lean_object* v_ra_3218_, lean_object* v_rb_3219_, lean_object* v_h_u2081_3220_, lean_object* v_h_u2082_3221_, lean_object* v___y_3222_, lean_object* v___y_3223_){
_start:
{
lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___f_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; 
v___x_3224_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___boxed), 16, 9);
lean_closure_set(v___x_3224_, 0, v_e_3209_);
lean_closure_set(v___x_3224_, 1, v_fa_3214_);
lean_closure_set(v___x_3224_, 2, v_f_3215_);
lean_closure_set(v___x_3224_, 3, v_a_3216_);
lean_closure_set(v___x_3224_, 4, v_b_3217_);
lean_closure_set(v___x_3224_, 5, v_ra_3218_);
lean_closure_set(v___x_3224_, 6, v_rb_3219_);
lean_closure_set(v___x_3224_, 7, lean_box(0));
lean_closure_set(v___x_3224_, 8, lean_box(0));
v___x_3225_ = lean_apply_2(v_inst_3210_, lean_box(0), v___x_3224_);
v___f_3226_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__3), 3, 2);
lean_closure_set(v___f_3226_, 0, v___y_3223_);
lean_closure_set(v___f_3226_, 1, v_toPure_3211_);
lean_inc(v_toBind_3212_);
v___x_3227_ = lean_apply_4(v_toBind_3212_, lean_box(0), lean_box(0), v___x_3225_, v___f_3226_);
v___x_3228_ = lean_apply_4(v_toBind_3212_, lean_box(0), lean_box(0), v___x_3227_, v___f_3213_);
return v___x_3228_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__4___boxed(lean_object* v_e_3229_, lean_object* v_inst_3230_, lean_object* v_toPure_3231_, lean_object* v_toBind_3232_, lean_object* v___f_3233_, lean_object* v_fa_3234_, lean_object* v_f_3235_, lean_object* v_a_3236_, lean_object* v_b_3237_, lean_object* v_ra_3238_, lean_object* v_rb_3239_, lean_object* v_h_u2081_3240_, lean_object* v_h_u2082_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_){
_start:
{
lean_object* v_res_3244_; 
v_res_3244_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__4(v_e_3229_, v_inst_3230_, v_toPure_3231_, v_toBind_3232_, v___f_3233_, v_fa_3234_, v_f_3235_, v_a_3236_, v_b_3237_, v_ra_3238_, v_rb_3239_, v_h_u2081_3240_, v_h_u2082_3241_, v___y_3242_, v___y_3243_);
lean_dec_ref(v___y_3242_);
return v_res_3244_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__9(lean_object* v_a_3245_, lean_object* v_b_3246_){
_start:
{
lean_object* v___x_3247_; 
v___x_3247_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_3247_, 0, v_a_3245_);
lean_ctor_set(v___x_3247_, 1, v_b_3246_);
return v___x_3247_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__25(lean_object* v_toPure_3248_, lean_object* v_toBind_3249_, lean_object* v___x_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_){
_start:
{
lean_object* v___f_3253_; lean_object* v___x_3254_; 
v___f_3253_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__3), 3, 2);
lean_closure_set(v___f_3253_, 0, v___y_3252_);
lean_closure_set(v___f_3253_, 1, v_toPure_3248_);
v___x_3254_ = lean_apply_4(v_toBind_3249_, lean_box(0), lean_box(0), v___x_3250_, v___f_3253_);
return v___x_3254_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__25___boxed(lean_object* v_toPure_3255_, lean_object* v_toBind_3256_, lean_object* v___x_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_){
_start:
{
lean_object* v_res_3260_; 
v_res_3260_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__25(v_toPure_3255_, v_toBind_3256_, v___x_3257_, v___y_3258_, v___y_3259_);
lean_dec_ref(v___y_3258_);
return v_res_3260_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17(lean_object* v_snd_3261_, lean_object* v_toPure_3262_, lean_object* v_a_3263_){
_start:
{
lean_object* v___x_3264_; lean_object* v___x_3265_; 
v___x_3264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3264_, 0, v_a_3263_);
lean_ctor_set(v___x_3264_, 1, v_snd_3261_);
v___x_3265_ = lean_apply_2(v_toPure_3262_, lean_box(0), v___x_3264_);
return v___x_3265_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__38(lean_object* v_e_3266_, lean_object* v_fn_3267_, lean_object* v_arg_3268_, lean_object* v_inst_3269_, lean_object* v_toPure_3270_, lean_object* v_toBind_3271_, lean_object* v___f_3272_, lean_object* v_____x_3273_){
_start:
{
lean_object* v_fst_3274_; lean_object* v_snd_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; lean_object* v___f_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; 
v_fst_3274_ = lean_ctor_get(v_____x_3273_, 0);
lean_inc(v_fst_3274_);
v_snd_3275_ = lean_ctor_get(v_____x_3273_, 1);
lean_inc(v_snd_3275_);
lean_dec_ref(v_____x_3273_);
v___x_3276_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkCongrArg___boxed), 12, 5);
lean_closure_set(v___x_3276_, 0, v_e_3266_);
lean_closure_set(v___x_3276_, 1, v_fn_3267_);
lean_closure_set(v___x_3276_, 2, v_arg_3268_);
lean_closure_set(v___x_3276_, 3, v_fst_3274_);
lean_closure_set(v___x_3276_, 4, lean_box(0));
v___x_3277_ = lean_apply_2(v_inst_3269_, lean_box(0), v___x_3276_);
v___f_3278_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_3278_, 0, v_snd_3275_);
lean_closure_set(v___f_3278_, 1, v_toPure_3270_);
lean_inc(v_toBind_3271_);
v___x_3279_ = lean_apply_4(v_toBind_3271_, lean_box(0), lean_box(0), v___x_3277_, v___f_3278_);
v___x_3280_ = lean_apply_4(v_toBind_3271_, lean_box(0), lean_box(0), v___x_3279_, v___f_3272_);
return v___x_3280_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13(lean_object* v_snd_3281_, lean_object* v_toPure_3282_, lean_object* v_a_3283_){
_start:
{
lean_object* v___x_3284_; lean_object* v___x_3285_; 
v___x_3284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3284_, 0, v_a_3283_);
lean_ctor_set(v___x_3284_, 1, v_snd_3281_);
v___x_3285_ = lean_apply_2(v_toPure_3282_, lean_box(0), v___x_3284_);
return v___x_3285_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__44(lean_object* v_inst_3286_, lean_object* v_inst_3287_, lean_object* v_a_3288_, uint8_t v___x_3289_, lean_object* v_toPure_3290_, lean_object* v_e_3291_, lean_object* v_toBind_3292_, lean_object* v___f_3293_, lean_object* v_____x_3294_){
_start:
{
lean_object* v_fst_3295_; 
v_fst_3295_ = lean_ctor_get(v_____x_3294_, 0);
if (lean_obj_tag(v_fst_3295_) == 1)
{
lean_object* v_snd_3296_; lean_object* v___x_3298_; uint8_t v_isShared_3299_; uint8_t v_isSharedCheck_3312_; 
lean_inc_ref(v_fst_3295_);
lean_dec(v___f_3293_);
lean_dec(v_toBind_3292_);
lean_dec_ref(v_e_3291_);
v_snd_3296_ = lean_ctor_get(v_____x_3294_, 1);
v_isSharedCheck_3312_ = !lean_is_exclusive(v_____x_3294_);
if (v_isSharedCheck_3312_ == 0)
{
lean_object* v_unused_3313_; 
v_unused_3313_ = lean_ctor_get(v_____x_3294_, 0);
lean_dec(v_unused_3313_);
v___x_3298_ = v_____x_3294_;
v_isShared_3299_ = v_isSharedCheck_3312_;
goto v_resetjp_3297_;
}
else
{
lean_inc(v_snd_3296_);
lean_dec(v_____x_3294_);
v___x_3298_ = lean_box(0);
v_isShared_3299_ = v_isSharedCheck_3312_;
goto v_resetjp_3297_;
}
v_resetjp_3297_:
{
lean_object* v_val_3300_; lean_object* v___x_3301_; uint8_t v___x_3302_; 
v_val_3300_ = lean_ctor_get(v_fst_3295_, 0);
lean_inc(v_val_3300_);
lean_dec_ref_known(v_fst_3295_, 1);
v___x_3301_ = lean_unsigned_to_nat(0u);
v___x_3302_ = lean_nat_dec_eq(v_val_3300_, v___x_3301_);
if (v___x_3302_ == 0)
{
lean_object* v___x_3303_; 
lean_del_object(v___x_3298_);
lean_dec(v_toPure_3290_);
v___x_3303_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg(v_inst_3286_, v_inst_3287_, v_val_3300_, v_a_3288_, v_snd_3296_);
return v___x_3303_;
}
else
{
lean_object* v___x_3304_; lean_object* v___x_3305_; lean_object* v___x_3306_; lean_object* v___x_3307_; lean_object* v___x_3309_; 
lean_dec(v_val_3300_);
lean_dec(v_inst_3287_);
lean_dec_ref(v_inst_3286_);
v___x_3304_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3304_, 0, v___x_3289_);
lean_ctor_set_uint8(v___x_3304_, 1, v___x_3289_);
v___x_3305_ = lean_box(0);
v___x_3306_ = lean_box(0);
v___x_3307_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3307_, 0, v___x_3304_);
lean_ctor_set(v___x_3307_, 1, v___x_3305_);
lean_ctor_set(v___x_3307_, 2, v___x_3306_);
lean_ctor_set_uint8(v___x_3307_, sizeof(void*)*3, v___x_3289_);
if (v_isShared_3299_ == 0)
{
lean_ctor_set(v___x_3298_, 0, v___x_3307_);
v___x_3309_ = v___x_3298_;
goto v_reusejp_3308_;
}
else
{
lean_object* v_reuseFailAlloc_3311_; 
v_reuseFailAlloc_3311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3311_, 0, v___x_3307_);
lean_ctor_set(v_reuseFailAlloc_3311_, 1, v_snd_3296_);
v___x_3309_ = v_reuseFailAlloc_3311_;
goto v_reusejp_3308_;
}
v_reusejp_3308_:
{
lean_object* v___x_3310_; 
v___x_3310_ = lean_apply_2(v_toPure_3290_, lean_box(0), v___x_3309_);
return v___x_3310_;
}
}
}
}
else
{
lean_object* v_snd_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v___f_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; 
lean_dec_ref(v_inst_3286_);
v_snd_3314_ = lean_ctor_get(v_____x_3294_, 1);
lean_inc(v_snd_3314_);
lean_dec_ref(v_____x_3294_);
v___x_3315_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed), 8, 1);
lean_closure_set(v___x_3315_, 0, v_e_3291_);
v___x_3316_ = lean_apply_2(v_inst_3287_, lean_box(0), v___x_3315_);
v___f_3317_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13), 3, 2);
lean_closure_set(v___f_3317_, 0, v_snd_3314_);
lean_closure_set(v___f_3317_, 1, v_toPure_3290_);
lean_inc(v_toBind_3292_);
v___x_3318_ = lean_apply_4(v_toBind_3292_, lean_box(0), lean_box(0), v___x_3316_, v___f_3317_);
v___x_3319_ = lean_apply_4(v_toBind_3292_, lean_box(0), lean_box(0), v___x_3318_, v___f_3293_);
return v___x_3319_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__44___boxed(lean_object* v_inst_3320_, lean_object* v_inst_3321_, lean_object* v_a_3322_, lean_object* v___x_3323_, lean_object* v_toPure_3324_, lean_object* v_e_3325_, lean_object* v_toBind_3326_, lean_object* v___f_3327_, lean_object* v_____x_3328_){
_start:
{
uint8_t v___x_18966__boxed_3329_; lean_object* v_res_3330_; 
v___x_18966__boxed_3329_ = lean_unbox(v___x_3323_);
v_res_3330_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__44(v_inst_3320_, v_inst_3321_, v_a_3322_, v___x_18966__boxed_3329_, v_toPure_3324_, v_e_3325_, v_toBind_3326_, v___f_3327_, v_____x_3328_);
lean_dec_ref(v_a_3322_);
return v_res_3330_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__0(void){
_start:
{
lean_object* v___x_3331_; lean_object* v___f_3332_; 
v___x_3331_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___f_3332_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3332_, 0, v___x_3331_);
return v___f_3332_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41(lean_object* v___f_3335_, lean_object* v_a_3336_, lean_object* v_toBind_3337_, lean_object* v___f_3338_, lean_object* v_arg_3339_, lean_object* v_fst_3340_, uint8_t v___x_3341_, lean_object* v_toPure_3342_, lean_object* v_____x_3343_){
_start:
{
lean_object* v_fst_3344_; lean_object* v_snd_3345_; lean_object* v___x_3347_; uint8_t v_isShared_3348_; uint8_t v_isSharedCheck_3368_; 
v_fst_3344_ = lean_ctor_get(v_____x_3343_, 0);
v_snd_3345_ = lean_ctor_get(v_____x_3343_, 1);
v_isSharedCheck_3368_ = !lean_is_exclusive(v_____x_3343_);
if (v_isSharedCheck_3368_ == 0)
{
v___x_3347_ = v_____x_3343_;
v_isShared_3348_ = v_isSharedCheck_3368_;
goto v_resetjp_3346_;
}
else
{
lean_inc(v_snd_3345_);
lean_inc(v_fst_3344_);
lean_dec(v_____x_3343_);
v___x_3347_ = lean_box(0);
v_isShared_3348_ = v_isSharedCheck_3368_;
goto v_resetjp_3346_;
}
v_resetjp_3346_:
{
lean_object* v___f_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; uint8_t v___x_3355_; 
v___f_3352_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__0);
v___x_3353_ = l_Lean_Expr_rawNatLit_x3f(v_arg_3339_);
v___x_3354_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__1));
v___x_3355_ = l_instBEqOption_beq___redArg(v___f_3352_, v___x_3353_, v___x_3354_);
if (v___x_3355_ == 0)
{
lean_del_object(v___x_3347_);
lean_dec(v_fst_3344_);
lean_dec(v_toPure_3342_);
goto v___jp_3349_;
}
else
{
lean_object* v_zeroNum_3356_; size_t v___x_3357_; size_t v___x_3358_; uint8_t v___x_3359_; 
v_zeroNum_3356_ = lean_ctor_get(v_fst_3340_, 6);
v___x_3357_ = lean_ptr_addr(v_zeroNum_3356_);
v___x_3358_ = lean_ptr_addr(v_fst_3344_);
lean_dec(v_fst_3344_);
v___x_3359_ = lean_usize_dec_eq(v___x_3357_, v___x_3358_);
if (v___x_3359_ == 0)
{
lean_del_object(v___x_3347_);
lean_dec(v_toPure_3342_);
goto v___jp_3349_;
}
else
{
lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; lean_object* v___x_3363_; lean_object* v___x_3365_; 
lean_dec(v___f_3338_);
lean_dec(v_toBind_3337_);
lean_dec(v___f_3335_);
v___x_3360_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3360_, 0, v___x_3341_);
lean_ctor_set_uint8(v___x_3360_, 1, v___x_3341_);
v___x_3361_ = lean_box(0);
v___x_3362_ = lean_box(0);
v___x_3363_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3363_, 0, v___x_3360_);
lean_ctor_set(v___x_3363_, 1, v___x_3361_);
lean_ctor_set(v___x_3363_, 2, v___x_3362_);
lean_ctor_set_uint8(v___x_3363_, sizeof(void*)*3, v___x_3341_);
if (v_isShared_3348_ == 0)
{
lean_ctor_set(v___x_3347_, 0, v___x_3363_);
v___x_3365_ = v___x_3347_;
goto v_reusejp_3364_;
}
else
{
lean_object* v_reuseFailAlloc_3367_; 
v_reuseFailAlloc_3367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3367_, 0, v___x_3363_);
lean_ctor_set(v_reuseFailAlloc_3367_, 1, v_snd_3345_);
v___x_3365_ = v_reuseFailAlloc_3367_;
goto v_reusejp_3364_;
}
v_reusejp_3364_:
{
lean_object* v___x_3366_; 
v___x_3366_ = lean_apply_2(v_toPure_3342_, lean_box(0), v___x_3365_);
return v___x_3366_;
}
}
}
v___jp_3349_:
{
lean_object* v___x_3350_; lean_object* v___x_3351_; 
lean_inc_ref(v_a_3336_);
v___x_3350_ = lean_apply_2(v___f_3335_, v_a_3336_, v_snd_3345_);
v___x_3351_ = lean_apply_4(v_toBind_3337_, lean_box(0), lean_box(0), v___x_3350_, v___f_3338_);
return v___x_3351_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___boxed(lean_object* v___f_3369_, lean_object* v_a_3370_, lean_object* v_toBind_3371_, lean_object* v___f_3372_, lean_object* v_arg_3373_, lean_object* v_fst_3374_, lean_object* v___x_3375_, lean_object* v_toPure_3376_, lean_object* v_____x_3377_){
_start:
{
uint8_t v___x_19041__boxed_3378_; lean_object* v_res_3379_; 
v___x_19041__boxed_3378_ = lean_unbox(v___x_3375_);
v_res_3379_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41(v___f_3369_, v_a_3370_, v_toBind_3371_, v___f_3372_, v_arg_3373_, v_fst_3374_, v___x_19041__boxed_3378_, v_toPure_3376_, v_____x_3377_);
lean_dec_ref(v_fst_3374_);
lean_dec_ref(v_a_3370_);
return v_res_3379_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__36(lean_object* v_inst_3380_, lean_object* v_e_3381_, uint8_t v___x_3382_, lean_object* v_____x_3383_){
_start:
{
lean_object* v_fst_3384_; lean_object* v_snd_3385_; lean_object* v___x_3386_; 
v_fst_3384_ = lean_ctor_get(v_____x_3383_, 0);
lean_inc(v_fst_3384_);
v_snd_3385_ = lean_ctor_get(v_____x_3383_, 1);
lean_inc(v_snd_3385_);
lean_dec_ref(v_____x_3383_);
v___x_3386_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_3380_, v_e_3381_, v_fst_3384_, v___x_3382_, v_snd_3385_);
return v___x_3386_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__36___boxed(lean_object* v_inst_3387_, lean_object* v_e_3388_, lean_object* v___x_3389_, lean_object* v_____x_3390_){
_start:
{
uint8_t v___x_19108__boxed_3391_; lean_object* v_res_3392_; 
v___x_19108__boxed_3391_ = lean_unbox(v___x_3389_);
v_res_3392_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__36(v_inst_3387_, v_e_3388_, v___x_19108__boxed_3391_, v_____x_3390_);
return v_res_3392_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__35(lean_object* v___f_3393_, lean_object* v___y_3394_, lean_object* v_____x_3395_){
_start:
{
lean_object* v_fst_3396_; lean_object* v_snd_3397_; lean_object* v___x_3398_; 
v_fst_3396_ = lean_ctor_get(v_____x_3395_, 0);
lean_inc(v_fst_3396_);
v_snd_3397_ = lean_ctor_get(v_____x_3395_, 1);
lean_inc(v_snd_3397_);
lean_dec_ref(v_____x_3395_);
lean_inc_ref(v___y_3394_);
v___x_3398_ = lean_apply_3(v___f_3393_, v_fst_3396_, v___y_3394_, v_snd_3397_);
return v___x_3398_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__35___boxed(lean_object* v___f_3399_, lean_object* v___y_3400_, lean_object* v_____x_3401_){
_start:
{
lean_object* v_res_3402_; 
v_res_3402_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__35(v___f_3399_, v___y_3400_, v_____x_3401_);
lean_dec_ref(v___y_3400_);
return v_res_3402_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__37(lean_object* v_fst_3403_, uint8_t v___x_3404_, lean_object* v_toPure_3405_, lean_object* v_____x_3406_){
_start:
{
lean_object* v_fst_3407_; lean_object* v_snd_3408_; lean_object* v___x_3410_; uint8_t v_isShared_3411_; uint8_t v_isSharedCheck_3429_; 
v_fst_3407_ = lean_ctor_get(v_____x_3406_, 0);
v_snd_3408_ = lean_ctor_get(v_____x_3406_, 1);
v_isSharedCheck_3429_ = !lean_is_exclusive(v_____x_3406_);
if (v_isSharedCheck_3429_ == 0)
{
v___x_3410_ = v_____x_3406_;
v_isShared_3411_ = v_isSharedCheck_3429_;
goto v_resetjp_3409_;
}
else
{
lean_inc(v_snd_3408_);
lean_inc(v_fst_3407_);
lean_dec(v_____x_3406_);
v___x_3410_ = lean_box(0);
v_isShared_3411_ = v_isSharedCheck_3429_;
goto v_resetjp_3409_;
}
v_resetjp_3409_:
{
lean_object* v_re_3412_; lean_object* v_p_3413_; lean_object* v___x_3415_; uint8_t v_isShared_3416_; uint8_t v_isSharedCheck_3427_; 
v_re_3412_ = lean_ctor_get(v_fst_3403_, 1);
v_p_3413_ = lean_ctor_get(v_fst_3403_, 2);
v_isSharedCheck_3427_ = !lean_is_exclusive(v_fst_3403_);
if (v_isSharedCheck_3427_ == 0)
{
lean_object* v_unused_3428_; 
v_unused_3428_ = lean_ctor_get(v_fst_3403_, 0);
lean_dec(v_unused_3428_);
v___x_3415_ = v_fst_3403_;
v_isShared_3416_ = v_isSharedCheck_3427_;
goto v_resetjp_3414_;
}
else
{
lean_inc(v_p_3413_);
lean_inc(v_re_3412_);
lean_dec(v_fst_3403_);
v___x_3415_ = lean_box(0);
v_isShared_3416_ = v_isSharedCheck_3427_;
goto v_resetjp_3414_;
}
v_resetjp_3414_:
{
lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3421_; 
v___x_3417_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3417_, 0, v_re_3412_);
v___x_3418_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10);
v___x_3419_ = l_Lean_Grind_Linarith_Poly_mul(v_p_3413_, v___x_3418_);
if (v_isShared_3416_ == 0)
{
lean_ctor_set(v___x_3415_, 2, v___x_3419_);
lean_ctor_set(v___x_3415_, 1, v___x_3417_);
lean_ctor_set(v___x_3415_, 0, v_fst_3407_);
v___x_3421_ = v___x_3415_;
goto v_reusejp_3420_;
}
else
{
lean_object* v_reuseFailAlloc_3426_; 
v_reuseFailAlloc_3426_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3426_, 0, v_fst_3407_);
lean_ctor_set(v_reuseFailAlloc_3426_, 1, v___x_3417_);
lean_ctor_set(v_reuseFailAlloc_3426_, 2, v___x_3419_);
v___x_3421_ = v_reuseFailAlloc_3426_;
goto v_reusejp_3420_;
}
v_reusejp_3420_:
{
lean_object* v___x_3423_; 
lean_ctor_set_uint8(v___x_3421_, sizeof(void*)*3, v___x_3404_);
if (v_isShared_3411_ == 0)
{
lean_ctor_set(v___x_3410_, 0, v___x_3421_);
v___x_3423_ = v___x_3410_;
goto v_reusejp_3422_;
}
else
{
lean_object* v_reuseFailAlloc_3425_; 
v_reuseFailAlloc_3425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3425_, 0, v___x_3421_);
lean_ctor_set(v_reuseFailAlloc_3425_, 1, v_snd_3408_);
v___x_3423_ = v_reuseFailAlloc_3425_;
goto v_reusejp_3422_;
}
v_reusejp_3422_:
{
lean_object* v___x_3424_; 
v___x_3424_ = lean_apply_2(v_toPure_3405_, lean_box(0), v___x_3423_);
return v___x_3424_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__37___boxed(lean_object* v_fst_3430_, lean_object* v___x_3431_, lean_object* v_toPure_3432_, lean_object* v_____x_3433_){
_start:
{
uint8_t v___x_19142__boxed_3434_; lean_object* v_res_3435_; 
v___x_19142__boxed_3434_ = lean_unbox(v___x_3431_);
v_res_3435_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__37(v_fst_3430_, v___x_19142__boxed_3434_, v_toPure_3432_, v_____x_3433_);
return v_res_3435_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__26(lean_object* v_snd_3436_, lean_object* v_toPure_3437_, lean_object* v_a_3438_){
_start:
{
lean_object* v___x_3439_; lean_object* v___x_3440_; 
v___x_3439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3439_, 0, v_a_3438_);
lean_ctor_set(v___x_3439_, 1, v_snd_3436_);
v___x_3440_ = lean_apply_2(v_toPure_3437_, lean_box(0), v___x_3439_);
return v___x_3440_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__42(lean_object* v_toPure_3441_, lean_object* v_toBind_3442_, lean_object* v___x_3443_, lean_object* v___f_3444_, lean_object* v_fst_3445_, lean_object* v_e_3446_, lean_object* v_fn_3447_, lean_object* v_arg_3448_, lean_object* v_inst_3449_, lean_object* v___f_3450_, lean_object* v_____x_3451_){
_start:
{
lean_object* v_fst_3452_; uint8_t v___x_3453_; 
v_fst_3452_ = lean_ctor_get(v_____x_3451_, 0);
v___x_3453_ = lean_unbox(v_fst_3452_);
if (v___x_3453_ == 0)
{
lean_object* v_snd_3454_; lean_object* v___f_3455_; lean_object* v___x_3456_; lean_object* v___x_3457_; 
lean_dec(v___f_3450_);
lean_dec(v_inst_3449_);
lean_dec_ref(v_arg_3448_);
lean_dec_ref(v_fn_3447_);
lean_dec_ref(v_e_3446_);
lean_dec_ref(v_fst_3445_);
v_snd_3454_ = lean_ctor_get(v_____x_3451_, 1);
lean_inc(v_snd_3454_);
lean_dec_ref(v_____x_3451_);
v___f_3455_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__26), 3, 2);
lean_closure_set(v___f_3455_, 0, v_snd_3454_);
lean_closure_set(v___f_3455_, 1, v_toPure_3441_);
lean_inc(v_toBind_3442_);
v___x_3456_ = lean_apply_4(v_toBind_3442_, lean_box(0), lean_box(0), v___x_3443_, v___f_3455_);
v___x_3457_ = lean_apply_4(v_toBind_3442_, lean_box(0), lean_box(0), v___x_3456_, v___f_3444_);
return v___x_3457_;
}
else
{
lean_object* v_snd_3458_; lean_object* v_r_3459_; lean_object* v___x_3460_; lean_object* v___x_3461_; lean_object* v___f_3462_; lean_object* v___x_3463_; lean_object* v___x_3464_; 
lean_dec(v___f_3444_);
lean_dec(v___x_3443_);
v_snd_3458_ = lean_ctor_get(v_____x_3451_, 1);
lean_inc(v_snd_3458_);
lean_dec_ref(v_____x_3451_);
v_r_3459_ = lean_ctor_get(v_fst_3445_, 0);
lean_inc_ref(v_r_3459_);
lean_dec_ref(v_fst_3445_);
v___x_3460_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkCongrArg___boxed), 12, 5);
lean_closure_set(v___x_3460_, 0, v_e_3446_);
lean_closure_set(v___x_3460_, 1, v_fn_3447_);
lean_closure_set(v___x_3460_, 2, v_arg_3448_);
lean_closure_set(v___x_3460_, 3, v_r_3459_);
lean_closure_set(v___x_3460_, 4, lean_box(0));
v___x_3461_ = lean_apply_2(v_inst_3449_, lean_box(0), v___x_3460_);
v___f_3462_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_3462_, 0, v_snd_3458_);
lean_closure_set(v___f_3462_, 1, v_toPure_3441_);
lean_inc(v_toBind_3442_);
v___x_3463_ = lean_apply_4(v_toBind_3442_, lean_box(0), lean_box(0), v___x_3461_, v___f_3462_);
v___x_3464_ = lean_apply_4(v_toBind_3442_, lean_box(0), lean_box(0), v___x_3463_, v___f_3450_);
return v___x_3464_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__39(lean_object* v_inst_3465_, lean_object* v_inst_3466_, lean_object* v_inst_3467_, lean_object* v_arg_3468_, lean_object* v_fst_3469_, lean_object* v_a_3470_, lean_object* v_toBind_3471_, lean_object* v___f_3472_, lean_object* v_____x_3473_){
_start:
{
lean_object* v_snd_3474_; lean_object* v___x_3475_; lean_object* v___x_3476_; 
v_snd_3474_ = lean_ctor_get(v_____x_3473_, 1);
lean_inc(v_snd_3474_);
lean_dec_ref(v_____x_3473_);
v___x_3475_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3465_, v_inst_3466_, v_inst_3467_, v_arg_3468_, v_fst_3469_, v_a_3470_, v_snd_3474_);
v___x_3476_ = lean_apply_4(v_toBind_3471_, lean_box(0), lean_box(0), v___x_3475_, v___f_3472_);
return v___x_3476_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__39___boxed(lean_object* v_inst_3477_, lean_object* v_inst_3478_, lean_object* v_inst_3479_, lean_object* v_arg_3480_, lean_object* v_fst_3481_, lean_object* v_a_3482_, lean_object* v_toBind_3483_, lean_object* v___f_3484_, lean_object* v_____x_3485_){
_start:
{
lean_object* v_res_3486_; 
v_res_3486_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__39(v_inst_3477_, v_inst_3478_, v_inst_3479_, v_arg_3480_, v_fst_3481_, v_a_3482_, v_toBind_3483_, v___f_3484_, v_____x_3485_);
lean_dec_ref(v_a_3482_);
return v_res_3486_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__40(uint8_t v___x_3487_, lean_object* v_toPure_3488_, lean_object* v_inst_3489_, lean_object* v_inst_3490_, lean_object* v_inst_3491_, lean_object* v_arg_3492_, lean_object* v_a_3493_, lean_object* v_toBind_3494_, lean_object* v___f_3495_, lean_object* v___x_3496_, lean_object* v_e_3497_, lean_object* v_fn_3498_, lean_object* v_val_3499_, lean_object* v_____x_3500_){
_start:
{
lean_object* v_fst_3501_; lean_object* v_snd_3502_; lean_object* v___x_3503_; lean_object* v___f_3504_; lean_object* v___f_3505_; lean_object* v___f_3506_; lean_object* v___x_3507_; lean_object* v___x_3508_; 
v_fst_3501_ = lean_ctor_get(v_____x_3500_, 0);
lean_inc_n(v_fst_3501_, 3);
v_snd_3502_ = lean_ctor_get(v_____x_3500_, 1);
lean_inc(v_snd_3502_);
lean_dec_ref(v_____x_3500_);
v___x_3503_ = lean_box(v___x_3487_);
lean_inc(v_toPure_3488_);
v___f_3504_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__37___boxed), 4, 3);
lean_closure_set(v___f_3504_, 0, v_fst_3501_);
lean_closure_set(v___f_3504_, 1, v___x_3503_);
lean_closure_set(v___f_3504_, 2, v_toPure_3488_);
lean_inc_n(v_toBind_3494_, 2);
lean_inc_ref(v_a_3493_);
lean_inc_ref(v_arg_3492_);
lean_inc_n(v_inst_3490_, 2);
lean_inc_ref(v_inst_3489_);
v___f_3505_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__39___boxed), 9, 8);
lean_closure_set(v___f_3505_, 0, v_inst_3489_);
lean_closure_set(v___f_3505_, 1, v_inst_3490_);
lean_closure_set(v___f_3505_, 2, v_inst_3491_);
lean_closure_set(v___f_3505_, 3, v_arg_3492_);
lean_closure_set(v___f_3505_, 4, v_fst_3501_);
lean_closure_set(v___f_3505_, 5, v_a_3493_);
lean_closure_set(v___f_3505_, 6, v_toBind_3494_);
lean_closure_set(v___f_3505_, 7, v___f_3495_);
lean_inc_ref(v_fn_3498_);
v___f_3506_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__42), 11, 10);
lean_closure_set(v___f_3506_, 0, v_toPure_3488_);
lean_closure_set(v___f_3506_, 1, v_toBind_3494_);
lean_closure_set(v___f_3506_, 2, v___x_3496_);
lean_closure_set(v___f_3506_, 3, v___f_3505_);
lean_closure_set(v___f_3506_, 4, v_fst_3501_);
lean_closure_set(v___f_3506_, 5, v_e_3497_);
lean_closure_set(v___f_3506_, 6, v_fn_3498_);
lean_closure_set(v___f_3506_, 7, v_arg_3492_);
lean_closure_set(v___f_3506_, 8, v_inst_3490_);
lean_closure_set(v___f_3506_, 9, v___f_3504_);
v___x_3507_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(v_inst_3489_, v_inst_3490_, v_val_3499_, v_fn_3498_, v_snd_3502_);
v___x_3508_ = lean_apply_4(v_toBind_3494_, lean_box(0), lean_box(0), v___x_3507_, v___f_3506_);
return v___x_3508_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__40___boxed(lean_object* v___x_3509_, lean_object* v_toPure_3510_, lean_object* v_inst_3511_, lean_object* v_inst_3512_, lean_object* v_inst_3513_, lean_object* v_arg_3514_, lean_object* v_a_3515_, lean_object* v_toBind_3516_, lean_object* v___f_3517_, lean_object* v___x_3518_, lean_object* v_e_3519_, lean_object* v_fn_3520_, lean_object* v_val_3521_, lean_object* v_____x_3522_){
_start:
{
uint8_t v___x_19268__boxed_3523_; lean_object* v_res_3524_; 
v___x_19268__boxed_3523_ = lean_unbox(v___x_3509_);
v_res_3524_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__40(v___x_19268__boxed_3523_, v_toPure_3510_, v_inst_3511_, v_inst_3512_, v_inst_3513_, v_arg_3514_, v_a_3515_, v_toBind_3516_, v___f_3517_, v___x_3518_, v_e_3519_, v_fn_3520_, v_val_3521_, v_____x_3522_);
lean_dec_ref(v_a_3515_);
return v_res_3524_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__12(lean_object* v_expr_3525_, lean_object* v_inst_3526_, lean_object* v_inst_3527_, lean_object* v_e_3528_, lean_object* v_fst_3529_, lean_object* v_____x_3530_){
_start:
{
lean_object* v_fst_3531_; lean_object* v_snd_3532_; uint8_t v___x_3533_; lean_object* v___x_3534_; lean_object* v___x_3535_; 
v_fst_3531_ = lean_ctor_get(v_____x_3530_, 0);
lean_inc(v_fst_3531_);
v_snd_3532_ = lean_ctor_get(v_____x_3530_, 1);
lean_inc(v_snd_3532_);
lean_dec_ref(v_____x_3530_);
v___x_3533_ = 0;
lean_inc_ref(v_expr_3525_);
v___x_3534_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3534_, 0, v_expr_3525_);
lean_ctor_set(v___x_3534_, 1, v_fst_3531_);
lean_ctor_set_uint8(v___x_3534_, sizeof(void*)*2, v___x_3533_);
lean_ctor_set_uint8(v___x_3534_, sizeof(void*)*2 + 1, v___x_3533_);
v___x_3535_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(v_inst_3526_, v_inst_3527_, v_e_3528_, v_expr_3525_, v___x_3534_, v_fst_3529_, v_snd_3532_);
return v___x_3535_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__14(lean_object* v_expr_3536_, lean_object* v_inst_3537_, lean_object* v_inst_3538_, lean_object* v_e_3539_, lean_object* v_toPure_3540_, lean_object* v_toBind_3541_, lean_object* v_____x_3542_){
_start:
{
lean_object* v_fst_3543_; lean_object* v_snd_3544_; lean_object* v___f_3545_; lean_object* v___x_3546_; lean_object* v___x_3547_; lean_object* v___f_3548_; lean_object* v___x_3549_; lean_object* v___x_3550_; 
v_fst_3543_ = lean_ctor_get(v_____x_3542_, 0);
lean_inc(v_fst_3543_);
v_snd_3544_ = lean_ctor_get(v_____x_3542_, 1);
lean_inc(v_snd_3544_);
lean_dec_ref(v_____x_3542_);
lean_inc(v_inst_3538_);
lean_inc_ref(v_expr_3536_);
v___f_3545_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__12), 6, 5);
lean_closure_set(v___f_3545_, 0, v_expr_3536_);
lean_closure_set(v___f_3545_, 1, v_inst_3537_);
lean_closure_set(v___f_3545_, 2, v_inst_3538_);
lean_closure_set(v___f_3545_, 3, v_e_3539_);
lean_closure_set(v___f_3545_, 4, v_fst_3543_);
v___x_3546_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_mkEqRefl___boxed), 8, 1);
lean_closure_set(v___x_3546_, 0, v_expr_3536_);
v___x_3547_ = lean_apply_2(v_inst_3538_, lean_box(0), v___x_3546_);
v___f_3548_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13), 3, 2);
lean_closure_set(v___f_3548_, 0, v_snd_3544_);
lean_closure_set(v___f_3548_, 1, v_toPure_3540_);
lean_inc(v_toBind_3541_);
v___x_3549_ = lean_apply_4(v_toBind_3541_, lean_box(0), lean_box(0), v___x_3547_, v___f_3548_);
v___x_3550_ = lean_apply_4(v_toBind_3541_, lean_box(0), lean_box(0), v___x_3549_, v___f_3545_);
return v___x_3550_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15(lean_object* v___f_3551_, lean_object* v_fn_3552_, lean_object* v_fn_3553_, lean_object* v_arg_3554_, lean_object* v_arg_3555_, lean_object* v_fst_3556_, lean_object* v___y_3557_, lean_object* v_____x_3558_){
_start:
{
lean_object* v_fst_3559_; lean_object* v_snd_3560_; lean_object* v___x_3561_; 
v_fst_3559_ = lean_ctor_get(v_____x_3558_, 0);
lean_inc(v_fst_3559_);
v_snd_3560_ = lean_ctor_get(v_____x_3558_, 1);
lean_inc(v_snd_3560_);
lean_dec_ref(v_____x_3558_);
lean_inc_ref(v___y_3557_);
v___x_3561_ = lean_apply_10(v___f_3551_, v_fn_3552_, v_fn_3553_, v_arg_3554_, v_arg_3555_, v_fst_3556_, v_fst_3559_, lean_box(0), lean_box(0), v___y_3557_, v_snd_3560_);
return v___x_3561_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15___boxed(lean_object* v___f_3562_, lean_object* v_fn_3563_, lean_object* v_fn_3564_, lean_object* v_arg_3565_, lean_object* v_arg_3566_, lean_object* v_fst_3567_, lean_object* v___y_3568_, lean_object* v_____x_3569_){
_start:
{
lean_object* v_res_3570_; 
v_res_3570_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15(v___f_3562_, v_fn_3563_, v_fn_3564_, v_arg_3565_, v_arg_3566_, v_fst_3567_, v___y_3568_, v_____x_3569_);
lean_dec_ref(v___y_3568_);
return v_res_3570_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__27(lean_object* v___f_3571_, lean_object* v_fn_3572_, lean_object* v_fn_3573_, lean_object* v_arg_3574_, lean_object* v_arg_3575_, lean_object* v___y_3576_, lean_object* v_inst_3577_, lean_object* v_inst_3578_, lean_object* v_inst_3579_, lean_object* v_fst_3580_, lean_object* v_toBind_3581_, lean_object* v_____x_3582_){
_start:
{
lean_object* v_fst_3583_; lean_object* v_snd_3584_; lean_object* v___f_3585_; lean_object* v___x_3586_; lean_object* v___x_3587_; 
v_fst_3583_ = lean_ctor_get(v_____x_3582_, 0);
lean_inc(v_fst_3583_);
v_snd_3584_ = lean_ctor_get(v_____x_3582_, 1);
lean_inc(v_snd_3584_);
lean_dec_ref(v_____x_3582_);
lean_inc_ref(v___y_3576_);
lean_inc_ref(v_arg_3575_);
v___f_3585_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15___boxed), 8, 7);
lean_closure_set(v___f_3585_, 0, v___f_3571_);
lean_closure_set(v___f_3585_, 1, v_fn_3572_);
lean_closure_set(v___f_3585_, 2, v_fn_3573_);
lean_closure_set(v___f_3585_, 3, v_arg_3574_);
lean_closure_set(v___f_3585_, 4, v_arg_3575_);
lean_closure_set(v___f_3585_, 5, v_fst_3583_);
lean_closure_set(v___f_3585_, 6, v___y_3576_);
v___x_3586_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3577_, v_inst_3578_, v_inst_3579_, v_arg_3575_, v_fst_3580_, v___y_3576_, v_snd_3584_);
v___x_3587_ = lean_apply_4(v_toBind_3581_, lean_box(0), lean_box(0), v___x_3586_, v___f_3585_);
return v___x_3587_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__27___boxed(lean_object* v___f_3588_, lean_object* v_fn_3589_, lean_object* v_fn_3590_, lean_object* v_arg_3591_, lean_object* v_arg_3592_, lean_object* v___y_3593_, lean_object* v_inst_3594_, lean_object* v_inst_3595_, lean_object* v_inst_3596_, lean_object* v_fst_3597_, lean_object* v_toBind_3598_, lean_object* v_____x_3599_){
_start:
{
lean_object* v_res_3600_; 
v_res_3600_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__27(v___f_3588_, v_fn_3589_, v_fn_3590_, v_arg_3591_, v_arg_3592_, v___y_3593_, v_inst_3594_, v_inst_3595_, v_inst_3596_, v_fst_3597_, v_toBind_3598_, v_____x_3599_);
lean_dec_ref(v___y_3593_);
return v_res_3600_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__28(lean_object* v___x_3601_, lean_object* v___x_3602_, lean_object* v_toPure_3603_, lean_object* v_____x_3604_){
_start:
{
lean_object* v_fst_3605_; lean_object* v_snd_3606_; lean_object* v___x_3608_; uint8_t v_isShared_3609_; uint8_t v_isSharedCheck_3616_; 
v_fst_3605_ = lean_ctor_get(v_____x_3604_, 0);
v_snd_3606_ = lean_ctor_get(v_____x_3604_, 1);
v_isSharedCheck_3616_ = !lean_is_exclusive(v_____x_3604_);
if (v_isSharedCheck_3616_ == 0)
{
v___x_3608_ = v_____x_3604_;
v_isShared_3609_ = v_isSharedCheck_3616_;
goto v_resetjp_3607_;
}
else
{
lean_inc(v_snd_3606_);
lean_inc(v_fst_3605_);
lean_dec(v_____x_3604_);
v___x_3608_ = lean_box(0);
v_isShared_3609_ = v_isSharedCheck_3616_;
goto v_resetjp_3607_;
}
v_resetjp_3607_:
{
uint8_t v___x_3610_; lean_object* v___x_3611_; lean_object* v___x_3613_; 
v___x_3610_ = 0;
v___x_3611_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3611_, 0, v_fst_3605_);
lean_ctor_set(v___x_3611_, 1, v___x_3601_);
lean_ctor_set(v___x_3611_, 2, v___x_3602_);
lean_ctor_set_uint8(v___x_3611_, sizeof(void*)*3, v___x_3610_);
if (v_isShared_3609_ == 0)
{
lean_ctor_set(v___x_3608_, 0, v___x_3611_);
v___x_3613_ = v___x_3608_;
goto v_reusejp_3612_;
}
else
{
lean_object* v_reuseFailAlloc_3615_; 
v_reuseFailAlloc_3615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3615_, 0, v___x_3611_);
lean_ctor_set(v_reuseFailAlloc_3615_, 1, v_snd_3606_);
v___x_3613_ = v_reuseFailAlloc_3615_;
goto v_reusejp_3612_;
}
v_reusejp_3612_:
{
lean_object* v___x_3614_; 
v___x_3614_ = lean_apply_2(v_toPure_3603_, lean_box(0), v___x_3613_);
return v___x_3614_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__31(lean_object* v___x_3617_, lean_object* v_inst_3618_, lean_object* v_inst_3619_, lean_object* v_inst_3620_, lean_object* v_arg_3621_, lean_object* v_fst_3622_, lean_object* v___y_3623_, lean_object* v_toBind_3624_, lean_object* v___f_3625_, lean_object* v_e_3626_, lean_object* v_fn_3627_, lean_object* v_fn_3628_, lean_object* v_arg_3629_, lean_object* v_r_3630_, lean_object* v_r_3631_, lean_object* v_toPure_3632_, lean_object* v___f_3633_, lean_object* v_____x_3634_){
_start:
{
lean_object* v_fst_3635_; lean_object* v_snd_3636_; lean_object* v_maxTerms_3637_; lean_object* v___x_3638_; uint8_t v___x_3639_; 
v_fst_3635_ = lean_ctor_get(v_____x_3634_, 0);
lean_inc(v_fst_3635_);
v_snd_3636_ = lean_ctor_get(v_____x_3634_, 1);
lean_inc(v_snd_3636_);
lean_dec_ref(v_____x_3634_);
v_maxTerms_3637_ = lean_ctor_get(v_fst_3635_, 3);
lean_inc(v_maxTerms_3637_);
lean_dec(v_fst_3635_);
v___x_3638_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength(v___x_3617_);
v___x_3639_ = lean_nat_dec_le(v___x_3638_, v_maxTerms_3637_);
lean_dec(v_maxTerms_3637_);
lean_dec(v___x_3638_);
if (v___x_3639_ == 0)
{
lean_object* v___x_3640_; lean_object* v___x_3641_; 
lean_dec(v___f_3633_);
lean_dec(v_toPure_3632_);
lean_dec_ref(v_r_3631_);
lean_dec_ref(v_r_3630_);
lean_dec_ref(v_arg_3629_);
lean_dec_ref(v_fn_3628_);
lean_dec_ref(v_fn_3627_);
lean_dec_ref(v_e_3626_);
v___x_3640_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3618_, v_inst_3619_, v_inst_3620_, v_arg_3621_, v_fst_3622_, v___y_3623_, v_snd_3636_);
v___x_3641_ = lean_apply_4(v_toBind_3624_, lean_box(0), lean_box(0), v___x_3640_, v___f_3625_);
return v___x_3641_;
}
else
{
lean_object* v___x_3642_; lean_object* v___x_3643_; lean_object* v___f_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; 
lean_dec(v___f_3625_);
lean_dec_ref(v_fst_3622_);
lean_dec(v_inst_3620_);
lean_dec_ref(v_inst_3618_);
v___x_3642_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___boxed), 16, 9);
lean_closure_set(v___x_3642_, 0, v_e_3626_);
lean_closure_set(v___x_3642_, 1, v_fn_3627_);
lean_closure_set(v___x_3642_, 2, v_fn_3628_);
lean_closure_set(v___x_3642_, 3, v_arg_3621_);
lean_closure_set(v___x_3642_, 4, v_arg_3629_);
lean_closure_set(v___x_3642_, 5, v_r_3630_);
lean_closure_set(v___x_3642_, 6, v_r_3631_);
lean_closure_set(v___x_3642_, 7, lean_box(0));
lean_closure_set(v___x_3642_, 8, lean_box(0));
v___x_3643_ = lean_apply_2(v_inst_3619_, lean_box(0), v___x_3642_);
v___f_3644_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_3644_, 0, v_snd_3636_);
lean_closure_set(v___f_3644_, 1, v_toPure_3632_);
lean_inc(v_toBind_3624_);
v___x_3645_ = lean_apply_4(v_toBind_3624_, lean_box(0), lean_box(0), v___x_3643_, v___f_3644_);
v___x_3646_ = lean_apply_4(v_toBind_3624_, lean_box(0), lean_box(0), v___x_3645_, v___f_3633_);
return v___x_3646_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__31___boxed(lean_object** _args){
lean_object* v___x_3647_ = _args[0];
lean_object* v_inst_3648_ = _args[1];
lean_object* v_inst_3649_ = _args[2];
lean_object* v_inst_3650_ = _args[3];
lean_object* v_arg_3651_ = _args[4];
lean_object* v_fst_3652_ = _args[5];
lean_object* v___y_3653_ = _args[6];
lean_object* v_toBind_3654_ = _args[7];
lean_object* v___f_3655_ = _args[8];
lean_object* v_e_3656_ = _args[9];
lean_object* v_fn_3657_ = _args[10];
lean_object* v_fn_3658_ = _args[11];
lean_object* v_arg_3659_ = _args[12];
lean_object* v_r_3660_ = _args[13];
lean_object* v_r_3661_ = _args[14];
lean_object* v_toPure_3662_ = _args[15];
lean_object* v___f_3663_ = _args[16];
lean_object* v_____x_3664_ = _args[17];
_start:
{
lean_object* v_res_3665_; 
v_res_3665_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__31(v___x_3647_, v_inst_3648_, v_inst_3649_, v_inst_3650_, v_arg_3651_, v_fst_3652_, v___y_3653_, v_toBind_3654_, v___f_3655_, v_e_3656_, v_fn_3657_, v_fn_3658_, v_arg_3659_, v_r_3660_, v_r_3661_, v_toPure_3662_, v___f_3663_, v_____x_3664_);
lean_dec_ref(v___y_3653_);
lean_dec(v___x_3647_);
return v_res_3665_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__30(lean_object* v_toPure_3666_, lean_object* v_toBind_3667_, lean_object* v___x_3668_, lean_object* v___f_3669_, lean_object* v_fst_3670_, lean_object* v_fst_3671_, lean_object* v_mk_3672_, lean_object* v_op_3673_, lean_object* v_inst_3674_, lean_object* v_inst_3675_, lean_object* v_inst_3676_, lean_object* v_arg_3677_, lean_object* v___y_3678_, lean_object* v___f_3679_, lean_object* v_e_3680_, lean_object* v_fn_3681_, lean_object* v_fn_3682_, lean_object* v_arg_3683_, lean_object* v_____x_3684_){
_start:
{
lean_object* v_fst_3685_; uint8_t v___x_3686_; 
v_fst_3685_ = lean_ctor_get(v_____x_3684_, 0);
v___x_3686_ = lean_unbox(v_fst_3685_);
if (v___x_3686_ == 0)
{
lean_object* v_snd_3687_; lean_object* v___f_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; 
lean_dec_ref(v_arg_3683_);
lean_dec_ref(v_fn_3682_);
lean_dec_ref(v_fn_3681_);
lean_dec_ref(v_e_3680_);
lean_dec(v___f_3679_);
lean_dec_ref(v_arg_3677_);
lean_dec(v_inst_3676_);
lean_dec(v_inst_3675_);
lean_dec_ref(v_inst_3674_);
lean_dec_ref(v_op_3673_);
lean_dec_ref(v_mk_3672_);
lean_dec_ref(v_fst_3671_);
lean_dec_ref(v_fst_3670_);
v_snd_3687_ = lean_ctor_get(v_____x_3684_, 1);
lean_inc(v_snd_3687_);
lean_dec_ref(v_____x_3684_);
v___f_3688_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__26), 3, 2);
lean_closure_set(v___f_3688_, 0, v_snd_3687_);
lean_closure_set(v___f_3688_, 1, v_toPure_3666_);
lean_inc(v_toBind_3667_);
v___x_3689_ = lean_apply_4(v_toBind_3667_, lean_box(0), lean_box(0), v___x_3668_, v___f_3688_);
v___x_3690_ = lean_apply_4(v_toBind_3667_, lean_box(0), lean_box(0), v___x_3689_, v___f_3669_);
return v___x_3690_;
}
else
{
lean_object* v_snd_3691_; lean_object* v___x_3693_; uint8_t v_isShared_3694_; uint8_t v_isSharedCheck_3710_; 
lean_dec(v___f_3669_);
lean_dec(v___x_3668_);
v_snd_3691_ = lean_ctor_get(v_____x_3684_, 1);
v_isSharedCheck_3710_ = !lean_is_exclusive(v_____x_3684_);
if (v_isSharedCheck_3710_ == 0)
{
lean_object* v_unused_3711_; 
v_unused_3711_ = lean_ctor_get(v_____x_3684_, 0);
lean_dec(v_unused_3711_);
v___x_3693_ = v_____x_3684_;
v_isShared_3694_ = v_isSharedCheck_3710_;
goto v_resetjp_3692_;
}
else
{
lean_inc(v_snd_3691_);
lean_dec(v_____x_3684_);
v___x_3693_ = lean_box(0);
v_isShared_3694_ = v_isSharedCheck_3710_;
goto v_resetjp_3692_;
}
v_resetjp_3692_:
{
lean_object* v_r_3695_; lean_object* v_re_3696_; lean_object* v_p_3697_; lean_object* v_r_3698_; lean_object* v_re_3699_; lean_object* v_p_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___f_3703_; lean_object* v___f_3704_; lean_object* v___x_3706_; 
v_r_3695_ = lean_ctor_get(v_fst_3670_, 0);
lean_inc_ref(v_r_3695_);
v_re_3696_ = lean_ctor_get(v_fst_3670_, 1);
v_p_3697_ = lean_ctor_get(v_fst_3670_, 2);
v_r_3698_ = lean_ctor_get(v_fst_3671_, 0);
lean_inc_ref(v_r_3698_);
v_re_3699_ = lean_ctor_get(v_fst_3671_, 1);
lean_inc(v_re_3699_);
v_p_3700_ = lean_ctor_get(v_fst_3671_, 2);
lean_inc(v_p_3700_);
lean_dec_ref(v_fst_3671_);
lean_inc(v_re_3696_);
v___x_3701_ = lean_apply_2(v_mk_3672_, v_re_3696_, v_re_3699_);
lean_inc(v_p_3697_);
v___x_3702_ = lean_apply_2(v_op_3673_, v_p_3697_, v_p_3700_);
lean_inc_n(v_toPure_3666_, 2);
lean_inc(v___x_3702_);
v___f_3703_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__28), 4, 3);
lean_closure_set(v___f_3703_, 0, v___x_3701_);
lean_closure_set(v___f_3703_, 1, v___x_3702_);
lean_closure_set(v___f_3703_, 2, v_toPure_3666_);
lean_inc(v_toBind_3667_);
lean_inc_ref(v___y_3678_);
v___f_3704_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__31___boxed), 18, 17);
lean_closure_set(v___f_3704_, 0, v___x_3702_);
lean_closure_set(v___f_3704_, 1, v_inst_3674_);
lean_closure_set(v___f_3704_, 2, v_inst_3675_);
lean_closure_set(v___f_3704_, 3, v_inst_3676_);
lean_closure_set(v___f_3704_, 4, v_arg_3677_);
lean_closure_set(v___f_3704_, 5, v_fst_3670_);
lean_closure_set(v___f_3704_, 6, v___y_3678_);
lean_closure_set(v___f_3704_, 7, v_toBind_3667_);
lean_closure_set(v___f_3704_, 8, v___f_3679_);
lean_closure_set(v___f_3704_, 9, v_e_3680_);
lean_closure_set(v___f_3704_, 10, v_fn_3681_);
lean_closure_set(v___f_3704_, 11, v_fn_3682_);
lean_closure_set(v___f_3704_, 12, v_arg_3683_);
lean_closure_set(v___f_3704_, 13, v_r_3695_);
lean_closure_set(v___f_3704_, 14, v_r_3698_);
lean_closure_set(v___f_3704_, 15, v_toPure_3666_);
lean_closure_set(v___f_3704_, 16, v___f_3703_);
lean_inc(v_snd_3691_);
if (v_isShared_3694_ == 0)
{
lean_ctor_set(v___x_3693_, 0, v_snd_3691_);
v___x_3706_ = v___x_3693_;
goto v_reusejp_3705_;
}
else
{
lean_object* v_reuseFailAlloc_3709_; 
v_reuseFailAlloc_3709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3709_, 0, v_snd_3691_);
lean_ctor_set(v_reuseFailAlloc_3709_, 1, v_snd_3691_);
v___x_3706_ = v_reuseFailAlloc_3709_;
goto v_reusejp_3705_;
}
v_reusejp_3705_:
{
lean_object* v___x_3707_; lean_object* v___x_3708_; 
v___x_3707_ = lean_apply_2(v_toPure_3666_, lean_box(0), v___x_3706_);
v___x_3708_ = lean_apply_4(v_toBind_3667_, lean_box(0), lean_box(0), v___x_3707_, v___f_3704_);
return v___x_3708_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__30___boxed(lean_object** _args){
lean_object* v_toPure_3712_ = _args[0];
lean_object* v_toBind_3713_ = _args[1];
lean_object* v___x_3714_ = _args[2];
lean_object* v___f_3715_ = _args[3];
lean_object* v_fst_3716_ = _args[4];
lean_object* v_fst_3717_ = _args[5];
lean_object* v_mk_3718_ = _args[6];
lean_object* v_op_3719_ = _args[7];
lean_object* v_inst_3720_ = _args[8];
lean_object* v_inst_3721_ = _args[9];
lean_object* v_inst_3722_ = _args[10];
lean_object* v_arg_3723_ = _args[11];
lean_object* v___y_3724_ = _args[12];
lean_object* v___f_3725_ = _args[13];
lean_object* v_e_3726_ = _args[14];
lean_object* v_fn_3727_ = _args[15];
lean_object* v_fn_3728_ = _args[16];
lean_object* v_arg_3729_ = _args[17];
lean_object* v_____x_3730_ = _args[18];
_start:
{
lean_object* v_res_3731_; 
v_res_3731_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__30(v_toPure_3712_, v_toBind_3713_, v___x_3714_, v___f_3715_, v_fst_3716_, v_fst_3717_, v_mk_3718_, v_op_3719_, v_inst_3720_, v_inst_3721_, v_inst_3722_, v_arg_3723_, v___y_3724_, v___f_3725_, v_e_3726_, v_fn_3727_, v_fn_3728_, v_arg_3729_, v_____x_3730_);
lean_dec_ref(v___y_3724_);
return v_res_3731_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__29(lean_object* v_inst_3732_, lean_object* v_inst_3733_, lean_object* v_inst_3734_, lean_object* v_arg_3735_, lean_object* v_fst_3736_, lean_object* v___y_3737_, lean_object* v_toBind_3738_, lean_object* v___f_3739_, lean_object* v_____x_3740_){
_start:
{
lean_object* v_snd_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; 
v_snd_3741_ = lean_ctor_get(v_____x_3740_, 1);
lean_inc(v_snd_3741_);
lean_dec_ref(v_____x_3740_);
v___x_3742_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3732_, v_inst_3733_, v_inst_3734_, v_arg_3735_, v_fst_3736_, v___y_3737_, v_snd_3741_);
v___x_3743_ = lean_apply_4(v_toBind_3738_, lean_box(0), lean_box(0), v___x_3742_, v___f_3739_);
return v___x_3743_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__29___boxed(lean_object* v_inst_3744_, lean_object* v_inst_3745_, lean_object* v_inst_3746_, lean_object* v_arg_3747_, lean_object* v_fst_3748_, lean_object* v___y_3749_, lean_object* v_toBind_3750_, lean_object* v___f_3751_, lean_object* v_____x_3752_){
_start:
{
lean_object* v_res_3753_; 
v_res_3753_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__29(v_inst_3744_, v_inst_3745_, v_inst_3746_, v_arg_3747_, v_fst_3748_, v___y_3749_, v_toBind_3750_, v___f_3751_, v_____x_3752_);
lean_dec_ref(v___y_3749_);
return v_res_3753_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__32(lean_object* v___f_3754_, lean_object* v_fn_3755_, lean_object* v_fn_3756_, lean_object* v_arg_3757_, lean_object* v_arg_3758_, lean_object* v___y_3759_, lean_object* v_inst_3760_, lean_object* v_inst_3761_, lean_object* v_inst_3762_, lean_object* v_toBind_3763_, lean_object* v_fst_3764_, lean_object* v_toPure_3765_, lean_object* v___x_3766_, lean_object* v_mk_3767_, lean_object* v_op_3768_, lean_object* v_e_3769_, lean_object* v_fn_3770_, lean_object* v_____x_3771_){
_start:
{
lean_object* v_fst_3772_; lean_object* v_snd_3773_; lean_object* v___f_3774_; lean_object* v___f_3775_; lean_object* v___f_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; 
v_fst_3772_ = lean_ctor_get(v_____x_3771_, 0);
lean_inc_n(v_fst_3772_, 2);
v_snd_3773_ = lean_ctor_get(v_____x_3771_, 1);
lean_inc(v_snd_3773_);
lean_dec_ref(v_____x_3771_);
lean_inc_n(v_toBind_3763_, 3);
lean_inc_n(v_inst_3762_, 2);
lean_inc_n(v_inst_3761_, 3);
lean_inc_ref_n(v_inst_3760_, 3);
lean_inc_ref_n(v___y_3759_, 3);
lean_inc_ref(v_arg_3758_);
lean_inc_ref_n(v_arg_3757_, 2);
lean_inc_ref_n(v_fn_3756_, 2);
lean_inc_ref(v_fn_3755_);
v___f_3774_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__27___boxed), 12, 11);
lean_closure_set(v___f_3774_, 0, v___f_3754_);
lean_closure_set(v___f_3774_, 1, v_fn_3755_);
lean_closure_set(v___f_3774_, 2, v_fn_3756_);
lean_closure_set(v___f_3774_, 3, v_arg_3757_);
lean_closure_set(v___f_3774_, 4, v_arg_3758_);
lean_closure_set(v___f_3774_, 5, v___y_3759_);
lean_closure_set(v___f_3774_, 6, v_inst_3760_);
lean_closure_set(v___f_3774_, 7, v_inst_3761_);
lean_closure_set(v___f_3774_, 8, v_inst_3762_);
lean_closure_set(v___f_3774_, 9, v_fst_3772_);
lean_closure_set(v___f_3774_, 10, v_toBind_3763_);
lean_inc_ref(v___f_3774_);
lean_inc_ref(v_fst_3764_);
v___f_3775_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__29___boxed), 9, 8);
lean_closure_set(v___f_3775_, 0, v_inst_3760_);
lean_closure_set(v___f_3775_, 1, v_inst_3761_);
lean_closure_set(v___f_3775_, 2, v_inst_3762_);
lean_closure_set(v___f_3775_, 3, v_arg_3757_);
lean_closure_set(v___f_3775_, 4, v_fst_3764_);
lean_closure_set(v___f_3775_, 5, v___y_3759_);
lean_closure_set(v___f_3775_, 6, v_toBind_3763_);
lean_closure_set(v___f_3775_, 7, v___f_3774_);
v___f_3776_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__30___boxed), 19, 18);
lean_closure_set(v___f_3776_, 0, v_toPure_3765_);
lean_closure_set(v___f_3776_, 1, v_toBind_3763_);
lean_closure_set(v___f_3776_, 2, v___x_3766_);
lean_closure_set(v___f_3776_, 3, v___f_3775_);
lean_closure_set(v___f_3776_, 4, v_fst_3764_);
lean_closure_set(v___f_3776_, 5, v_fst_3772_);
lean_closure_set(v___f_3776_, 6, v_mk_3767_);
lean_closure_set(v___f_3776_, 7, v_op_3768_);
lean_closure_set(v___f_3776_, 8, v_inst_3760_);
lean_closure_set(v___f_3776_, 9, v_inst_3761_);
lean_closure_set(v___f_3776_, 10, v_inst_3762_);
lean_closure_set(v___f_3776_, 11, v_arg_3757_);
lean_closure_set(v___f_3776_, 12, v___y_3759_);
lean_closure_set(v___f_3776_, 13, v___f_3774_);
lean_closure_set(v___f_3776_, 14, v_e_3769_);
lean_closure_set(v___f_3776_, 15, v_fn_3755_);
lean_closure_set(v___f_3776_, 16, v_fn_3756_);
lean_closure_set(v___f_3776_, 17, v_arg_3758_);
v___x_3777_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(v_inst_3760_, v_inst_3761_, v_fn_3770_, v_fn_3756_, v_snd_3773_);
v___x_3778_ = lean_apply_4(v_toBind_3763_, lean_box(0), lean_box(0), v___x_3777_, v___f_3776_);
return v___x_3778_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__32___boxed(lean_object** _args){
lean_object* v___f_3779_ = _args[0];
lean_object* v_fn_3780_ = _args[1];
lean_object* v_fn_3781_ = _args[2];
lean_object* v_arg_3782_ = _args[3];
lean_object* v_arg_3783_ = _args[4];
lean_object* v___y_3784_ = _args[5];
lean_object* v_inst_3785_ = _args[6];
lean_object* v_inst_3786_ = _args[7];
lean_object* v_inst_3787_ = _args[8];
lean_object* v_toBind_3788_ = _args[9];
lean_object* v_fst_3789_ = _args[10];
lean_object* v_toPure_3790_ = _args[11];
lean_object* v___x_3791_ = _args[12];
lean_object* v_mk_3792_ = _args[13];
lean_object* v_op_3793_ = _args[14];
lean_object* v_e_3794_ = _args[15];
lean_object* v_fn_3795_ = _args[16];
lean_object* v_____x_3796_ = _args[17];
_start:
{
lean_object* v_res_3797_; 
v_res_3797_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__32(v___f_3779_, v_fn_3780_, v_fn_3781_, v_arg_3782_, v_arg_3783_, v___y_3784_, v_inst_3785_, v_inst_3786_, v_inst_3787_, v_toBind_3788_, v_fst_3789_, v_toPure_3790_, v___x_3791_, v_mk_3792_, v_op_3793_, v_e_3794_, v_fn_3795_, v_____x_3796_);
lean_dec_ref(v___y_3784_);
return v_res_3797_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__20(lean_object* v_inst_3798_, lean_object* v_inst_3799_, lean_object* v_e_3800_, lean_object* v___x_3801_, lean_object* v_fst_3802_, lean_object* v_____x_3803_){
_start:
{
lean_object* v_fst_3804_; lean_object* v_snd_3805_; lean_object* v___x_3806_; 
v_fst_3804_ = lean_ctor_get(v_____x_3803_, 0);
lean_inc(v_fst_3804_);
v_snd_3805_ = lean_ctor_get(v_____x_3803_, 1);
lean_inc(v_snd_3805_);
lean_dec_ref(v_____x_3803_);
v___x_3806_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(v_inst_3798_, v_inst_3799_, v_e_3800_, v___x_3801_, v_fst_3802_, v_fst_3804_, v_snd_3805_);
return v___x_3806_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__16(lean_object* v_mk_3807_, lean_object* v_val_3808_, lean_object* v_re_3809_, lean_object* v_p_3810_, lean_object* v_toPure_3811_, lean_object* v_____x_3812_){
_start:
{
lean_object* v_fst_3813_; lean_object* v_snd_3814_; lean_object* v___x_3816_; uint8_t v_isShared_3817_; uint8_t v_isSharedCheck_3826_; 
v_fst_3813_ = lean_ctor_get(v_____x_3812_, 0);
v_snd_3814_ = lean_ctor_get(v_____x_3812_, 1);
v_isSharedCheck_3826_ = !lean_is_exclusive(v_____x_3812_);
if (v_isSharedCheck_3826_ == 0)
{
v___x_3816_ = v_____x_3812_;
v_isShared_3817_ = v_isSharedCheck_3826_;
goto v_resetjp_3815_;
}
else
{
lean_inc(v_snd_3814_);
lean_inc(v_fst_3813_);
lean_dec(v_____x_3812_);
v___x_3816_ = lean_box(0);
v_isShared_3817_ = v_isSharedCheck_3826_;
goto v_resetjp_3815_;
}
v_resetjp_3815_:
{
lean_object* v___x_3818_; lean_object* v___x_3819_; uint8_t v___x_3820_; lean_object* v___x_3821_; lean_object* v___x_3823_; 
lean_inc(v_val_3808_);
v___x_3818_ = lean_apply_2(v_mk_3807_, v_val_3808_, v_re_3809_);
v___x_3819_ = l_Lean_Grind_Linarith_Poly_mul(v_p_3810_, v_val_3808_);
lean_dec(v_val_3808_);
v___x_3820_ = 0;
v___x_3821_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3821_, 0, v_fst_3813_);
lean_ctor_set(v___x_3821_, 1, v___x_3818_);
lean_ctor_set(v___x_3821_, 2, v___x_3819_);
lean_ctor_set_uint8(v___x_3821_, sizeof(void*)*3, v___x_3820_);
if (v_isShared_3817_ == 0)
{
lean_ctor_set(v___x_3816_, 0, v___x_3821_);
v___x_3823_ = v___x_3816_;
goto v_reusejp_3822_;
}
else
{
lean_object* v_reuseFailAlloc_3825_; 
v_reuseFailAlloc_3825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3825_, 0, v___x_3821_);
lean_ctor_set(v_reuseFailAlloc_3825_, 1, v_snd_3814_);
v___x_3823_ = v_reuseFailAlloc_3825_;
goto v_reusejp_3822_;
}
v_reusejp_3822_:
{
lean_object* v___x_3824_; 
v___x_3824_ = lean_apply_2(v_toPure_3811_, lean_box(0), v___x_3823_);
return v___x_3824_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__18(lean_object* v_arg_3827_, lean_object* v_fst_3828_, lean_object* v_lit_x3f_3829_, lean_object* v_mk_3830_, lean_object* v_toPure_3831_, lean_object* v_e_3832_, lean_object* v_fn_3833_, lean_object* v_fn_3834_, lean_object* v_arg_3835_, lean_object* v_inst_3836_, lean_object* v_toBind_3837_, lean_object* v_inst_3838_, lean_object* v_inst_3839_, lean_object* v___y_3840_, lean_object* v___f_3841_, lean_object* v_____x_3842_){
_start:
{
lean_object* v_fst_3843_; lean_object* v_snd_3844_; lean_object* v___x_3845_; lean_object* v___x_3846_; 
v_fst_3843_ = lean_ctor_get(v_____x_3842_, 0);
lean_inc(v_fst_3843_);
v_snd_3844_ = lean_ctor_get(v_____x_3842_, 1);
lean_inc(v_snd_3844_);
lean_dec_ref(v_____x_3842_);
v___x_3845_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_arg_3827_, v_fst_3828_);
v___x_3846_ = lean_apply_1(v_lit_x3f_3829_, v___x_3845_);
if (lean_obj_tag(v___x_3846_) == 1)
{
lean_object* v_val_3847_; lean_object* v_r_3848_; lean_object* v_re_3849_; lean_object* v_p_3850_; lean_object* v___f_3851_; lean_object* v___x_3852_; lean_object* v___x_3853_; lean_object* v___f_3854_; lean_object* v___x_3855_; lean_object* v___x_3856_; 
lean_dec(v___f_3841_);
lean_dec(v_inst_3839_);
lean_dec_ref(v_inst_3838_);
v_val_3847_ = lean_ctor_get(v___x_3846_, 0);
lean_inc(v_val_3847_);
lean_dec_ref_known(v___x_3846_, 1);
v_r_3848_ = lean_ctor_get(v_fst_3843_, 0);
lean_inc_ref(v_r_3848_);
v_re_3849_ = lean_ctor_get(v_fst_3843_, 1);
lean_inc(v_re_3849_);
v_p_3850_ = lean_ctor_get(v_fst_3843_, 2);
lean_inc(v_p_3850_);
lean_dec(v_fst_3843_);
lean_inc(v_toPure_3831_);
v___f_3851_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__16), 6, 5);
lean_closure_set(v___f_3851_, 0, v_mk_3830_);
lean_closure_set(v___f_3851_, 1, v_val_3847_);
lean_closure_set(v___f_3851_, 2, v_re_3849_);
lean_closure_set(v___f_3851_, 3, v_p_3850_);
lean_closure_set(v___f_3851_, 4, v_toPure_3831_);
v___x_3852_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___boxed), 16, 9);
lean_closure_set(v___x_3852_, 0, v_e_3832_);
lean_closure_set(v___x_3852_, 1, v_fn_3833_);
lean_closure_set(v___x_3852_, 2, v_fn_3834_);
lean_closure_set(v___x_3852_, 3, v_arg_3827_);
lean_closure_set(v___x_3852_, 4, v_arg_3835_);
lean_closure_set(v___x_3852_, 5, v_fst_3828_);
lean_closure_set(v___x_3852_, 6, v_r_3848_);
lean_closure_set(v___x_3852_, 7, lean_box(0));
lean_closure_set(v___x_3852_, 8, lean_box(0));
v___x_3853_ = lean_apply_2(v_inst_3836_, lean_box(0), v___x_3852_);
v___f_3854_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_3854_, 0, v_snd_3844_);
lean_closure_set(v___f_3854_, 1, v_toPure_3831_);
lean_inc(v_toBind_3837_);
v___x_3855_ = lean_apply_4(v_toBind_3837_, lean_box(0), lean_box(0), v___x_3853_, v___f_3854_);
v___x_3856_ = lean_apply_4(v_toBind_3837_, lean_box(0), lean_box(0), v___x_3855_, v___f_3851_);
return v___x_3856_;
}
else
{
lean_object* v___x_3857_; lean_object* v___x_3858_; 
lean_dec(v___x_3846_);
lean_dec_ref(v_fn_3834_);
lean_dec_ref(v_fn_3833_);
lean_dec_ref(v_e_3832_);
lean_dec(v_toPure_3831_);
lean_dec_ref(v_mk_3830_);
lean_dec_ref(v_fst_3828_);
lean_dec_ref(v_arg_3827_);
v___x_3857_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3838_, v_inst_3836_, v_inst_3839_, v_arg_3835_, v_fst_3843_, v___y_3840_, v_snd_3844_);
v___x_3858_ = lean_apply_4(v_toBind_3837_, lean_box(0), lean_box(0), v___x_3857_, v___f_3841_);
return v___x_3858_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__18___boxed(lean_object* v_arg_3859_, lean_object* v_fst_3860_, lean_object* v_lit_x3f_3861_, lean_object* v_mk_3862_, lean_object* v_toPure_3863_, lean_object* v_e_3864_, lean_object* v_fn_3865_, lean_object* v_fn_3866_, lean_object* v_arg_3867_, lean_object* v_inst_3868_, lean_object* v_toBind_3869_, lean_object* v_inst_3870_, lean_object* v_inst_3871_, lean_object* v___y_3872_, lean_object* v___f_3873_, lean_object* v_____x_3874_){
_start:
{
lean_object* v_res_3875_; 
v_res_3875_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__18(v_arg_3859_, v_fst_3860_, v_lit_x3f_3861_, v_mk_3862_, v_toPure_3863_, v_e_3864_, v_fn_3865_, v_fn_3866_, v_arg_3867_, v_inst_3868_, v_toBind_3869_, v_inst_3870_, v_inst_3871_, v___y_3872_, v___f_3873_, v_____x_3874_);
lean_dec_ref(v___y_3872_);
return v_res_3875_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__23(lean_object* v_fst_3876_, lean_object* v___f_3877_, lean_object* v_a_3878_, lean_object* v_toBind_3879_, lean_object* v___f_3880_, lean_object* v_toPure_3881_, lean_object* v_____x_3882_){
_start:
{
lean_object* v_fst_3883_; lean_object* v_snd_3884_; lean_object* v___x_3886_; uint8_t v_isShared_3887_; uint8_t v_isSharedCheck_3899_; 
v_fst_3883_ = lean_ctor_get(v_____x_3882_, 0);
v_snd_3884_ = lean_ctor_get(v_____x_3882_, 1);
v_isSharedCheck_3899_ = !lean_is_exclusive(v_____x_3882_);
if (v_isSharedCheck_3899_ == 0)
{
v___x_3886_ = v_____x_3882_;
v_isShared_3887_ = v_isSharedCheck_3899_;
goto v_resetjp_3885_;
}
else
{
lean_inc(v_snd_3884_);
lean_inc(v_fst_3883_);
lean_dec(v_____x_3882_);
v___x_3886_ = lean_box(0);
v_isShared_3887_ = v_isSharedCheck_3899_;
goto v_resetjp_3885_;
}
v_resetjp_3885_:
{
lean_object* v_zeroFn_3888_; size_t v___x_3889_; size_t v___x_3890_; uint8_t v___x_3891_; 
v_zeroFn_3888_ = lean_ctor_get(v_fst_3876_, 7);
v___x_3889_ = lean_ptr_addr(v_zeroFn_3888_);
v___x_3890_ = lean_ptr_addr(v_fst_3883_);
lean_dec(v_fst_3883_);
v___x_3891_ = lean_usize_dec_eq(v___x_3889_, v___x_3890_);
if (v___x_3891_ == 0)
{
lean_object* v___x_3892_; lean_object* v___x_3893_; 
lean_del_object(v___x_3886_);
lean_dec(v_toPure_3881_);
lean_inc_ref(v_a_3878_);
v___x_3892_ = lean_apply_2(v___f_3877_, v_a_3878_, v_snd_3884_);
v___x_3893_ = lean_apply_4(v_toBind_3879_, lean_box(0), lean_box(0), v___x_3892_, v___f_3880_);
return v___x_3893_;
}
else
{
lean_object* v___x_3894_; lean_object* v___x_3896_; 
lean_dec(v___f_3880_);
lean_dec(v_toBind_3879_);
lean_dec(v___f_3877_);
v___x_3894_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__1));
if (v_isShared_3887_ == 0)
{
lean_ctor_set(v___x_3886_, 0, v___x_3894_);
v___x_3896_ = v___x_3886_;
goto v_reusejp_3895_;
}
else
{
lean_object* v_reuseFailAlloc_3898_; 
v_reuseFailAlloc_3898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3898_, 0, v___x_3894_);
lean_ctor_set(v_reuseFailAlloc_3898_, 1, v_snd_3884_);
v___x_3896_ = v_reuseFailAlloc_3898_;
goto v_reusejp_3895_;
}
v_reusejp_3895_:
{
lean_object* v___x_3897_; 
v___x_3897_ = lean_apply_2(v_toPure_3881_, lean_box(0), v___x_3896_);
return v___x_3897_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__23___boxed(lean_object* v_fst_3900_, lean_object* v___f_3901_, lean_object* v_a_3902_, lean_object* v_toBind_3903_, lean_object* v___f_3904_, lean_object* v_toPure_3905_, lean_object* v_____x_3906_){
_start:
{
lean_object* v_res_3907_; 
v_res_3907_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__23(v_fst_3900_, v___f_3901_, v_a_3902_, v_toBind_3903_, v___f_3904_, v_toPure_3905_, v_____x_3906_);
lean_dec_ref(v_a_3902_);
lean_dec_ref(v_fst_3900_);
return v_res_3907_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__7(lean_object* v_k_3908_, lean_object* v_a_3909_){
_start:
{
lean_object* v___x_3910_; 
v___x_3910_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_3910_, 0, v_k_3908_);
lean_ctor_set(v___x_3910_, 1, v_a_3909_);
return v___x_3910_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__2(lean_object* v___f_3911_, lean_object* v_a_3912_, lean_object* v_____x_3913_){
_start:
{
lean_object* v_fst_3914_; lean_object* v_snd_3915_; lean_object* v___x_3916_; 
v_fst_3914_ = lean_ctor_get(v_____x_3913_, 0);
lean_inc(v_fst_3914_);
v_snd_3915_ = lean_ctor_get(v_____x_3913_, 1);
lean_inc(v_snd_3915_);
lean_dec_ref(v_____x_3913_);
lean_inc_ref(v_a_3912_);
v___x_3916_ = lean_apply_3(v___f_3911_, v_fst_3914_, v_a_3912_, v_snd_3915_);
return v___x_3916_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__2___boxed(lean_object* v___f_3917_, lean_object* v_a_3918_, lean_object* v_____x_3919_){
_start:
{
lean_object* v_res_3920_; 
v_res_3920_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__2(v___f_3917_, v_a_3918_, v_____x_3919_);
lean_dec_ref(v_a_3918_);
return v_res_3920_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__6(lean_object* v_k_3921_){
_start:
{
lean_object* v___x_3922_; 
v___x_3922_ = l_Lean_Meta_Sym_getNatValue_x3f(v_k_3921_);
if (!lean_is_scalar(v___x_3922_))
{
lean_object* v_val_3924_; lean_object* v___x_3926_; uint8_t v_isShared_3927_; uint8_t v_isSharedCheck_3932_; 
v_val_3924_ = lean_ctor_get(v___x_3922_, 0);
v_isSharedCheck_3932_ = !lean_is_exclusive(v___x_3922_);
if (v_isSharedCheck_3932_ == 0)
{
v___x_3926_ = v___x_3922_;
v_isShared_3927_ = v_isSharedCheck_3932_;
goto v_resetjp_3925_;
}
else
{
lean_inc(v_val_3924_);
lean_dec(v___x_3922_);
v___x_3926_ = lean_box(0);
v_isShared_3927_ = v_isSharedCheck_3932_;
goto v_resetjp_3925_;
}
v_resetjp_3925_:
{
lean_object* v___x_3928_; lean_object* v___x_3930_; 
v___x_3928_ = lean_nat_to_int(v_val_3924_);
if (v_isShared_3927_ == 0)
{
lean_ctor_set(v___x_3926_, 0, v___x_3928_);
v___x_3930_ = v___x_3926_;
goto v_reusejp_3929_;
}
else
{
lean_object* v_reuseFailAlloc_3931_; 
v_reuseFailAlloc_3931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3931_, 0, v___x_3928_);
v___x_3930_ = v_reuseFailAlloc_3931_;
goto v_reusejp_3929_;
}
v_reusejp_3929_:
{
return v___x_3930_;
}
}
}
else
{
lean_object* v___x_3923_; 
v___x_3923_ = lean_box(0);
return v___x_3923_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__6___boxed(lean_object* v_k_3933_){
_start:
{
lean_object* v_res_3934_; 
v_res_3934_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__6(v_k_3933_);
lean_dec_ref(v_k_3933_);
return v_res_3934_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__1(lean_object* v_e_3935_, lean_object* v_inst_3936_, lean_object* v_inst_3937_, lean_object* v_inst_3938_, lean_object* v_simpAtom_3939_, lean_object* v_toBind_3940_, lean_object* v_r_3941_, lean_object* v___y_3942_, lean_object* v___y_3943_){
_start:
{
lean_object* v___x_3944_; size_t v___x_3945_; size_t v___x_3946_; uint8_t v___x_3947_; 
v___x_3944_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_e_3935_, v_r_3941_);
v___x_3945_ = lean_ptr_addr(v___x_3944_);
v___x_3946_ = lean_ptr_addr(v_e_3935_);
v___x_3947_ = lean_usize_dec_eq(v___x_3945_, v___x_3946_);
if (v___x_3947_ == 0)
{
uint8_t v___x_3948_; 
v___x_3948_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted(v___x_3944_);
if (v___x_3948_ == 0)
{
lean_object* v___x_3949_; 
lean_dec(v_toBind_3940_);
lean_dec(v_simpAtom_3939_);
lean_dec(v_inst_3938_);
lean_dec(v_inst_3937_);
lean_dec_ref(v_e_3935_);
v___x_3949_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_3936_, v___x_3944_, v_r_3941_, v___x_3948_, v___y_3943_);
return v___x_3949_;
}
else
{
lean_object* v___f_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; 
lean_inc_ref(v___x_3944_);
lean_inc(v_inst_3937_);
lean_inc_ref(v_inst_3936_);
v___f_3950_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__0), 6, 5);
lean_closure_set(v___f_3950_, 0, v_inst_3936_);
lean_closure_set(v___f_3950_, 1, v_inst_3937_);
lean_closure_set(v___f_3950_, 2, v_e_3935_);
lean_closure_set(v___f_3950_, 3, v___x_3944_);
lean_closure_set(v___f_3950_, 4, v_r_3941_);
v___x_3951_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_3936_, v_inst_3937_, v_inst_3938_, v_simpAtom_3939_, v___x_3944_, v___y_3942_, v___y_3943_);
v___x_3952_ = lean_apply_4(v_toBind_3940_, lean_box(0), lean_box(0), v___x_3951_, v___f_3950_);
return v___x_3952_;
}
}
else
{
uint8_t v___x_3953_; lean_object* v___x_3954_; 
lean_dec(v_toBind_3940_);
lean_dec(v_simpAtom_3939_);
lean_dec(v_inst_3938_);
lean_dec(v_inst_3937_);
lean_dec_ref(v_e_3935_);
v___x_3953_ = 0;
v___x_3954_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_3936_, v___x_3944_, v_r_3941_, v___x_3953_, v___y_3943_);
return v___x_3954_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__1___boxed(lean_object* v_e_3955_, lean_object* v_inst_3956_, lean_object* v_inst_3957_, lean_object* v_inst_3958_, lean_object* v_simpAtom_3959_, lean_object* v_toBind_3960_, lean_object* v_r_3961_, lean_object* v___y_3962_, lean_object* v___y_3963_){
_start:
{
lean_object* v_res_3964_; 
v_res_3964_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__1(v_e_3955_, v_inst_3956_, v_inst_3957_, v_inst_3958_, v_simpAtom_3959_, v_toBind_3960_, v_r_3961_, v___y_3962_, v___y_3963_);
lean_dec_ref(v___y_3962_);
return v_res_3964_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___closed__0(void){
_start:
{
lean_object* v___x_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; lean_object* v___x_3979_; lean_object* v___x_3980_; lean_object* v___x_3981_; 
v___x_3976_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__2));
v___x_3977_ = lean_unsigned_to_nat(11u);
v___x_3978_ = lean_unsigned_to_nat(301u);
v___x_3979_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__1));
v___x_3980_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__0));
v___x_3981_ = l_mkPanicMessageWithDecl(v___x_3980_, v___x_3979_, v___x_3978_, v___x_3977_, v___x_3976_);
return v___x_3981_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__19(lean_object* v___f_3982_, lean_object* v_fn_3983_, lean_object* v_fn_3984_, lean_object* v_arg_3985_, lean_object* v_arg_3986_, lean_object* v___y_3987_, lean_object* v_lit_x3f_3988_, lean_object* v_mk_3989_, lean_object* v_toPure_3990_, lean_object* v_e_3991_, lean_object* v_inst_3992_, lean_object* v_toBind_3993_, lean_object* v_inst_3994_, lean_object* v_inst_3995_, lean_object* v_simpAtom_3996_, lean_object* v_____x_3997_){
_start:
{
lean_object* v_fst_3998_; lean_object* v_snd_3999_; lean_object* v___f_4000_; lean_object* v___f_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; 
v_fst_3998_ = lean_ctor_get(v_____x_3997_, 0);
lean_inc_n(v_fst_3998_, 2);
v_snd_3999_ = lean_ctor_get(v_____x_3997_, 1);
lean_inc(v_snd_3999_);
lean_dec_ref(v_____x_3997_);
lean_inc_ref_n(v___y_3987_, 2);
lean_inc_ref_n(v_arg_3986_, 2);
lean_inc_ref(v_arg_3985_);
lean_inc_ref(v_fn_3984_);
lean_inc_ref(v_fn_3983_);
v___f_4000_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15___boxed), 8, 7);
lean_closure_set(v___f_4000_, 0, v___f_3982_);
lean_closure_set(v___f_4000_, 1, v_fn_3983_);
lean_closure_set(v___f_4000_, 2, v_fn_3984_);
lean_closure_set(v___f_4000_, 3, v_arg_3985_);
lean_closure_set(v___f_4000_, 4, v_arg_3986_);
lean_closure_set(v___f_4000_, 5, v_fst_3998_);
lean_closure_set(v___f_4000_, 6, v___y_3987_);
lean_inc(v_inst_3995_);
lean_inc_ref(v_inst_3994_);
lean_inc(v_toBind_3993_);
lean_inc(v_inst_3992_);
v___f_4001_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__18___boxed), 16, 15);
lean_closure_set(v___f_4001_, 0, v_arg_3985_);
lean_closure_set(v___f_4001_, 1, v_fst_3998_);
lean_closure_set(v___f_4001_, 2, v_lit_x3f_3988_);
lean_closure_set(v___f_4001_, 3, v_mk_3989_);
lean_closure_set(v___f_4001_, 4, v_toPure_3990_);
lean_closure_set(v___f_4001_, 5, v_e_3991_);
lean_closure_set(v___f_4001_, 6, v_fn_3983_);
lean_closure_set(v___f_4001_, 7, v_fn_3984_);
lean_closure_set(v___f_4001_, 8, v_arg_3986_);
lean_closure_set(v___f_4001_, 9, v_inst_3992_);
lean_closure_set(v___f_4001_, 10, v_toBind_3993_);
lean_closure_set(v___f_4001_, 11, v_inst_3994_);
lean_closure_set(v___f_4001_, 12, v_inst_3995_);
lean_closure_set(v___f_4001_, 13, v___y_3987_);
lean_closure_set(v___f_4001_, 14, v___f_4000_);
v___x_4002_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_3994_, v_inst_3992_, v_inst_3995_, v_simpAtom_3996_, v_arg_3986_, v___y_3987_, v_snd_3999_);
v___x_4003_ = lean_apply_4(v_toBind_3993_, lean_box(0), lean_box(0), v___x_4002_, v___f_4001_);
return v___x_4003_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__19___boxed(lean_object* v___f_4004_, lean_object* v_fn_4005_, lean_object* v_fn_4006_, lean_object* v_arg_4007_, lean_object* v_arg_4008_, lean_object* v___y_4009_, lean_object* v_lit_x3f_4010_, lean_object* v_mk_4011_, lean_object* v_toPure_4012_, lean_object* v_e_4013_, lean_object* v_inst_4014_, lean_object* v_toBind_4015_, lean_object* v_inst_4016_, lean_object* v_inst_4017_, lean_object* v_simpAtom_4018_, lean_object* v_____x_4019_){
_start:
{
lean_object* v_res_4020_; 
v_res_4020_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__19(v___f_4004_, v_fn_4005_, v_fn_4006_, v_arg_4007_, v_arg_4008_, v___y_4009_, v_lit_x3f_4010_, v_mk_4011_, v_toPure_4012_, v_e_4013_, v_inst_4014_, v_toBind_4015_, v_inst_4016_, v_inst_4017_, v_simpAtom_4018_, v_____x_4019_);
lean_dec_ref(v___y_4009_);
return v_res_4020_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__21(lean_object* v_e_4021_, lean_object* v_inst_4022_, lean_object* v_inst_4023_, lean_object* v_inst_4024_, lean_object* v_simpAtom_4025_, lean_object* v___y_4026_, lean_object* v_toBind_4027_, uint8_t v_fst_4028_, lean_object* v_____x_4029_){
_start:
{
lean_object* v_fst_4030_; lean_object* v_snd_4031_; lean_object* v___x_4032_; size_t v___x_4033_; size_t v___x_4034_; uint8_t v___x_4035_; 
v_fst_4030_ = lean_ctor_get(v_____x_4029_, 0);
lean_inc(v_fst_4030_);
v_snd_4031_ = lean_ctor_get(v_____x_4029_, 1);
lean_inc(v_snd_4031_);
lean_dec_ref(v_____x_4029_);
v___x_4032_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_e_4021_, v_fst_4030_);
v___x_4033_ = lean_ptr_addr(v___x_4032_);
v___x_4034_ = lean_ptr_addr(v_e_4021_);
v___x_4035_ = lean_usize_dec_eq(v___x_4033_, v___x_4034_);
if (v___x_4035_ == 0)
{
uint8_t v___x_4036_; 
v___x_4036_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted(v___x_4032_);
if (v___x_4036_ == 0)
{
lean_object* v___x_4037_; 
lean_dec(v_toBind_4027_);
lean_dec(v_simpAtom_4025_);
lean_dec(v_inst_4024_);
lean_dec(v_inst_4023_);
lean_dec_ref(v_e_4021_);
v___x_4037_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_4022_, v___x_4032_, v_fst_4030_, v___x_4036_, v_snd_4031_);
return v___x_4037_;
}
else
{
lean_object* v___f_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; 
lean_inc_ref(v___x_4032_);
lean_inc(v_inst_4023_);
lean_inc_ref(v_inst_4022_);
v___f_4038_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__20), 6, 5);
lean_closure_set(v___f_4038_, 0, v_inst_4022_);
lean_closure_set(v___f_4038_, 1, v_inst_4023_);
lean_closure_set(v___f_4038_, 2, v_e_4021_);
lean_closure_set(v___f_4038_, 3, v___x_4032_);
lean_closure_set(v___f_4038_, 4, v_fst_4030_);
v___x_4039_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4022_, v_inst_4023_, v_inst_4024_, v_simpAtom_4025_, v___x_4032_, v___y_4026_, v_snd_4031_);
v___x_4040_ = lean_apply_4(v_toBind_4027_, lean_box(0), lean_box(0), v___x_4039_, v___f_4038_);
return v___x_4040_;
}
}
else
{
lean_object* v___x_4041_; 
lean_dec(v_toBind_4027_);
lean_dec(v_simpAtom_4025_);
lean_dec(v_inst_4024_);
lean_dec(v_inst_4023_);
lean_dec_ref(v_e_4021_);
v___x_4041_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_4022_, v___x_4032_, v_fst_4030_, v_fst_4028_, v_snd_4031_);
return v___x_4041_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__21___boxed(lean_object* v_e_4042_, lean_object* v_inst_4043_, lean_object* v_inst_4044_, lean_object* v_inst_4045_, lean_object* v_simpAtom_4046_, lean_object* v___y_4047_, lean_object* v_toBind_4048_, lean_object* v_fst_4049_, lean_object* v_____x_4050_){
_start:
{
uint8_t v_fst_20031__boxed_4051_; lean_object* v_res_4052_; 
v_fst_20031__boxed_4051_ = lean_unbox(v_fst_4049_);
v_res_4052_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__21(v_e_4042_, v_inst_4043_, v_inst_4044_, v_inst_4045_, v_simpAtom_4046_, v___y_4047_, v_toBind_4048_, v_fst_20031__boxed_4051_, v_____x_4050_);
lean_dec_ref(v___y_4047_);
return v_res_4052_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__24(lean_object* v_e_4053_, lean_object* v_inst_4054_, lean_object* v_inst_4055_, lean_object* v_inst_4056_, lean_object* v_simpAtom_4057_, lean_object* v___y_4058_, lean_object* v_toBind_4059_, lean_object* v_toPure_4060_, lean_object* v___x_4061_, lean_object* v_arg_4062_, lean_object* v___f_4063_, lean_object* v_____x_4064_){
_start:
{
lean_object* v_fst_4065_; uint8_t v___x_4066_; 
v_fst_4065_ = lean_ctor_get(v_____x_4064_, 0);
v___x_4066_ = lean_unbox(v_fst_4065_);
if (v___x_4066_ == 0)
{
lean_object* v_snd_4067_; lean_object* v___f_4068_; lean_object* v___f_4069_; lean_object* v___x_4070_; lean_object* v___x_4071_; 
lean_inc(v_fst_4065_);
lean_dec(v___f_4063_);
lean_dec_ref(v_arg_4062_);
v_snd_4067_ = lean_ctor_get(v_____x_4064_, 1);
lean_inc(v_snd_4067_);
lean_dec_ref(v_____x_4064_);
lean_inc_n(v_toBind_4059_, 2);
lean_inc_ref(v___y_4058_);
v___f_4068_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__21___boxed), 9, 8);
lean_closure_set(v___f_4068_, 0, v_e_4053_);
lean_closure_set(v___f_4068_, 1, v_inst_4054_);
lean_closure_set(v___f_4068_, 2, v_inst_4055_);
lean_closure_set(v___f_4068_, 3, v_inst_4056_);
lean_closure_set(v___f_4068_, 4, v_simpAtom_4057_);
lean_closure_set(v___f_4068_, 5, v___y_4058_);
lean_closure_set(v___f_4068_, 6, v_toBind_4059_);
lean_closure_set(v___f_4068_, 7, v_fst_4065_);
v___f_4069_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_4069_, 0, v_snd_4067_);
lean_closure_set(v___f_4069_, 1, v_toPure_4060_);
v___x_4070_ = lean_apply_4(v_toBind_4059_, lean_box(0), lean_box(0), v___x_4061_, v___f_4069_);
v___x_4071_ = lean_apply_4(v_toBind_4059_, lean_box(0), lean_box(0), v___x_4070_, v___f_4068_);
return v___x_4071_;
}
else
{
lean_object* v_snd_4072_; lean_object* v___x_4073_; lean_object* v___f_4074_; lean_object* v___x_4075_; lean_object* v___x_4076_; 
lean_dec(v___x_4061_);
lean_dec(v_inst_4056_);
lean_dec(v_inst_4055_);
lean_dec_ref(v_inst_4054_);
lean_dec_ref(v_e_4053_);
v_snd_4072_ = lean_ctor_get(v_____x_4064_, 1);
lean_inc(v_snd_4072_);
lean_dec_ref(v_____x_4064_);
v___x_4073_ = lean_apply_1(v_simpAtom_4057_, v_arg_4062_);
v___f_4074_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_4074_, 0, v_snd_4072_);
lean_closure_set(v___f_4074_, 1, v_toPure_4060_);
lean_inc(v_toBind_4059_);
v___x_4075_ = lean_apply_4(v_toBind_4059_, lean_box(0), lean_box(0), v___x_4073_, v___f_4074_);
v___x_4076_ = lean_apply_4(v_toBind_4059_, lean_box(0), lean_box(0), v___x_4075_, v___f_4063_);
return v___x_4076_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__24___boxed(lean_object* v_e_4077_, lean_object* v_inst_4078_, lean_object* v_inst_4079_, lean_object* v_inst_4080_, lean_object* v_simpAtom_4081_, lean_object* v___y_4082_, lean_object* v_toBind_4083_, lean_object* v_toPure_4084_, lean_object* v___x_4085_, lean_object* v_arg_4086_, lean_object* v___f_4087_, lean_object* v_____x_4088_){
_start:
{
lean_object* v_res_4089_; 
v_res_4089_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__24(v_e_4077_, v_inst_4078_, v_inst_4079_, v_inst_4080_, v_simpAtom_4081_, v___y_4082_, v_toBind_4083_, v_toPure_4084_, v___x_4085_, v_arg_4086_, v___f_4087_, v_____x_4088_);
lean_dec_ref(v___y_4082_);
return v_res_4089_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22(lean_object* v___f_4090_, lean_object* v_e_4091_, lean_object* v___f_4092_, lean_object* v_toPure_4093_, lean_object* v_inst_4094_, lean_object* v_toBind_4095_, lean_object* v_inst_4096_, lean_object* v_inst_4097_, lean_object* v_simpAtom_4098_, lean_object* v___x_4099_, lean_object* v_fn_4100_, lean_object* v_lit_x3f_4101_, lean_object* v_mk_4102_, lean_object* v___y_4103_, lean_object* v___y_4104_){
_start:
{
if (lean_ptr_tag(v_e_4091_) == 5)
{
lean_object* v_fn_4109_; 
v_fn_4109_ = lean_ctor_get(v_e_4091_, 0);
if (lean_ptr_tag(v_fn_4109_) == 5)
{
lean_object* v_arg_4110_; lean_object* v_fn_4111_; lean_object* v_arg_4112_; lean_object* v___f_4113_; lean_object* v___f_4114_; lean_object* v___x_4115_; lean_object* v___x_4116_; 
v_arg_4110_ = lean_ctor_get(v_e_4091_, 1);
v_fn_4111_ = lean_ctor_get(v_fn_4109_, 0);
lean_inc_ref_n(v_fn_4111_, 2);
v_arg_4112_ = lean_ctor_get(v_fn_4109_, 1);
lean_inc_ref_n(v_arg_4112_, 2);
lean_inc(v_simpAtom_4098_);
lean_inc(v_inst_4097_);
lean_inc_ref_n(v_inst_4096_, 2);
lean_inc_n(v_toBind_4095_, 2);
lean_inc_n(v_inst_4094_, 2);
lean_inc_ref(v_e_4091_);
lean_inc(v_toPure_4093_);
lean_inc_ref_n(v___y_4103_, 2);
lean_inc_ref(v_arg_4110_);
lean_inc_ref(v_fn_4109_);
v___f_4113_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__19___boxed), 16, 15);
lean_closure_set(v___f_4113_, 0, v___f_4092_);
lean_closure_set(v___f_4113_, 1, v_fn_4109_);
lean_closure_set(v___f_4113_, 2, v_fn_4111_);
lean_closure_set(v___f_4113_, 3, v_arg_4112_);
lean_closure_set(v___f_4113_, 4, v_arg_4110_);
lean_closure_set(v___f_4113_, 5, v___y_4103_);
lean_closure_set(v___f_4113_, 6, v_lit_x3f_4101_);
lean_closure_set(v___f_4113_, 7, v_mk_4102_);
lean_closure_set(v___f_4113_, 8, v_toPure_4093_);
lean_closure_set(v___f_4113_, 9, v_e_4091_);
lean_closure_set(v___f_4113_, 10, v_inst_4094_);
lean_closure_set(v___f_4113_, 11, v_toBind_4095_);
lean_closure_set(v___f_4113_, 12, v_inst_4096_);
lean_closure_set(v___f_4113_, 13, v_inst_4097_);
lean_closure_set(v___f_4113_, 14, v_simpAtom_4098_);
v___f_4114_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__24___boxed), 12, 11);
lean_closure_set(v___f_4114_, 0, v_e_4091_);
lean_closure_set(v___f_4114_, 1, v_inst_4096_);
lean_closure_set(v___f_4114_, 2, v_inst_4094_);
lean_closure_set(v___f_4114_, 3, v_inst_4097_);
lean_closure_set(v___f_4114_, 4, v_simpAtom_4098_);
lean_closure_set(v___f_4114_, 5, v___y_4103_);
lean_closure_set(v___f_4114_, 6, v_toBind_4095_);
lean_closure_set(v___f_4114_, 7, v_toPure_4093_);
lean_closure_set(v___f_4114_, 8, v___x_4099_);
lean_closure_set(v___f_4114_, 9, v_arg_4112_);
lean_closure_set(v___f_4114_, 10, v___f_4113_);
v___x_4115_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(v_inst_4096_, v_inst_4094_, v_fn_4100_, v_fn_4111_, v___y_4104_);
v___x_4116_ = lean_apply_4(v_toBind_4095_, lean_box(0), lean_box(0), v___x_4115_, v___f_4114_);
return v___x_4116_;
}
else
{
lean_dec_ref_known(v_e_4091_, 2);
lean_dec_ref(v_mk_4102_);
lean_dec_ref(v_lit_x3f_4101_);
lean_dec_ref(v_fn_4100_);
lean_dec(v___x_4099_);
lean_dec(v_simpAtom_4098_);
lean_dec(v_inst_4097_);
lean_dec_ref(v_inst_4096_);
lean_dec(v_toBind_4095_);
lean_dec(v_inst_4094_);
lean_dec(v_toPure_4093_);
lean_dec(v___f_4092_);
goto v___jp_4105_;
}
}
else
{
lean_dec_ref(v_mk_4102_);
lean_dec_ref(v_lit_x3f_4101_);
lean_dec_ref(v_fn_4100_);
lean_dec(v___x_4099_);
lean_dec(v_simpAtom_4098_);
lean_dec(v_inst_4097_);
lean_dec_ref(v_inst_4096_);
lean_dec(v_toBind_4095_);
lean_dec(v_inst_4094_);
lean_dec(v_toPure_4093_);
lean_dec(v___f_4092_);
lean_dec_ref(v_e_4091_);
goto v___jp_4105_;
}
v___jp_4105_:
{
lean_object* v___x_4106_; lean_object* v___x_18285__overap_4107_; lean_object* v___x_4108_; 
v___x_4106_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___closed__0);
v___x_18285__overap_4107_ = l_panic___redArg(v___f_4090_, v___x_4106_);
lean_inc_ref(v___y_4103_);
v___x_4108_ = lean_apply_2(v___x_18285__overap_4107_, v___y_4103_, v___y_4104_);
return v___x_4108_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___boxed(lean_object* v___f_4117_, lean_object* v_e_4118_, lean_object* v___f_4119_, lean_object* v_toPure_4120_, lean_object* v_inst_4121_, lean_object* v_toBind_4122_, lean_object* v_inst_4123_, lean_object* v_inst_4124_, lean_object* v_simpAtom_4125_, lean_object* v___x_4126_, lean_object* v_fn_4127_, lean_object* v_lit_x3f_4128_, lean_object* v_mk_4129_, lean_object* v___y_4130_, lean_object* v___y_4131_){
_start:
{
lean_object* v_res_4132_; 
v_res_4132_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22(v___f_4117_, v_e_4118_, v___f_4119_, v_toPure_4120_, v_inst_4121_, v_toBind_4122_, v_inst_4123_, v_inst_4124_, v_simpAtom_4125_, v___x_4126_, v_fn_4127_, v_lit_x3f_4128_, v_mk_4129_, v___y_4130_, v___y_4131_);
lean_dec_ref(v___y_4130_);
lean_dec(v___f_4117_);
return v_res_4132_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__1(void){
_start:
{
lean_object* v___x_4134_; lean_object* v___x_4135_; 
v___x_4134_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__0));
v___x_4135_ = l_Lean_stringToMessageData(v___x_4134_);
return v___x_4135_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__3(void){
_start:
{
lean_object* v___x_4136_; lean_object* v___x_4137_; lean_object* v___x_4138_; lean_object* v___x_4139_; lean_object* v___x_4140_; lean_object* v___x_4141_; 
v___x_4136_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__2));
v___x_4137_ = lean_unsigned_to_nat(11u);
v___x_4138_ = lean_unsigned_to_nat(290u);
v___x_4139_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__1));
v___x_4140_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__0));
v___x_4141_ = l_mkPanicMessageWithDecl(v___x_4140_, v___x_4139_, v___x_4138_, v___x_4137_, v___x_4136_);
return v___x_4141_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__33___boxed(lean_object** _args){
lean_object* v___f_4142_ = _args[0];
lean_object* v_fn_4143_ = _args[1];
lean_object* v_fn_4144_ = _args[2];
lean_object* v_arg_4145_ = _args[3];
lean_object* v_arg_4146_ = _args[4];
lean_object* v___y_4147_ = _args[5];
lean_object* v_inst_4148_ = _args[6];
lean_object* v_inst_4149_ = _args[7];
lean_object* v_inst_4150_ = _args[8];
lean_object* v_toBind_4151_ = _args[9];
lean_object* v_toPure_4152_ = _args[10];
lean_object* v___x_4153_ = _args[11];
lean_object* v_mk_4154_ = _args[12];
lean_object* v_op_4155_ = _args[13];
lean_object* v_e_4156_ = _args[14];
lean_object* v_fn_4157_ = _args[15];
lean_object* v_simpAtom_4158_ = _args[16];
lean_object* v_____x_4159_ = _args[17];
_start:
{
lean_object* v_res_4160_; 
v_res_4160_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__33(v___f_4142_, v_fn_4143_, v_fn_4144_, v_arg_4145_, v_arg_4146_, v___y_4147_, v_inst_4148_, v_inst_4149_, v_inst_4150_, v_toBind_4151_, v_toPure_4152_, v___x_4153_, v_mk_4154_, v_op_4155_, v_e_4156_, v_fn_4157_, v_simpAtom_4158_, v_____x_4159_);
lean_dec_ref(v___y_4147_);
return v_res_4160_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34(lean_object* v___f_4161_, lean_object* v_e_4162_, lean_object* v___f_4163_, lean_object* v_inst_4164_, lean_object* v_inst_4165_, lean_object* v_inst_4166_, lean_object* v_toBind_4167_, lean_object* v_toPure_4168_, lean_object* v___x_4169_, lean_object* v_simpAtom_4170_, lean_object* v_fn_4171_, lean_object* v_mk_4172_, lean_object* v_op_4173_, lean_object* v___y_4174_, lean_object* v___y_4175_){
_start:
{
if (lean_ptr_tag(v_e_4162_) == 5)
{
lean_object* v_fn_4180_; 
v_fn_4180_ = lean_ctor_get(v_e_4162_, 0);
lean_inc_ref(v_fn_4180_);
if (lean_ptr_tag(v_fn_4180_) == 5)
{
lean_object* v_arg_4181_; lean_object* v_fn_4182_; lean_object* v_arg_4183_; lean_object* v___f_4184_; lean_object* v___x_4185_; lean_object* v___x_4186_; 
v_arg_4181_ = lean_ctor_get(v_e_4162_, 1);
lean_inc_ref(v_arg_4181_);
v_fn_4182_ = lean_ctor_get(v_fn_4180_, 0);
lean_inc_ref(v_fn_4182_);
v_arg_4183_ = lean_ctor_get(v_fn_4180_, 1);
lean_inc_ref_n(v_arg_4183_, 2);
lean_inc(v_simpAtom_4170_);
lean_inc(v_toBind_4167_);
lean_inc(v_inst_4166_);
lean_inc(v_inst_4165_);
lean_inc_ref(v_inst_4164_);
lean_inc_ref(v___y_4174_);
v___f_4184_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__33___boxed), 18, 17);
lean_closure_set(v___f_4184_, 0, v___f_4163_);
lean_closure_set(v___f_4184_, 1, v_fn_4180_);
lean_closure_set(v___f_4184_, 2, v_fn_4182_);
lean_closure_set(v___f_4184_, 3, v_arg_4183_);
lean_closure_set(v___f_4184_, 4, v_arg_4181_);
lean_closure_set(v___f_4184_, 5, v___y_4174_);
lean_closure_set(v___f_4184_, 6, v_inst_4164_);
lean_closure_set(v___f_4184_, 7, v_inst_4165_);
lean_closure_set(v___f_4184_, 8, v_inst_4166_);
lean_closure_set(v___f_4184_, 9, v_toBind_4167_);
lean_closure_set(v___f_4184_, 10, v_toPure_4168_);
lean_closure_set(v___f_4184_, 11, v___x_4169_);
lean_closure_set(v___f_4184_, 12, v_mk_4172_);
lean_closure_set(v___f_4184_, 13, v_op_4173_);
lean_closure_set(v___f_4184_, 14, v_e_4162_);
lean_closure_set(v___f_4184_, 15, v_fn_4171_);
lean_closure_set(v___f_4184_, 16, v_simpAtom_4170_);
v___x_4185_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4164_, v_inst_4165_, v_inst_4166_, v_simpAtom_4170_, v_arg_4183_, v___y_4174_, v___y_4175_);
v___x_4186_ = lean_apply_4(v_toBind_4167_, lean_box(0), lean_box(0), v___x_4185_, v___f_4184_);
return v___x_4186_;
}
else
{
lean_dec_ref(v_fn_4180_);
lean_dec_ref_known(v_e_4162_, 2);
lean_dec_ref(v_op_4173_);
lean_dec_ref(v_mk_4172_);
lean_dec_ref(v_fn_4171_);
lean_dec(v_simpAtom_4170_);
lean_dec(v___x_4169_);
lean_dec(v_toPure_4168_);
lean_dec(v_toBind_4167_);
lean_dec(v_inst_4166_);
lean_dec(v_inst_4165_);
lean_dec_ref(v_inst_4164_);
lean_dec(v___f_4163_);
goto v___jp_4176_;
}
}
else
{
lean_dec_ref(v_op_4173_);
lean_dec_ref(v_mk_4172_);
lean_dec_ref(v_fn_4171_);
lean_dec(v_simpAtom_4170_);
lean_dec(v___x_4169_);
lean_dec(v_toPure_4168_);
lean_dec(v_toBind_4167_);
lean_dec(v_inst_4166_);
lean_dec(v_inst_4165_);
lean_dec_ref(v_inst_4164_);
lean_dec(v___f_4163_);
lean_dec_ref(v_e_4162_);
goto v___jp_4176_;
}
v___jp_4176_:
{
lean_object* v___x_4177_; lean_object* v___x_18502__overap_4178_; lean_object* v___x_4179_; 
v___x_4177_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__3);
v___x_18502__overap_4178_ = l_panic___redArg(v___f_4161_, v___x_4177_);
lean_inc_ref(v___y_4174_);
v___x_4179_ = lean_apply_2(v___x_18502__overap_4178_, v___y_4174_, v___y_4175_);
return v___x_4179_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___boxed(lean_object* v___f_4187_, lean_object* v_e_4188_, lean_object* v___f_4189_, lean_object* v_inst_4190_, lean_object* v_inst_4191_, lean_object* v_inst_4192_, lean_object* v_toBind_4193_, lean_object* v_toPure_4194_, lean_object* v___x_4195_, lean_object* v_simpAtom_4196_, lean_object* v_fn_4197_, lean_object* v_mk_4198_, lean_object* v_op_4199_, lean_object* v___y_4200_, lean_object* v___y_4201_){
_start:
{
lean_object* v_res_4202_; 
v_res_4202_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34(v___f_4187_, v_e_4188_, v___f_4189_, v_inst_4190_, v_inst_4191_, v_inst_4192_, v_toBind_4193_, v_toPure_4194_, v___x_4195_, v_simpAtom_4196_, v_fn_4197_, v_mk_4198_, v_op_4199_, v___y_4200_, v___y_4201_);
lean_dec_ref(v___y_4200_);
lean_dec(v___f_4187_);
return v_res_4202_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___closed__0(void){
_start:
{
lean_object* v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; lean_object* v___x_4206_; lean_object* v___x_4207_; lean_object* v___x_4208_; 
v___x_4203_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__2));
v___x_4204_ = lean_unsigned_to_nat(11u);
v___x_4205_ = lean_unsigned_to_nat(322u);
v___x_4206_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__1));
v___x_4207_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__0));
v___x_4208_ = l_mkPanicMessageWithDecl(v___x_4207_, v___x_4206_, v___x_4205_, v___x_4204_, v___x_4203_);
return v___x_4208_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45(lean_object* v___f_4209_, lean_object* v___f_4210_, lean_object* v_toBind_4211_, lean_object* v_a_4212_, lean_object* v___f_4213_, lean_object* v_fst_4214_, lean_object* v___f_4215_, lean_object* v___f_4216_, lean_object* v___f_4217_, lean_object* v___f_4218_, lean_object* v___f_4219_, lean_object* v___f_4220_, lean_object* v___f_4221_, lean_object* v___f_4222_, lean_object* v___f_4223_, lean_object* v___f_4224_, lean_object* v___f_4225_, lean_object* v___f_4226_, lean_object* v___f_4227_, lean_object* v___f_4228_, lean_object* v_e_4229_, lean_object* v_inst_4230_, lean_object* v_inst_4231_, lean_object* v_toPure_4232_, lean_object* v_inst_4233_, lean_object* v___x_4234_, lean_object* v_simpAtom_4235_, lean_object* v___f_4236_, lean_object* v___f_4237_, lean_object* v___f_4238_, lean_object* v___f_4239_, lean_object* v_____x_4240_){
_start:
{
lean_object* v_fst_4241_; lean_object* v_snd_4242_; lean_object* v___y_4244_; lean_object* v___x_4248_; uint8_t v___x_4249_; 
v_fst_4241_ = lean_ctor_get(v_____x_4240_, 0);
lean_inc(v_fst_4241_);
v_snd_4242_ = lean_ctor_get(v_____x_4240_, 1);
lean_inc(v_snd_4242_);
lean_dec_ref(v_____x_4240_);
v___x_4248_ = l_Lean_Expr_cleanupAnnotations(v_fst_4241_);
lean_dec(v_fst_4241_);
v___x_4249_ = l_Lean_Expr_isApp(v___x_4248_);
if (v___x_4249_ == 0)
{
lean_dec_ref(v___x_4248_);
lean_dec(v___f_4239_);
lean_dec(v___f_4238_);
lean_dec(v___f_4237_);
lean_dec(v_simpAtom_4235_);
lean_dec(v___x_4234_);
lean_dec(v_inst_4233_);
lean_dec(v_toPure_4232_);
lean_dec(v_inst_4231_);
lean_dec_ref(v_inst_4230_);
lean_dec_ref(v_e_4229_);
lean_dec_ref(v___f_4228_);
lean_dec_ref(v___f_4227_);
lean_dec(v___f_4226_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
lean_dec_ref(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v_fst_4214_);
lean_dec(v___f_4213_);
v___y_4244_ = v_a_4212_;
goto v___jp_4243_;
}
else
{
lean_object* v___x_4250_; uint8_t v___x_4251_; 
v___x_4250_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4248_);
lean_dec_ref(v___x_4248_);
v___x_4251_ = l_Lean_Expr_isApp(v___x_4250_);
if (v___x_4251_ == 0)
{
lean_dec_ref(v___x_4250_);
lean_dec(v___f_4239_);
lean_dec(v___f_4238_);
lean_dec(v___f_4237_);
lean_dec(v_simpAtom_4235_);
lean_dec(v___x_4234_);
lean_dec(v_inst_4233_);
lean_dec(v_toPure_4232_);
lean_dec(v_inst_4231_);
lean_dec_ref(v_inst_4230_);
lean_dec_ref(v_e_4229_);
lean_dec_ref(v___f_4228_);
lean_dec_ref(v___f_4227_);
lean_dec(v___f_4226_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
lean_dec_ref(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v_fst_4214_);
lean_dec(v___f_4213_);
v___y_4244_ = v_a_4212_;
goto v___jp_4243_;
}
else
{
lean_object* v___x_4252_; lean_object* v___x_4253_; uint8_t v___x_4254_; 
v___x_4252_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4250_);
v___x_4253_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__43));
v___x_4254_ = l_Lean_Expr_isConstOf(v___x_4252_, v___x_4253_);
if (v___x_4254_ == 0)
{
uint8_t v___x_4255_; 
lean_dec(v___f_4239_);
v___x_4255_ = l_Lean_Expr_isApp(v___x_4252_);
if (v___x_4255_ == 0)
{
lean_dec_ref(v___x_4252_);
lean_dec_ref(v___x_4250_);
lean_dec(v___f_4238_);
lean_dec(v___f_4237_);
lean_dec(v_simpAtom_4235_);
lean_dec(v___x_4234_);
lean_dec(v_inst_4233_);
lean_dec(v_toPure_4232_);
lean_dec(v_inst_4231_);
lean_dec_ref(v_inst_4230_);
lean_dec_ref(v_e_4229_);
lean_dec_ref(v___f_4228_);
lean_dec_ref(v___f_4227_);
lean_dec(v___f_4226_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
lean_dec_ref(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v_fst_4214_);
lean_dec(v___f_4213_);
v___y_4244_ = v_a_4212_;
goto v___jp_4243_;
}
else
{
lean_object* v___x_4256_; lean_object* v___x_4257_; uint8_t v___x_4258_; 
v___x_4256_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4252_);
lean_dec_ref(v___x_4252_);
v___x_4257_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22));
v___x_4258_ = l_Lean_Expr_isConstOf(v___x_4256_, v___x_4257_);
if (v___x_4258_ == 0)
{
lean_object* v___x_4259_; uint8_t v___x_4260_; 
lean_dec_ref(v___x_4250_);
lean_dec(v___f_4238_);
v___x_4259_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_4260_ = l_Lean_Expr_isConstOf(v___x_4256_, v___x_4259_);
if (v___x_4260_ == 0)
{
uint8_t v___x_4261_; 
lean_dec(v___f_4237_);
lean_dec(v_simpAtom_4235_);
lean_dec(v___x_4234_);
lean_dec(v_inst_4233_);
lean_dec(v_toPure_4232_);
lean_dec(v_inst_4231_);
lean_dec_ref(v_inst_4230_);
lean_dec_ref(v_e_4229_);
v___x_4261_ = l_Lean_Expr_isApp(v___x_4256_);
if (v___x_4261_ == 0)
{
lean_dec_ref(v___x_4256_);
lean_dec_ref(v___f_4228_);
lean_dec_ref(v___f_4227_);
lean_dec(v___f_4226_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
lean_dec_ref(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v_fst_4214_);
lean_dec(v___f_4213_);
v___y_4244_ = v_a_4212_;
goto v___jp_4243_;
}
else
{
lean_object* v___x_4262_; uint8_t v___x_4263_; 
v___x_4262_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4256_);
v___x_4263_ = l_Lean_Expr_isApp(v___x_4262_);
if (v___x_4263_ == 0)
{
lean_dec_ref(v___x_4262_);
lean_dec_ref(v___x_4256_);
lean_dec_ref(v___f_4228_);
lean_dec_ref(v___f_4227_);
lean_dec(v___f_4226_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
lean_dec_ref(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v_fst_4214_);
lean_dec(v___f_4213_);
v___y_4244_ = v_a_4212_;
goto v___jp_4243_;
}
else
{
lean_object* v___x_4264_; uint8_t v___x_4265_; 
v___x_4264_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4262_);
v___x_4265_ = l_Lean_Expr_isApp(v___x_4264_);
if (v___x_4265_ == 0)
{
lean_dec_ref(v___x_4264_);
lean_dec_ref(v___x_4262_);
lean_dec_ref(v___x_4256_);
lean_dec_ref(v___f_4228_);
lean_dec_ref(v___f_4227_);
lean_dec(v___f_4226_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
lean_dec_ref(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v_fst_4214_);
lean_dec(v___f_4213_);
v___y_4244_ = v_a_4212_;
goto v___jp_4243_;
}
else
{
lean_object* v_arg_4266_; lean_object* v___x_4267_; lean_object* v___x_4268_; uint8_t v___x_4269_; 
v_arg_4266_ = lean_ctor_get(v___x_4264_, 1);
lean_inc_ref(v_arg_4266_);
v___x_4267_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4264_);
lean_dec_ref(v___x_4264_);
v___x_4268_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6));
v___x_4269_ = l_Lean_Expr_isConstOf(v___x_4267_, v___x_4268_);
if (v___x_4269_ == 0)
{
lean_object* v_arg_4270_; lean_object* v_arg_4271_; lean_object* v___x_4272_; uint8_t v___x_4273_; 
lean_dec_ref(v___f_4228_);
lean_dec_ref(v___f_4227_);
lean_dec(v___f_4226_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec(v___f_4222_);
v_arg_4270_ = lean_ctor_get(v___x_4256_, 1);
lean_inc_ref(v_arg_4270_);
lean_dec_ref(v___x_4256_);
v_arg_4271_ = lean_ctor_get(v___x_4262_, 1);
lean_inc_ref(v_arg_4271_);
lean_dec_ref(v___x_4262_);
v___x_4272_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6));
v___x_4273_ = l_Lean_Expr_isConstOf(v___x_4267_, v___x_4272_);
if (v___x_4273_ == 0)
{
lean_object* v___x_4274_; uint8_t v___x_4275_; 
lean_dec(v___f_4221_);
lean_dec_ref(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec(v___f_4218_);
v___x_4274_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31));
v___x_4275_ = l_Lean_Expr_isConstOf(v___x_4267_, v___x_4274_);
lean_dec_ref(v___x_4267_);
if (v___x_4275_ == 0)
{
lean_dec_ref(v_arg_4271_);
lean_dec_ref(v_arg_4270_);
lean_dec_ref(v_arg_4266_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v_fst_4214_);
lean_dec(v___f_4213_);
v___y_4244_ = v_a_4212_;
goto v___jp_4243_;
}
else
{
lean_object* v___x_4276_; 
lean_dec(v___f_4209_);
v___x_4276_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_arg_4266_, v_arg_4271_, v_arg_4270_);
lean_dec_ref(v_arg_4270_);
lean_dec_ref(v_arg_4271_);
if (!lean_is_scalar(v___x_4276_))
{
lean_object* v_addFn_4279_; lean_object* v___x_4280_; 
lean_dec_ref_known(v___x_4276_, 1);
lean_dec(v___f_4213_);
lean_dec(v_toBind_4211_);
lean_dec(v___f_4210_);
v_addFn_4279_ = lean_ctor_get(v_fst_4214_, 4);
lean_inc_ref(v_addFn_4279_);
lean_dec_ref(v_fst_4214_);
lean_inc_ref(v_a_4212_);
v___x_4280_ = lean_apply_5(v___f_4215_, v_addFn_4279_, v___f_4216_, v___f_4217_, v_a_4212_, v_snd_4242_);
return v___x_4280_;
}
else
{
lean_object* v___x_4277_; lean_object* v___x_4278_; 
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v_fst_4214_);
lean_inc_ref(v_a_4212_);
v___x_4277_ = lean_apply_2(v___f_4210_, v_a_4212_, v_snd_4242_);
v___x_4278_ = lean_apply_4(v_toBind_4211_, lean_box(0), lean_box(0), v___x_4277_, v___f_4213_);
return v___x_4278_;
}
}
}
else
{
lean_object* v_subFn_x3f_4281_; 
lean_dec_ref(v___x_4267_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4213_);
lean_dec(v___f_4209_);
v_subFn_x3f_4281_ = lean_ctor_get(v_fst_4214_, 8);
lean_inc(v_subFn_x3f_4281_);
lean_dec_ref(v_fst_4214_);
if (lean_obj_tag(v_subFn_x3f_4281_) == 1)
{
lean_object* v_val_4282_; lean_object* v___x_4283_; 
lean_dec(v___f_4221_);
v_val_4282_ = lean_ctor_get(v_subFn_x3f_4281_, 0);
lean_inc(v_val_4282_);
lean_dec_ref_known(v_subFn_x3f_4281_, 1);
v___x_4283_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_arg_4266_, v_arg_4271_, v_arg_4270_);
lean_dec_ref(v_arg_4270_);
lean_dec_ref(v_arg_4271_);
if (!lean_is_scalar(v___x_4283_))
{
lean_object* v___x_4286_; 
lean_dec_ref_known(v___x_4283_, 1);
lean_dec(v___f_4218_);
lean_dec(v_toBind_4211_);
lean_dec(v___f_4210_);
lean_inc_ref(v_a_4212_);
v___x_4286_ = lean_apply_5(v___f_4215_, v_val_4282_, v___f_4219_, v___f_4220_, v_a_4212_, v_snd_4242_);
return v___x_4286_;
}
else
{
lean_object* v___x_4284_; lean_object* v___x_4285_; 
lean_dec(v_val_4282_);
lean_dec_ref(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec(v___f_4215_);
lean_inc_ref(v_a_4212_);
v___x_4284_ = lean_apply_2(v___f_4210_, v_a_4212_, v_snd_4242_);
v___x_4285_ = lean_apply_4(v_toBind_4211_, lean_box(0), lean_box(0), v___x_4284_, v___f_4218_);
return v___x_4285_;
}
}
else
{
lean_object* v___x_4287_; lean_object* v___x_4288_; 
lean_dec(v_subFn_x3f_4281_);
lean_dec_ref(v_arg_4271_);
lean_dec_ref(v_arg_4270_);
lean_dec_ref(v_arg_4266_);
lean_dec_ref(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec(v___f_4215_);
lean_inc_ref(v_a_4212_);
v___x_4287_ = lean_apply_2(v___f_4210_, v_a_4212_, v_snd_4242_);
v___x_4288_ = lean_apply_4(v_toBind_4211_, lean_box(0), lean_box(0), v___x_4287_, v___f_4221_);
return v___x_4288_;
}
}
}
else
{
lean_object* v___x_4289_; uint8_t v___x_4290_; 
lean_dec_ref(v___x_4267_);
lean_dec_ref(v___x_4262_);
lean_dec_ref(v___x_4256_);
lean_dec(v___f_4221_);
lean_dec_ref(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec(v___f_4213_);
lean_dec(v___f_4209_);
v___x_4289_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_4290_ = l_Lean_Expr_isConstOf(v_arg_4266_, v___x_4289_);
if (v___x_4290_ == 0)
{
lean_object* v___x_4291_; uint8_t v___x_4292_; 
lean_dec_ref(v___f_4228_);
lean_dec_ref(v___f_4227_);
v___x_4291_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5));
v___x_4292_ = l_Lean_Expr_isConstOf(v_arg_4266_, v___x_4291_);
lean_dec_ref(v_arg_4266_);
if (v___x_4292_ == 0)
{
lean_object* v___x_4293_; lean_object* v___x_4294_; 
lean_dec(v___f_4226_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec_ref(v_fst_4214_);
lean_inc_ref(v_a_4212_);
v___x_4293_ = lean_apply_2(v___f_4210_, v_a_4212_, v_snd_4242_);
v___x_4294_ = lean_apply_4(v_toBind_4211_, lean_box(0), lean_box(0), v___x_4293_, v___f_4222_);
return v___x_4294_;
}
else
{
lean_object* v_intSMulFn_x3f_4295_; 
lean_dec(v___f_4222_);
v_intSMulFn_x3f_4295_ = lean_ctor_get(v_fst_4214_, 10);
lean_inc(v_intSMulFn_x3f_4295_);
lean_dec_ref(v_fst_4214_);
if (lean_obj_tag(v_intSMulFn_x3f_4295_) == 1)
{
lean_object* v_val_4296_; lean_object* v___x_4297_; 
lean_dec(v___f_4226_);
lean_dec(v_toBind_4211_);
lean_dec(v___f_4210_);
v_val_4296_ = lean_ctor_get(v_intSMulFn_x3f_4295_, 0);
lean_inc(v_val_4296_);
lean_dec_ref_known(v_intSMulFn_x3f_4295_, 1);
lean_inc_ref(v_a_4212_);
v___x_4297_ = lean_apply_5(v___f_4223_, v_val_4296_, v___f_4224_, v___f_4225_, v_a_4212_, v_snd_4242_);
return v___x_4297_;
}
else
{
lean_object* v___x_4298_; lean_object* v___x_4299_; 
lean_dec(v_intSMulFn_x3f_4295_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_inc_ref(v_a_4212_);
v___x_4298_ = lean_apply_2(v___f_4210_, v_a_4212_, v_snd_4242_);
v___x_4299_ = lean_apply_4(v_toBind_4211_, lean_box(0), lean_box(0), v___x_4298_, v___f_4226_);
return v___x_4299_;
}
}
}
else
{
lean_object* v_natSMulFn_4300_; lean_object* v___x_4301_; 
lean_dec_ref(v_arg_4266_);
lean_dec(v___f_4226_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4222_);
lean_dec(v_toBind_4211_);
lean_dec(v___f_4210_);
v_natSMulFn_4300_ = lean_ctor_get(v_fst_4214_, 5);
lean_inc_ref(v_natSMulFn_4300_);
lean_dec_ref(v_fst_4214_);
lean_inc_ref(v_a_4212_);
v___x_4301_ = lean_apply_5(v___f_4223_, v_natSMulFn_4300_, v___f_4227_, v___f_4228_, v_a_4212_, v_snd_4242_);
return v___x_4301_;
}
}
}
}
}
}
else
{
lean_object* v_negFn_x3f_4302_; 
lean_dec_ref(v___x_4256_);
lean_dec_ref(v___f_4228_);
lean_dec_ref(v___f_4227_);
lean_dec(v___f_4226_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
lean_dec_ref(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec(v___f_4213_);
lean_dec(v___f_4209_);
v_negFn_x3f_4302_ = lean_ctor_get(v_fst_4214_, 9);
lean_inc(v_negFn_x3f_4302_);
lean_dec_ref(v_fst_4214_);
if (lean_obj_tag(v_negFn_x3f_4302_) == 1)
{
lean_dec(v___f_4237_);
lean_dec(v___f_4210_);
if (lean_ptr_tag(v_e_4229_) == 5)
{
lean_object* v_val_4303_; lean_object* v_fn_4304_; lean_object* v_arg_4305_; lean_object* v___x_4306_; lean_object* v___f_4307_; lean_object* v___f_4308_; lean_object* v___x_4309_; lean_object* v___f_4310_; lean_object* v___x_4311_; lean_object* v___x_4312_; 
v_val_4303_ = lean_ctor_get(v_negFn_x3f_4302_, 0);
lean_inc(v_val_4303_);
lean_dec_ref_known(v_negFn_x3f_4302_, 1);
v_fn_4304_ = lean_ctor_get(v_e_4229_, 0);
lean_inc_ref_n(v_fn_4304_, 2);
v_arg_4305_ = lean_ctor_get(v_e_4229_, 1);
lean_inc_ref_n(v_arg_4305_, 3);
v___x_4306_ = lean_box(v___x_4260_);
lean_inc_ref_n(v_e_4229_, 2);
lean_inc_ref_n(v_inst_4230_, 2);
v___f_4307_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__36___boxed), 4, 3);
lean_closure_set(v___f_4307_, 0, v_inst_4230_);
lean_closure_set(v___f_4307_, 1, v_e_4229_);
lean_closure_set(v___f_4307_, 2, v___x_4306_);
lean_inc_n(v_toBind_4211_, 2);
lean_inc(v_toPure_4232_);
lean_inc_n(v_inst_4231_, 2);
v___f_4308_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__38), 8, 7);
lean_closure_set(v___f_4308_, 0, v_e_4229_);
lean_closure_set(v___f_4308_, 1, v_fn_4304_);
lean_closure_set(v___f_4308_, 2, v_arg_4305_);
lean_closure_set(v___f_4308_, 3, v_inst_4231_);
lean_closure_set(v___f_4308_, 4, v_toPure_4232_);
lean_closure_set(v___f_4308_, 5, v_toBind_4211_);
lean_closure_set(v___f_4308_, 6, v___f_4307_);
v___x_4309_ = lean_box(v___x_4258_);
lean_inc_ref(v_a_4212_);
lean_inc(v_inst_4233_);
v___f_4310_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__40___boxed), 14, 13);
lean_closure_set(v___f_4310_, 0, v___x_4309_);
lean_closure_set(v___f_4310_, 1, v_toPure_4232_);
lean_closure_set(v___f_4310_, 2, v_inst_4230_);
lean_closure_set(v___f_4310_, 3, v_inst_4231_);
lean_closure_set(v___f_4310_, 4, v_inst_4233_);
lean_closure_set(v___f_4310_, 5, v_arg_4305_);
lean_closure_set(v___f_4310_, 6, v_a_4212_);
lean_closure_set(v___f_4310_, 7, v_toBind_4211_);
lean_closure_set(v___f_4310_, 8, v___f_4308_);
lean_closure_set(v___f_4310_, 9, v___x_4234_);
lean_closure_set(v___f_4310_, 10, v_e_4229_);
lean_closure_set(v___f_4310_, 11, v_fn_4304_);
lean_closure_set(v___f_4310_, 12, v_val_4303_);
v___x_4311_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4230_, v_inst_4231_, v_inst_4233_, v_simpAtom_4235_, v_arg_4305_, v_a_4212_, v_snd_4242_);
v___x_4312_ = lean_apply_4(v_toBind_4211_, lean_box(0), lean_box(0), v___x_4311_, v___f_4310_);
return v___x_4312_;
}
else
{
lean_object* v___x_4313_; lean_object* v___x_18773__overap_4314_; lean_object* v___x_4315_; 
lean_dec_ref_known(v_negFn_x3f_4302_, 1);
lean_dec(v_simpAtom_4235_);
lean_dec(v___x_4234_);
lean_dec(v_inst_4233_);
lean_dec(v_toPure_4232_);
lean_dec(v_inst_4231_);
lean_dec_ref(v_inst_4230_);
lean_dec_ref(v_e_4229_);
lean_dec(v_toBind_4211_);
v___x_4313_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___closed__0);
v___x_18773__overap_4314_ = l_panic___redArg(v___f_4236_, v___x_4313_);
lean_inc_ref(v_a_4212_);
v___x_4315_ = lean_apply_2(v___x_18773__overap_4314_, v_a_4212_, v_snd_4242_);
return v___x_4315_;
}
}
else
{
lean_object* v___x_4316_; lean_object* v___x_4317_; 
lean_dec(v_negFn_x3f_4302_);
lean_dec(v_simpAtom_4235_);
lean_dec(v___x_4234_);
lean_dec(v_inst_4233_);
lean_dec(v_toPure_4232_);
lean_dec(v_inst_4231_);
lean_dec_ref(v_inst_4230_);
lean_dec_ref(v_e_4229_);
lean_inc_ref(v_a_4212_);
v___x_4316_ = lean_apply_2(v___f_4210_, v_a_4212_, v_snd_4242_);
v___x_4317_ = lean_apply_4(v_toBind_4211_, lean_box(0), lean_box(0), v___x_4316_, v___f_4237_);
return v___x_4317_;
}
}
}
else
{
lean_object* v_arg_4318_; lean_object* v___x_4319_; lean_object* v___f_4320_; lean_object* v___x_4321_; lean_object* v___f_4322_; lean_object* v___x_4323_; lean_object* v___x_4324_; 
lean_dec_ref(v___x_4256_);
lean_dec(v___f_4237_);
lean_dec(v_simpAtom_4235_);
lean_dec(v___x_4234_);
lean_dec_ref(v___f_4228_);
lean_dec_ref(v___f_4227_);
lean_dec(v___f_4226_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
lean_dec_ref(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec(v___f_4213_);
lean_dec(v___f_4209_);
v_arg_4318_ = lean_ctor_get(v___x_4250_, 1);
lean_inc_ref(v_arg_4318_);
lean_dec_ref(v___x_4250_);
v___x_4319_ = lean_box(v___x_4254_);
lean_inc(v_toPure_4232_);
lean_inc_n(v_toBind_4211_, 2);
lean_inc_ref_n(v_a_4212_, 2);
v___f_4320_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___boxed), 9, 8);
lean_closure_set(v___f_4320_, 0, v___f_4210_);
lean_closure_set(v___f_4320_, 1, v_a_4212_);
lean_closure_set(v___f_4320_, 2, v_toBind_4211_);
lean_closure_set(v___f_4320_, 3, v___f_4238_);
lean_closure_set(v___f_4320_, 4, v_arg_4318_);
lean_closure_set(v___f_4320_, 5, v_fst_4214_);
lean_closure_set(v___f_4320_, 6, v___x_4319_);
lean_closure_set(v___f_4320_, 7, v_toPure_4232_);
v___x_4321_ = lean_box(v___x_4254_);
lean_inc_ref(v_e_4229_);
lean_inc_ref(v_inst_4230_);
v___f_4322_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__44___boxed), 9, 8);
lean_closure_set(v___f_4322_, 0, v_inst_4230_);
lean_closure_set(v___f_4322_, 1, v_inst_4231_);
lean_closure_set(v___f_4322_, 2, v_a_4212_);
lean_closure_set(v___f_4322_, 3, v___x_4321_);
lean_closure_set(v___f_4322_, 4, v_toPure_4232_);
lean_closure_set(v___f_4322_, 5, v_e_4229_);
lean_closure_set(v___f_4322_, 6, v_toBind_4211_);
lean_closure_set(v___f_4322_, 7, v___f_4320_);
v___x_4323_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg(v_inst_4230_, v_inst_4233_, v_e_4229_, v_snd_4242_);
lean_dec_ref(v_e_4229_);
v___x_4324_ = lean_apply_4(v_toBind_4211_, lean_box(0), lean_box(0), v___x_4323_, v___f_4322_);
return v___x_4324_;
}
}
}
else
{
lean_object* v___x_4325_; lean_object* v___x_4326_; lean_object* v___f_4327_; lean_object* v___x_4328_; lean_object* v___x_4329_; 
lean_dec_ref(v___x_4252_);
lean_dec_ref(v___x_4250_);
lean_dec(v___f_4238_);
lean_dec(v___f_4237_);
lean_dec(v_simpAtom_4235_);
lean_dec(v___x_4234_);
lean_dec(v_inst_4233_);
lean_dec_ref(v_inst_4230_);
lean_dec_ref(v___f_4228_);
lean_dec_ref(v___f_4227_);
lean_dec(v___f_4226_);
lean_dec_ref(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
lean_dec_ref(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec(v___f_4215_);
lean_dec_ref(v_fst_4214_);
lean_dec(v___f_4213_);
lean_dec(v___f_4210_);
lean_dec(v___f_4209_);
v___x_4325_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed), 8, 1);
lean_closure_set(v___x_4325_, 0, v_e_4229_);
v___x_4326_ = lean_apply_2(v_inst_4231_, lean_box(0), v___x_4325_);
v___f_4327_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13), 3, 2);
lean_closure_set(v___f_4327_, 0, v_snd_4242_);
lean_closure_set(v___f_4327_, 1, v_toPure_4232_);
lean_inc(v_toBind_4211_);
v___x_4328_ = lean_apply_4(v_toBind_4211_, lean_box(0), lean_box(0), v___x_4326_, v___f_4327_);
v___x_4329_ = lean_apply_4(v_toBind_4211_, lean_box(0), lean_box(0), v___x_4328_, v___f_4239_);
return v___x_4329_;
}
}
}
v___jp_4243_:
{
lean_object* v___f_4245_; lean_object* v___x_4246_; lean_object* v___x_4247_; 
lean_inc_ref_n(v___y_4244_, 2);
v___f_4245_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__35___boxed), 3, 2);
lean_closure_set(v___f_4245_, 0, v___f_4209_);
lean_closure_set(v___f_4245_, 1, v___y_4244_);
v___x_4246_ = lean_apply_2(v___f_4210_, v___y_4244_, v_snd_4242_);
v___x_4247_ = lean_apply_4(v_toBind_4211_, lean_box(0), lean_box(0), v___x_4246_, v___f_4245_);
return v___x_4247_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___boxed(lean_object** _args){
lean_object* v___f_4330_ = _args[0];
lean_object* v___f_4331_ = _args[1];
lean_object* v_toBind_4332_ = _args[2];
lean_object* v_a_4333_ = _args[3];
lean_object* v___f_4334_ = _args[4];
lean_object* v_fst_4335_ = _args[5];
lean_object* v___f_4336_ = _args[6];
lean_object* v___f_4337_ = _args[7];
lean_object* v___f_4338_ = _args[8];
lean_object* v___f_4339_ = _args[9];
lean_object* v___f_4340_ = _args[10];
lean_object* v___f_4341_ = _args[11];
lean_object* v___f_4342_ = _args[12];
lean_object* v___f_4343_ = _args[13];
lean_object* v___f_4344_ = _args[14];
lean_object* v___f_4345_ = _args[15];
lean_object* v___f_4346_ = _args[16];
lean_object* v___f_4347_ = _args[17];
lean_object* v___f_4348_ = _args[18];
lean_object* v___f_4349_ = _args[19];
lean_object* v_e_4350_ = _args[20];
lean_object* v_inst_4351_ = _args[21];
lean_object* v_inst_4352_ = _args[22];
lean_object* v_toPure_4353_ = _args[23];
lean_object* v_inst_4354_ = _args[24];
lean_object* v___x_4355_ = _args[25];
lean_object* v_simpAtom_4356_ = _args[26];
lean_object* v___f_4357_ = _args[27];
lean_object* v___f_4358_ = _args[28];
lean_object* v___f_4359_ = _args[29];
lean_object* v___f_4360_ = _args[30];
lean_object* v_____x_4361_ = _args[31];
_start:
{
lean_object* v_res_4362_; 
v_res_4362_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45(v___f_4330_, v___f_4331_, v_toBind_4332_, v_a_4333_, v___f_4334_, v_fst_4335_, v___f_4336_, v___f_4337_, v___f_4338_, v___f_4339_, v___f_4340_, v___f_4341_, v___f_4342_, v___f_4343_, v___f_4344_, v___f_4345_, v___f_4346_, v___f_4347_, v___f_4348_, v___f_4349_, v_e_4350_, v_inst_4351_, v_inst_4352_, v_toPure_4353_, v_inst_4354_, v___x_4355_, v_simpAtom_4356_, v___f_4357_, v___f_4358_, v___f_4359_, v___f_4360_, v_____x_4361_);
lean_dec(v___f_4357_);
lean_dec_ref(v_a_4333_);
return v_res_4362_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46(lean_object* v_e_4363_, lean_object* v_inst_4364_, lean_object* v_inst_4365_, lean_object* v_toPure_4366_, lean_object* v_toBind_4367_, lean_object* v_inst_4368_, lean_object* v_simpAtom_4369_, lean_object* v_a_4370_, lean_object* v___f_4371_, lean_object* v___f_4372_, lean_object* v___f_4373_, lean_object* v___f_4374_, lean_object* v___f_4375_, lean_object* v___f_4376_, lean_object* v___f_4377_, lean_object* v___f_4378_, lean_object* v___f_4379_, lean_object* v___f_4380_, lean_object* v___f_4381_, lean_object* v___f_4382_, lean_object* v___f_4383_, lean_object* v___f_4384_, lean_object* v___f_4385_, lean_object* v___f_4386_, lean_object* v___f_4387_, lean_object* v___f_4388_, lean_object* v___f_4389_, lean_object* v_____x_4390_){
_start:
{
if (lean_ptr_tag(v_e_4363_) == 10)
{
lean_object* v_snd_4391_; lean_object* v_expr_4392_; lean_object* v___f_4393_; lean_object* v___x_4394_; lean_object* v___x_4395_; 
lean_dec(v___f_4389_);
lean_dec(v___f_4388_);
lean_dec_ref(v___f_4387_);
lean_dec_ref(v___f_4386_);
lean_dec(v___f_4385_);
lean_dec_ref(v___f_4384_);
lean_dec_ref(v___f_4383_);
lean_dec(v___f_4382_);
lean_dec(v___f_4381_);
lean_dec_ref(v___f_4380_);
lean_dec_ref(v___f_4379_);
lean_dec(v___f_4378_);
lean_dec_ref(v___f_4377_);
lean_dec_ref(v___f_4376_);
lean_dec(v___f_4375_);
lean_dec(v___f_4374_);
lean_dec(v___f_4373_);
lean_dec(v___f_4372_);
lean_dec(v___f_4371_);
v_snd_4391_ = lean_ctor_get(v_____x_4390_, 1);
lean_inc(v_snd_4391_);
lean_dec_ref(v_____x_4390_);
v_expr_4392_ = lean_ctor_get(v_e_4363_, 1);
lean_inc_ref_n(v_expr_4392_, 2);
lean_inc(v_toBind_4367_);
lean_inc(v_inst_4365_);
lean_inc_ref(v_inst_4364_);
v___f_4393_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__14), 7, 6);
lean_closure_set(v___f_4393_, 0, v_expr_4392_);
lean_closure_set(v___f_4393_, 1, v_inst_4364_);
lean_closure_set(v___f_4393_, 2, v_inst_4365_);
lean_closure_set(v___f_4393_, 3, v_e_4363_);
lean_closure_set(v___f_4393_, 4, v_toPure_4366_);
lean_closure_set(v___f_4393_, 5, v_toBind_4367_);
v___x_4394_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4364_, v_inst_4365_, v_inst_4368_, v_simpAtom_4369_, v_expr_4392_, v_a_4370_, v_snd_4391_);
v___x_4395_ = lean_apply_4(v_toBind_4367_, lean_box(0), lean_box(0), v___x_4394_, v___f_4393_);
return v___x_4395_;
}
else
{
lean_object* v_fst_4396_; lean_object* v_snd_4397_; lean_object* v___x_4399_; uint8_t v_isShared_4400_; uint8_t v_isSharedCheck_4419_; 
v_fst_4396_ = lean_ctor_get(v_____x_4390_, 0);
v_snd_4397_ = lean_ctor_get(v_____x_4390_, 1);
v_isSharedCheck_4419_ = !lean_is_exclusive(v_____x_4390_);
if (v_isSharedCheck_4419_ == 0)
{
v___x_4399_ = v_____x_4390_;
v_isShared_4400_ = v_isSharedCheck_4419_;
goto v_resetjp_4398_;
}
else
{
lean_inc(v_snd_4397_);
lean_inc(v_fst_4396_);
lean_dec(v_____x_4390_);
v___x_4399_ = lean_box(0);
v_isShared_4400_ = v_isSharedCheck_4419_;
goto v_resetjp_4398_;
}
v_resetjp_4398_:
{
lean_object* v___x_4401_; lean_object* v___x_4402_; lean_object* v___f_4403_; lean_object* v___f_4404_; lean_object* v___f_4405_; lean_object* v___x_4406_; lean_object* v___x_4408_; 
lean_inc_n(v_simpAtom_4369_, 2);
lean_inc_ref_n(v_e_4363_, 3);
v___x_4401_ = lean_apply_1(v_simpAtom_4369_, v_e_4363_);
v___x_4402_ = l_Lean_indentExpr(v_e_4363_);
lean_inc(v___x_4401_);
lean_inc(v_inst_4368_);
lean_inc_ref(v_inst_4364_);
lean_inc_n(v_toBind_4367_, 3);
lean_inc(v_inst_4365_);
lean_inc_n(v_toPure_4366_, 3);
lean_inc(v___f_4372_);
lean_inc(v___f_4371_);
v___f_4403_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___boxed), 15, 10);
lean_closure_set(v___f_4403_, 0, v___f_4371_);
lean_closure_set(v___f_4403_, 1, v_e_4363_);
lean_closure_set(v___f_4403_, 2, v___f_4372_);
lean_closure_set(v___f_4403_, 3, v_toPure_4366_);
lean_closure_set(v___f_4403_, 4, v_inst_4365_);
lean_closure_set(v___f_4403_, 5, v_toBind_4367_);
lean_closure_set(v___f_4403_, 6, v_inst_4364_);
lean_closure_set(v___f_4403_, 7, v_inst_4368_);
lean_closure_set(v___f_4403_, 8, v_simpAtom_4369_);
lean_closure_set(v___f_4403_, 9, v___x_4401_);
v___f_4404_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__25___boxed), 5, 3);
lean_closure_set(v___f_4404_, 0, v_toPure_4366_);
lean_closure_set(v___f_4404_, 1, v_toBind_4367_);
lean_closure_set(v___f_4404_, 2, v___x_4401_);
lean_inc_ref(v_a_4370_);
lean_inc_ref(v___f_4404_);
lean_inc(v_fst_4396_);
v___f_4405_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__23___boxed), 7, 6);
lean_closure_set(v___f_4405_, 0, v_fst_4396_);
lean_closure_set(v___f_4405_, 1, v___f_4404_);
lean_closure_set(v___f_4405_, 2, v_a_4370_);
lean_closure_set(v___f_4405_, 3, v_toBind_4367_);
lean_closure_set(v___f_4405_, 4, v___f_4373_);
lean_closure_set(v___f_4405_, 5, v_toPure_4366_);
v___x_4406_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__1, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__1);
if (v_isShared_4400_ == 0)
{
lean_ctor_set_tag(v___x_4399_, 7);
lean_ctor_set(v___x_4399_, 1, v___x_4402_);
lean_ctor_set(v___x_4399_, 0, v___x_4406_);
v___x_4408_ = v___x_4399_;
goto v_reusejp_4407_;
}
else
{
lean_object* v_reuseFailAlloc_4418_; 
v_reuseFailAlloc_4418_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4418_, 0, v___x_4406_);
lean_ctor_set(v_reuseFailAlloc_4418_, 1, v___x_4402_);
v___x_4408_ = v_reuseFailAlloc_4418_;
goto v_reusejp_4407_;
}
v_reusejp_4407_:
{
lean_object* v___x_4409_; lean_object* v___x_4410_; lean_object* v___f_4411_; lean_object* v___f_4412_; lean_object* v___x_4413_; lean_object* v___x_4414_; lean_object* v___f_4415_; lean_object* v___x_4416_; lean_object* v___x_4417_; 
v___x_4409_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_reportIssueIfVerbose___boxed), 8, 1);
lean_closure_set(v___x_4409_, 0, v___x_4408_);
lean_inc_n(v_inst_4365_, 2);
v___x_4410_ = lean_apply_2(v_inst_4365_, lean_box(0), v___x_4409_);
lean_inc(v_simpAtom_4369_);
lean_inc(v___x_4410_);
lean_inc_n(v_toPure_4366_, 2);
lean_inc_n(v_toBind_4367_, 3);
lean_inc_n(v_inst_4368_, 2);
lean_inc_ref(v_inst_4364_);
lean_inc_ref_n(v_e_4363_, 2);
lean_inc(v___f_4371_);
v___f_4411_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___boxed), 15, 10);
lean_closure_set(v___f_4411_, 0, v___f_4371_);
lean_closure_set(v___f_4411_, 1, v_e_4363_);
lean_closure_set(v___f_4411_, 2, v___f_4372_);
lean_closure_set(v___f_4411_, 3, v_inst_4364_);
lean_closure_set(v___f_4411_, 4, v_inst_4365_);
lean_closure_set(v___f_4411_, 5, v_inst_4368_);
lean_closure_set(v___f_4411_, 6, v_toBind_4367_);
lean_closure_set(v___f_4411_, 7, v_toPure_4366_);
lean_closure_set(v___f_4411_, 8, v___x_4410_);
lean_closure_set(v___f_4411_, 9, v_simpAtom_4369_);
lean_inc_ref(v_a_4370_);
v___f_4412_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___boxed), 32, 31);
lean_closure_set(v___f_4412_, 0, v___f_4374_);
lean_closure_set(v___f_4412_, 1, v___f_4404_);
lean_closure_set(v___f_4412_, 2, v_toBind_4367_);
lean_closure_set(v___f_4412_, 3, v_a_4370_);
lean_closure_set(v___f_4412_, 4, v___f_4375_);
lean_closure_set(v___f_4412_, 5, v_fst_4396_);
lean_closure_set(v___f_4412_, 6, v___f_4411_);
lean_closure_set(v___f_4412_, 7, v___f_4376_);
lean_closure_set(v___f_4412_, 8, v___f_4377_);
lean_closure_set(v___f_4412_, 9, v___f_4378_);
lean_closure_set(v___f_4412_, 10, v___f_4379_);
lean_closure_set(v___f_4412_, 11, v___f_4380_);
lean_closure_set(v___f_4412_, 12, v___f_4381_);
lean_closure_set(v___f_4412_, 13, v___f_4382_);
lean_closure_set(v___f_4412_, 14, v___f_4403_);
lean_closure_set(v___f_4412_, 15, v___f_4383_);
lean_closure_set(v___f_4412_, 16, v___f_4384_);
lean_closure_set(v___f_4412_, 17, v___f_4385_);
lean_closure_set(v___f_4412_, 18, v___f_4386_);
lean_closure_set(v___f_4412_, 19, v___f_4387_);
lean_closure_set(v___f_4412_, 20, v_e_4363_);
lean_closure_set(v___f_4412_, 21, v_inst_4364_);
lean_closure_set(v___f_4412_, 22, v_inst_4365_);
lean_closure_set(v___f_4412_, 23, v_toPure_4366_);
lean_closure_set(v___f_4412_, 24, v_inst_4368_);
lean_closure_set(v___f_4412_, 25, v___x_4410_);
lean_closure_set(v___f_4412_, 26, v_simpAtom_4369_);
lean_closure_set(v___f_4412_, 27, v___f_4371_);
lean_closure_set(v___f_4412_, 28, v___f_4388_);
lean_closure_set(v___f_4412_, 29, v___f_4389_);
lean_closure_set(v___f_4412_, 30, v___f_4405_);
v___x_4413_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateMVarsIfMVarApp___boxed), 6, 1);
lean_closure_set(v___x_4413_, 0, v_e_4363_);
v___x_4414_ = lean_apply_2(v_inst_4368_, lean_box(0), v___x_4413_);
v___f_4415_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13), 3, 2);
lean_closure_set(v___f_4415_, 0, v_snd_4397_);
lean_closure_set(v___f_4415_, 1, v_toPure_4366_);
v___x_4416_ = lean_apply_4(v_toBind_4367_, lean_box(0), lean_box(0), v___x_4414_, v___f_4415_);
v___x_4417_ = lean_apply_4(v_toBind_4367_, lean_box(0), lean_box(0), v___x_4416_, v___f_4412_);
return v___x_4417_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___boxed(lean_object** _args){
lean_object* v_e_4420_ = _args[0];
lean_object* v_inst_4421_ = _args[1];
lean_object* v_inst_4422_ = _args[2];
lean_object* v_toPure_4423_ = _args[3];
lean_object* v_toBind_4424_ = _args[4];
lean_object* v_inst_4425_ = _args[5];
lean_object* v_simpAtom_4426_ = _args[6];
lean_object* v_a_4427_ = _args[7];
lean_object* v___f_4428_ = _args[8];
lean_object* v___f_4429_ = _args[9];
lean_object* v___f_4430_ = _args[10];
lean_object* v___f_4431_ = _args[11];
lean_object* v___f_4432_ = _args[12];
lean_object* v___f_4433_ = _args[13];
lean_object* v___f_4434_ = _args[14];
lean_object* v___f_4435_ = _args[15];
lean_object* v___f_4436_ = _args[16];
lean_object* v___f_4437_ = _args[17];
lean_object* v___f_4438_ = _args[18];
lean_object* v___f_4439_ = _args[19];
lean_object* v___f_4440_ = _args[20];
lean_object* v___f_4441_ = _args[21];
lean_object* v___f_4442_ = _args[22];
lean_object* v___f_4443_ = _args[23];
lean_object* v___f_4444_ = _args[24];
lean_object* v___f_4445_ = _args[25];
lean_object* v___f_4446_ = _args[26];
lean_object* v_____x_4447_ = _args[27];
_start:
{
lean_object* v_res_4448_; 
v_res_4448_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46(v_e_4420_, v_inst_4421_, v_inst_4422_, v_toPure_4423_, v_toBind_4424_, v_inst_4425_, v_simpAtom_4426_, v_a_4427_, v___f_4428_, v___f_4429_, v___f_4430_, v___f_4431_, v___f_4432_, v___f_4433_, v___f_4434_, v___f_4435_, v___f_4436_, v___f_4437_, v___f_4438_, v___f_4439_, v___f_4440_, v___f_4441_, v___f_4442_, v___f_4443_, v___f_4444_, v___f_4445_, v___f_4446_, v_____x_4447_);
lean_dec_ref(v_a_4427_);
return v_res_4448_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(lean_object* v_inst_4449_, lean_object* v_inst_4450_, lean_object* v_inst_4451_, lean_object* v_simpAtom_4452_, lean_object* v_e_4453_, lean_object* v_a_4454_, lean_object* v_a_4455_){
_start:
{
lean_object* v___f_4456_; lean_object* v___f_4457_; lean_object* v___f_4458_; lean_object* v___f_4459_; lean_object* v___x_4460_; lean_object* v___x_4461_; lean_object* v___x_4462_; lean_object* v___x_4463_; lean_object* v___x_4464_; lean_object* v___x_4465_; lean_object* v_toApplicative_4466_; lean_object* v_toBind_4467_; lean_object* v_toPure_4468_; lean_object* v___f_4469_; lean_object* v___f_4470_; lean_object* v___f_4471_; lean_object* v___f_4472_; lean_object* v___f_4473_; lean_object* v___f_4474_; lean_object* v___f_4475_; lean_object* v___f_4476_; lean_object* v___f_4477_; lean_object* v___f_4478_; lean_object* v___f_4479_; lean_object* v___f_4480_; lean_object* v___x_4481_; lean_object* v___x_4482_; lean_object* v___f_4483_; lean_object* v___f_4484_; lean_object* v___x_4485_; lean_object* v___x_4486_; lean_object* v___x_4487_; 
lean_inc_ref_n(v_inst_4449_, 9);
v___f_4456_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4456_, 0, v_inst_4449_);
v___f_4457_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4457_, 0, v_inst_4449_);
v___f_4458_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_4458_, 0, v_inst_4449_);
v___f_4459_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_4459_, 0, v_inst_4449_);
v___x_4460_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_4460_, 0, lean_box(0));
lean_closure_set(v___x_4460_, 1, lean_box(0));
lean_closure_set(v___x_4460_, 2, v_inst_4449_);
v___x_4461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4461_, 0, v___x_4460_);
lean_ctor_set(v___x_4461_, 1, v___f_4456_);
v___x_4462_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_4462_, 0, lean_box(0));
lean_closure_set(v___x_4462_, 1, lean_box(0));
lean_closure_set(v___x_4462_, 2, v_inst_4449_);
v___x_4463_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4463_, 0, v___x_4461_);
lean_ctor_set(v___x_4463_, 1, v___x_4462_);
lean_ctor_set(v___x_4463_, 2, v___f_4457_);
lean_ctor_set(v___x_4463_, 3, v___f_4458_);
lean_ctor_set(v___x_4463_, 4, v___f_4459_);
v___x_4464_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_4464_, 0, lean_box(0));
lean_closure_set(v___x_4464_, 1, lean_box(0));
lean_closure_set(v___x_4464_, 2, v_inst_4449_);
v___x_4465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4465_, 0, v___x_4463_);
lean_ctor_set(v___x_4465_, 1, v___x_4464_);
v_toApplicative_4466_ = lean_ctor_get(v_inst_4449_, 0);
v_toBind_4467_ = lean_ctor_get(v_inst_4449_, 1);
lean_inc_n(v_toBind_4467_, 4);
v_toPure_4468_ = lean_ctor_get(v_toApplicative_4466_, 1);
lean_inc_n(v_toPure_4468_, 3);
lean_inc(v_simpAtom_4452_);
lean_inc(v_inst_4451_);
lean_inc_n(v_inst_4450_, 2);
lean_inc_ref_n(v_e_4453_, 3);
v___f_4469_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__1___boxed), 9, 6);
lean_closure_set(v___f_4469_, 0, v_e_4453_);
lean_closure_set(v___f_4469_, 1, v_inst_4449_);
lean_closure_set(v___f_4469_, 2, v_inst_4450_);
lean_closure_set(v___f_4469_, 3, v_inst_4451_);
lean_closure_set(v___f_4469_, 4, v_simpAtom_4452_);
lean_closure_set(v___f_4469_, 5, v_toBind_4467_);
lean_inc_ref_n(v_a_4454_, 3);
lean_inc_ref(v___f_4469_);
v___f_4470_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_4470_, 0, v___f_4469_);
lean_closure_set(v___f_4470_, 1, v_a_4454_);
v___f_4471_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__10___boxed), 3, 2);
lean_closure_set(v___f_4471_, 0, v_e_4453_);
lean_closure_set(v___f_4471_, 1, v_inst_4449_);
v___f_4472_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__4___boxed), 15, 5);
lean_closure_set(v___f_4472_, 0, v_e_4453_);
lean_closure_set(v___f_4472_, 1, v_inst_4450_);
lean_closure_set(v___f_4472_, 2, v_toPure_4468_);
lean_closure_set(v___f_4472_, 3, v_toBind_4467_);
lean_closure_set(v___f_4472_, 4, v___f_4471_);
v___f_4473_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__0));
v___f_4474_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__1));
v___f_4475_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__2));
v___f_4476_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__3));
v___f_4477_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__4));
v___f_4478_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__5));
v___f_4479_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__6));
v___f_4480_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__7));
v___x_4481_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode));
v___x_4482_ = l_instInhabitedOfMonad___redArg(v___x_4465_, v___x_4481_);
v___f_4483_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4483_, 0, v___x_4482_);
lean_inc_ref_n(v___f_4470_, 7);
v___f_4484_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___boxed), 28, 27);
lean_closure_set(v___f_4484_, 0, v_e_4453_);
lean_closure_set(v___f_4484_, 1, v_inst_4449_);
lean_closure_set(v___f_4484_, 2, v_inst_4450_);
lean_closure_set(v___f_4484_, 3, v_toPure_4468_);
lean_closure_set(v___f_4484_, 4, v_toBind_4467_);
lean_closure_set(v___f_4484_, 5, v_inst_4451_);
lean_closure_set(v___f_4484_, 6, v_simpAtom_4452_);
lean_closure_set(v___f_4484_, 7, v_a_4454_);
lean_closure_set(v___f_4484_, 8, v___f_4483_);
lean_closure_set(v___f_4484_, 9, v___f_4472_);
lean_closure_set(v___f_4484_, 10, v___f_4470_);
lean_closure_set(v___f_4484_, 11, v___f_4469_);
lean_closure_set(v___f_4484_, 12, v___f_4470_);
lean_closure_set(v___f_4484_, 13, v___f_4480_);
lean_closure_set(v___f_4484_, 14, v___f_4479_);
lean_closure_set(v___f_4484_, 15, v___f_4470_);
lean_closure_set(v___f_4484_, 16, v___f_4478_);
lean_closure_set(v___f_4484_, 17, v___f_4477_);
lean_closure_set(v___f_4484_, 18, v___f_4470_);
lean_closure_set(v___f_4484_, 19, v___f_4470_);
lean_closure_set(v___f_4484_, 20, v___f_4476_);
lean_closure_set(v___f_4484_, 21, v___f_4475_);
lean_closure_set(v___f_4484_, 22, v___f_4470_);
lean_closure_set(v___f_4484_, 23, v___f_4474_);
lean_closure_set(v___f_4484_, 24, v___f_4473_);
lean_closure_set(v___f_4484_, 25, v___f_4470_);
lean_closure_set(v___f_4484_, 26, v___f_4470_);
v___x_4485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4485_, 0, v_a_4454_);
lean_ctor_set(v___x_4485_, 1, v_a_4455_);
v___x_4486_ = lean_apply_2(v_toPure_4468_, lean_box(0), v___x_4485_);
v___x_4487_ = lean_apply_4(v_toBind_4467_, lean_box(0), lean_box(0), v___x_4486_, v___f_4484_);
return v___x_4487_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__33(lean_object* v___f_4488_, lean_object* v_fn_4489_, lean_object* v_fn_4490_, lean_object* v_arg_4491_, lean_object* v_arg_4492_, lean_object* v___y_4493_, lean_object* v_inst_4494_, lean_object* v_inst_4495_, lean_object* v_inst_4496_, lean_object* v_toBind_4497_, lean_object* v_toPure_4498_, lean_object* v___x_4499_, lean_object* v_mk_4500_, lean_object* v_op_4501_, lean_object* v_e_4502_, lean_object* v_fn_4503_, lean_object* v_simpAtom_4504_, lean_object* v_____x_4505_){
_start:
{
lean_object* v_fst_4506_; lean_object* v_snd_4507_; lean_object* v___f_4508_; lean_object* v___x_4509_; lean_object* v___x_4510_; 
v_fst_4506_ = lean_ctor_get(v_____x_4505_, 0);
lean_inc(v_fst_4506_);
v_snd_4507_ = lean_ctor_get(v_____x_4505_, 1);
lean_inc(v_snd_4507_);
lean_dec_ref(v_____x_4505_);
lean_inc(v_toBind_4497_);
lean_inc(v_inst_4496_);
lean_inc(v_inst_4495_);
lean_inc_ref(v_inst_4494_);
lean_inc_ref(v___y_4493_);
lean_inc_ref(v_arg_4492_);
v___f_4508_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__32___boxed), 18, 17);
lean_closure_set(v___f_4508_, 0, v___f_4488_);
lean_closure_set(v___f_4508_, 1, v_fn_4489_);
lean_closure_set(v___f_4508_, 2, v_fn_4490_);
lean_closure_set(v___f_4508_, 3, v_arg_4491_);
lean_closure_set(v___f_4508_, 4, v_arg_4492_);
lean_closure_set(v___f_4508_, 5, v___y_4493_);
lean_closure_set(v___f_4508_, 6, v_inst_4494_);
lean_closure_set(v___f_4508_, 7, v_inst_4495_);
lean_closure_set(v___f_4508_, 8, v_inst_4496_);
lean_closure_set(v___f_4508_, 9, v_toBind_4497_);
lean_closure_set(v___f_4508_, 10, v_fst_4506_);
lean_closure_set(v___f_4508_, 11, v_toPure_4498_);
lean_closure_set(v___f_4508_, 12, v___x_4499_);
lean_closure_set(v___f_4508_, 13, v_mk_4500_);
lean_closure_set(v___f_4508_, 14, v_op_4501_);
lean_closure_set(v___f_4508_, 15, v_e_4502_);
lean_closure_set(v___f_4508_, 16, v_fn_4503_);
v___x_4509_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4494_, v_inst_4495_, v_inst_4496_, v_simpAtom_4504_, v_arg_4492_, v___y_4493_, v_snd_4507_);
v___x_4510_ = lean_apply_4(v_toBind_4497_, lean_box(0), lean_box(0), v___x_4509_, v___f_4508_);
return v___x_4510_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___boxed(lean_object* v_inst_4511_, lean_object* v_inst_4512_, lean_object* v_inst_4513_, lean_object* v_simpAtom_4514_, lean_object* v_e_4515_, lean_object* v_a_4516_, lean_object* v_a_4517_){
_start:
{
lean_object* v_res_4518_; 
v_res_4518_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4511_, v_inst_4512_, v_inst_4513_, v_simpAtom_4514_, v_e_4515_, v_a_4516_, v_a_4517_);
lean_dec_ref(v_a_4516_);
return v_res_4518_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit(lean_object* v_m_4519_, lean_object* v_inst_4520_, lean_object* v_inst_4521_, lean_object* v_inst_4522_, lean_object* v_simpAtom_4523_, lean_object* v_e_4524_, lean_object* v_a_4525_, lean_object* v_a_4526_){
_start:
{
lean_object* v___x_4527_; 
v___x_4527_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4520_, v_inst_4521_, v_inst_4522_, v_simpAtom_4523_, v_e_4524_, v_a_4525_, v_a_4526_);
return v___x_4527_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___boxed(lean_object* v_m_4528_, lean_object* v_inst_4529_, lean_object* v_inst_4530_, lean_object* v_inst_4531_, lean_object* v_simpAtom_4532_, lean_object* v_e_4533_, lean_object* v_a_4534_, lean_object* v_a_4535_){
_start:
{
lean_object* v_res_4536_; 
v_res_4536_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit(v_m_4528_, v_inst_4529_, v_inst_4530_, v_inst_4531_, v_simpAtom_4532_, v_e_4533_, v_a_4534_, v_a_4535_);
lean_dec_ref(v_a_4534_);
return v_res_4536_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__0(lean_object* v___y_4537_, lean_object* v___y_4538_, lean_object* v___y_4539_, lean_object* v___y_4540_){
_start:
{
lean_object* v___x_4542_; lean_object* v___x_4543_; 
v___x_4542_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4539_);
v___x_4543_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4543_, 0, v___x_4542_);
return v___x_4543_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__0___boxed(lean_object* v___y_4544_, lean_object* v___y_4545_, lean_object* v___y_4546_, lean_object* v___y_4547_, lean_object* v___y_4548_){
_start:
{
lean_object* v_res_4549_; 
v_res_4549_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__0(v___y_4544_, v___y_4545_, v___y_4546_, v___y_4547_);
lean_dec(v___y_4547_);
lean_dec_ref(v___y_4546_);
lean_dec(v___y_4545_);
lean_dec_ref(v___y_4544_);
return v_res_4549_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__1(lean_object* v_toPure_4550_, lean_object* v_____do__lift_4551_){
_start:
{
lean_object* v_fst_4552_; lean_object* v___x_4553_; 
v_fst_4552_ = lean_ctor_get(v_____do__lift_4551_, 0);
lean_inc(v_fst_4552_);
lean_dec_ref(v_____do__lift_4551_);
v___x_4553_ = lean_apply_2(v_toPure_4550_, lean_box(0), v_fst_4552_);
return v___x_4553_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__1(void){
_start:
{
lean_object* v___x_4556_; 
v___x_4556_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_4556_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__2(void){
_start:
{
lean_object* v___x_4557_; lean_object* v___x_4558_; 
v___x_4557_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__1, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__1);
v___x_4558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4558_, 0, v___x_4557_);
return v___x_4558_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2(lean_object* v___x_4559_, lean_object* v_x_4560_, lean_object* v_mod_4561_, lean_object* v_toBind_4562_, lean_object* v___f_4563_, lean_object* v_____do__lift_4564_){
_start:
{
lean_object* v___x_4565_; lean_object* v_maxTerms_4566_; lean_object* v___x_4567_; lean_object* v___x_4568_; lean_object* v___x_4569_; lean_object* v___x_4570_; lean_object* v___x_4571_; lean_object* v___x_4572_; 
v___x_4565_ = l_Lean_Meta_Sym_Arith_sym_arith_maxTerms;
v_maxTerms_4566_ = l_Lean_Option_get___redArg(v___x_4559_, v_____do__lift_4564_, v___x_4565_);
v___x_4567_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__0));
v___x_4568_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__2, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__2);
v___x_4569_ = lean_box(0);
v___x_4570_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4570_, 0, v___x_4567_);
lean_ctor_set(v___x_4570_, 1, v___x_4568_);
lean_ctor_set(v___x_4570_, 2, v___x_4569_);
lean_ctor_set(v___x_4570_, 3, v_maxTerms_4566_);
v___x_4571_ = lean_apply_2(v_x_4560_, v_mod_4561_, v___x_4570_);
v___x_4572_ = lean_apply_4(v_toBind_4562_, lean_box(0), lean_box(0), v___x_4571_, v___f_4563_);
return v___x_4572_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___boxed(lean_object* v___x_4573_, lean_object* v_x_4574_, lean_object* v_mod_4575_, lean_object* v_toBind_4576_, lean_object* v___f_4577_, lean_object* v_____do__lift_4578_){
_start:
{
lean_object* v_res_4579_; 
v_res_4579_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2(v___x_4573_, v_x_4574_, v_mod_4575_, v_toBind_4576_, v___f_4577_, v_____do__lift_4578_);
lean_dec_ref(v_____do__lift_4578_);
return v_res_4579_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg(lean_object* v_inst_4581_, lean_object* v_inst_4582_, lean_object* v_mod_4583_, lean_object* v_x_4584_){
_start:
{
lean_object* v___x_4585_; lean_object* v_toApplicative_4586_; lean_object* v_toBind_4587_; lean_object* v_toPure_4588_; lean_object* v___f_4589_; lean_object* v___x_4590_; lean_object* v___f_4591_; lean_object* v___f_4592_; lean_object* v___x_4593_; 
v___x_4585_ = l_Lean_KVMap_instValueNat;
v_toApplicative_4586_ = lean_ctor_get(v_inst_4581_, 0);
lean_inc_ref(v_toApplicative_4586_);
v_toBind_4587_ = lean_ctor_get(v_inst_4581_, 1);
lean_inc_n(v_toBind_4587_, 2);
lean_dec_ref(v_inst_4581_);
v_toPure_4588_ = lean_ctor_get(v_toApplicative_4586_, 1);
lean_inc(v_toPure_4588_);
lean_dec_ref(v_toApplicative_4586_);
v___f_4589_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___closed__0));
v___x_4590_ = lean_apply_2(v_inst_4582_, lean_box(0), v___f_4589_);
v___f_4591_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4591_, 0, v_toPure_4588_);
v___f_4592_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___boxed), 6, 5);
lean_closure_set(v___f_4592_, 0, v___x_4585_);
lean_closure_set(v___f_4592_, 1, v_x_4584_);
lean_closure_set(v___f_4592_, 2, v_mod_4583_);
lean_closure_set(v___f_4592_, 3, v_toBind_4587_);
lean_closure_set(v___f_4592_, 4, v___f_4591_);
v___x_4593_ = lean_apply_4(v_toBind_4587_, lean_box(0), lean_box(0), v___x_4590_, v___f_4592_);
return v___x_4593_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit(lean_object* v_m_4594_, lean_object* v_00_u03b1_4595_, lean_object* v_inst_4596_, lean_object* v_inst_4597_, lean_object* v_mod_4598_, lean_object* v_x_4599_){
_start:
{
lean_object* v___x_4600_; 
v___x_4600_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg(v_inst_4596_, v_inst_4597_, v_mod_4598_, v_x_4599_);
return v___x_4600_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f(lean_object* v_e_4601_, lean_object* v_a_4602_, lean_object* v_a_4603_, lean_object* v_a_4604_, lean_object* v_a_4605_, lean_object* v_a_4606_, lean_object* v_a_4607_){
_start:
{
lean_object* v___x_4612_; lean_object* v_val_4614_; lean_object* v___y_4615_; lean_object* v___y_4616_; lean_object* v___y_4617_; lean_object* v___y_4618_; lean_object* v___y_4619_; lean_object* v___y_4620_; lean_object* v_00_u03b1_4667_; lean_object* v_00_u03b2_4668_; lean_object* v_00_u03b3_4669_; lean_object* v___y_4670_; lean_object* v___y_4671_; lean_object* v___y_4672_; lean_object* v___y_4673_; lean_object* v___y_4674_; lean_object* v___y_4675_; lean_object* v___x_4678_; 
v___x_4612_ = l_Lean_Meta_Sym_Arith_instInhabitedModule_default;
v___x_4678_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_4601_, v_a_4605_);
if (lean_ptr_tag(v___x_4678_) == 0)
{
lean_object* v_a_4679_; lean_object* v___x_4680_; uint8_t v___x_4681_; 
v_a_4679_ = lean_ctor_get(v___x_4678_, 0);
lean_inc(v_a_4679_);
lean_dec_ref_known(v___x_4678_, 1);
v___x_4680_ = l_Lean_Expr_cleanupAnnotations(v_a_4679_);
lean_dec(v_a_4679_);
v___x_4681_ = l_Lean_Expr_isApp(v___x_4680_);
if (v___x_4681_ == 0)
{
lean_dec_ref(v___x_4680_);
goto v___jp_4609_;
}
else
{
lean_object* v___x_4682_; uint8_t v___x_4683_; 
v___x_4682_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4680_);
lean_dec_ref(v___x_4680_);
v___x_4683_ = l_Lean_Expr_isApp(v___x_4682_);
if (v___x_4683_ == 0)
{
lean_dec_ref(v___x_4682_);
goto v___jp_4609_;
}
else
{
lean_object* v___x_4684_; uint8_t v___x_4685_; 
v___x_4684_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4682_);
lean_dec_ref(v___x_4682_);
v___x_4685_ = l_Lean_Expr_isApp(v___x_4684_);
if (v___x_4685_ == 0)
{
lean_dec_ref(v___x_4684_);
goto v___jp_4609_;
}
else
{
lean_object* v___x_4686_; lean_object* v___x_4687_; uint8_t v___x_4688_; 
v___x_4686_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4684_);
v___x_4687_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_4688_ = l_Lean_Expr_isConstOf(v___x_4686_, v___x_4687_);
if (v___x_4688_ == 0)
{
uint8_t v___x_4689_; 
lean_dec_ref(v___x_4684_);
v___x_4689_ = l_Lean_Expr_isApp(v___x_4686_);
if (v___x_4689_ == 0)
{
lean_dec_ref(v___x_4686_);
goto v___jp_4609_;
}
else
{
lean_object* v___x_4690_; uint8_t v___x_4691_; 
v___x_4690_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4686_);
v___x_4691_ = l_Lean_Expr_isApp(v___x_4690_);
if (v___x_4691_ == 0)
{
lean_dec_ref(v___x_4690_);
lean_dec_ref(v___x_4686_);
goto v___jp_4609_;
}
else
{
lean_object* v___x_4692_; uint8_t v___x_4693_; 
v___x_4692_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4690_);
v___x_4693_ = l_Lean_Expr_isApp(v___x_4692_);
if (v___x_4693_ == 0)
{
lean_dec_ref(v___x_4692_);
lean_dec_ref(v___x_4690_);
lean_dec_ref(v___x_4686_);
goto v___jp_4609_;
}
else
{
lean_object* v_arg_4694_; lean_object* v_arg_4695_; lean_object* v_arg_4700_; lean_object* v___x_4701_; lean_object* v___x_4702_; uint8_t v___x_4703_; 
v_arg_4694_ = lean_ctor_get(v___x_4686_, 1);
lean_inc_ref(v_arg_4694_);
lean_dec_ref(v___x_4686_);
v_arg_4695_ = lean_ctor_get(v___x_4690_, 1);
lean_inc_ref(v_arg_4695_);
lean_dec_ref(v___x_4690_);
v_arg_4700_ = lean_ctor_get(v___x_4692_, 1);
lean_inc_ref(v_arg_4700_);
v___x_4701_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4692_);
lean_dec_ref(v___x_4692_);
v___x_4702_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6));
v___x_4703_ = l_Lean_Expr_isConstOf(v___x_4701_, v___x_4702_);
if (v___x_4703_ == 0)
{
lean_object* v___x_4704_; uint8_t v___x_4705_; 
v___x_4704_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6));
v___x_4705_ = l_Lean_Expr_isConstOf(v___x_4701_, v___x_4704_);
if (v___x_4705_ == 0)
{
lean_object* v___x_4706_; uint8_t v___x_4707_; 
v___x_4706_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31));
v___x_4707_ = l_Lean_Expr_isConstOf(v___x_4701_, v___x_4706_);
lean_dec_ref(v___x_4701_);
if (v___x_4707_ == 0)
{
lean_dec_ref(v_arg_4700_);
lean_dec_ref(v_arg_4695_);
lean_dec_ref(v_arg_4694_);
goto v___jp_4609_;
}
else
{
v_00_u03b1_4667_ = v_arg_4700_;
v_00_u03b2_4668_ = v_arg_4695_;
v_00_u03b3_4669_ = v_arg_4694_;
v___y_4670_ = v_a_4602_;
v___y_4671_ = v_a_4603_;
v___y_4672_ = v_a_4604_;
v___y_4673_ = v_a_4605_;
v___y_4674_ = v_a_4606_;
v___y_4675_ = v_a_4607_;
goto v___jp_4666_;
}
}
else
{
lean_dec_ref(v___x_4701_);
v_00_u03b1_4667_ = v_arg_4700_;
v_00_u03b2_4668_ = v_arg_4695_;
v_00_u03b3_4669_ = v_arg_4694_;
v___y_4670_ = v_a_4602_;
v___y_4671_ = v_a_4603_;
v___y_4672_ = v_a_4604_;
v___y_4673_ = v_a_4605_;
v___y_4674_ = v_a_4606_;
v___y_4675_ = v_a_4607_;
goto v___jp_4666_;
}
}
else
{
lean_object* v___x_4708_; uint8_t v___x_4709_; 
lean_dec_ref(v___x_4701_);
v___x_4708_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_4709_ = l_Lean_Expr_isConstOf(v_arg_4700_, v___x_4708_);
if (v___x_4709_ == 0)
{
lean_object* v___x_4710_; uint8_t v___x_4711_; 
v___x_4710_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5));
v___x_4711_ = l_Lean_Expr_isConstOf(v_arg_4700_, v___x_4710_);
lean_dec_ref(v_arg_4700_);
if (v___x_4711_ == 0)
{
lean_dec_ref(v_arg_4695_);
lean_dec_ref(v_arg_4694_);
goto v___jp_4609_;
}
else
{
goto v___jp_4696_;
}
}
else
{
lean_dec_ref(v_arg_4700_);
goto v___jp_4696_;
}
}
v___jp_4696_:
{
size_t v___x_4697_; size_t v___x_4698_; uint8_t v___x_4699_; 
v___x_4697_ = lean_ptr_addr(v_arg_4695_);
v___x_4698_ = lean_ptr_addr(v_arg_4694_);
lean_dec_ref(v_arg_4694_);
v___x_4699_ = lean_usize_dec_eq(v___x_4697_, v___x_4698_);
if (v___x_4699_ == 0)
{
lean_dec_ref(v_arg_4695_);
goto v___jp_4609_;
}
else
{
v_val_4614_ = v_arg_4695_;
v___y_4615_ = v_a_4602_;
v___y_4616_ = v_a_4603_;
v___y_4617_ = v_a_4604_;
v___y_4618_ = v_a_4605_;
v___y_4619_ = v_a_4606_;
v___y_4620_ = v_a_4607_;
goto v___jp_4613_;
}
}
}
}
}
}
else
{
lean_object* v_arg_4712_; 
lean_dec_ref(v___x_4686_);
v_arg_4712_ = lean_ctor_get(v___x_4684_, 1);
lean_inc_ref(v_arg_4712_);
lean_dec_ref(v___x_4684_);
v_val_4614_ = v_arg_4712_;
v___y_4615_ = v_a_4602_;
v___y_4616_ = v_a_4603_;
v___y_4617_ = v_a_4604_;
v___y_4618_ = v_a_4605_;
v___y_4619_ = v_a_4606_;
v___y_4620_ = v_a_4607_;
goto v___jp_4613_;
}
}
}
}
}
else
{
lean_object* v_a_4713_; lean_object* v___x_4715_; uint8_t v_isShared_4716_; uint8_t v_isSharedCheck_4720_; 
v_a_4713_ = lean_ctor_get(v___x_4678_, 0);
v_isSharedCheck_4720_ = !lean_is_exclusive(v___x_4678_);
if (v_isSharedCheck_4720_ == 0)
{
v___x_4715_ = v___x_4678_;
v_isShared_4716_ = v_isSharedCheck_4720_;
goto v_resetjp_4714_;
}
else
{
lean_inc(v_a_4713_);
lean_dec(v___x_4678_);
v___x_4715_ = lean_box(0);
v_isShared_4716_ = v_isSharedCheck_4720_;
goto v_resetjp_4714_;
}
v_resetjp_4714_:
{
lean_object* v___x_4718_; 
if (v_isShared_4716_ == 0)
{
v___x_4718_ = v___x_4715_;
goto v_reusejp_4717_;
}
else
{
lean_object* v_reuseFailAlloc_4719_; 
v_reuseFailAlloc_4719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4719_, 0, v_a_4713_);
v___x_4718_ = v_reuseFailAlloc_4719_;
goto v_reusejp_4717_;
}
v_reusejp_4717_:
{
return v___x_4718_;
}
}
}
v___jp_4609_:
{
lean_object* v___x_4610_; lean_object* v___x_4611_; 
v___x_4610_ = lean_box(0);
v___x_4611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4611_, 0, v___x_4610_);
return v___x_4611_;
}
v___jp_4613_:
{
lean_object* v___x_4621_; 
v___x_4621_ = l_Lean_Meta_Sym_Arith_classifyModule_x3f(v_val_4614_, v___y_4615_, v___y_4616_, v___y_4617_, v___y_4618_, v___y_4619_, v___y_4620_);
if (lean_ptr_tag(v___x_4621_) == 0)
{
lean_object* v_a_4622_; lean_object* v___x_4624_; uint8_t v_isShared_4625_; uint8_t v_isSharedCheck_4657_; 
v_a_4622_ = lean_ctor_get(v___x_4621_, 0);
v_isSharedCheck_4657_ = !lean_is_exclusive(v___x_4621_);
if (v_isSharedCheck_4657_ == 0)
{
v___x_4624_ = v___x_4621_;
v_isShared_4625_ = v_isSharedCheck_4657_;
goto v_resetjp_4623_;
}
else
{
lean_inc(v_a_4622_);
lean_dec(v___x_4621_);
v___x_4624_ = lean_box(0);
v_isShared_4625_ = v_isSharedCheck_4657_;
goto v_resetjp_4623_;
}
v_resetjp_4623_:
{
if (lean_obj_tag(v_a_4622_) == 1)
{
lean_object* v_val_4626_; lean_object* v___x_4628_; uint8_t v_isShared_4629_; uint8_t v_isSharedCheck_4652_; 
lean_del_object(v___x_4624_);
v_val_4626_ = lean_ctor_get(v_a_4622_, 0);
v_isSharedCheck_4652_ = !lean_is_exclusive(v_a_4622_);
if (v_isSharedCheck_4652_ == 0)
{
v___x_4628_ = v_a_4622_;
v_isShared_4629_ = v_isSharedCheck_4652_;
goto v_resetjp_4627_;
}
else
{
lean_inc(v_val_4626_);
lean_dec(v_a_4622_);
v___x_4628_ = lean_box(0);
v_isShared_4629_ = v_isSharedCheck_4652_;
goto v_resetjp_4627_;
}
v_resetjp_4627_:
{
lean_object* v___x_4630_; 
v___x_4630_ = l_Lean_Meta_Sym_Arith_getArithState___redArg(v___y_4616_, v___y_4619_);
if (lean_ptr_tag(v___x_4630_) == 0)
{
lean_object* v_a_4631_; lean_object* v___x_4633_; uint8_t v_isShared_4634_; uint8_t v_isSharedCheck_4643_; 
v_a_4631_ = lean_ctor_get(v___x_4630_, 0);
v_isSharedCheck_4643_ = !lean_is_exclusive(v___x_4630_);
if (v_isSharedCheck_4643_ == 0)
{
v___x_4633_ = v___x_4630_;
v_isShared_4634_ = v_isSharedCheck_4643_;
goto v_resetjp_4632_;
}
else
{
lean_inc(v_a_4631_);
lean_dec(v___x_4630_);
v___x_4633_ = lean_box(0);
v_isShared_4634_ = v_isSharedCheck_4643_;
goto v_resetjp_4632_;
}
v_resetjp_4632_:
{
lean_object* v_modules_4635_; lean_object* v___x_4636_; lean_object* v___x_4638_; 
v_modules_4635_ = lean_ctor_get(v_a_4631_, 8);
lean_inc_ref(v_modules_4635_);
lean_dec(v_a_4631_);
v___x_4636_ = lean_array_get(v___x_4612_, v_modules_4635_, v_val_4626_);
lean_dec(v_val_4626_);
lean_dec_ref(v_modules_4635_);
if (v_isShared_4629_ == 0)
{
lean_ctor_set(v___x_4628_, 0, v___x_4636_);
v___x_4638_ = v___x_4628_;
goto v_reusejp_4637_;
}
else
{
lean_object* v_reuseFailAlloc_4642_; 
v_reuseFailAlloc_4642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4642_, 0, v___x_4636_);
v___x_4638_ = v_reuseFailAlloc_4642_;
goto v_reusejp_4637_;
}
v_reusejp_4637_:
{
lean_object* v___x_4640_; 
if (v_isShared_4634_ == 0)
{
lean_ctor_set(v___x_4633_, 0, v___x_4638_);
v___x_4640_ = v___x_4633_;
goto v_reusejp_4639_;
}
else
{
lean_object* v_reuseFailAlloc_4641_; 
v_reuseFailAlloc_4641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4641_, 0, v___x_4638_);
v___x_4640_ = v_reuseFailAlloc_4641_;
goto v_reusejp_4639_;
}
v_reusejp_4639_:
{
return v___x_4640_;
}
}
}
}
else
{
lean_object* v_a_4644_; lean_object* v___x_4646_; uint8_t v_isShared_4647_; uint8_t v_isSharedCheck_4651_; 
lean_del_object(v___x_4628_);
lean_dec(v_val_4626_);
v_a_4644_ = lean_ctor_get(v___x_4630_, 0);
v_isSharedCheck_4651_ = !lean_is_exclusive(v___x_4630_);
if (v_isSharedCheck_4651_ == 0)
{
v___x_4646_ = v___x_4630_;
v_isShared_4647_ = v_isSharedCheck_4651_;
goto v_resetjp_4645_;
}
else
{
lean_inc(v_a_4644_);
lean_dec(v___x_4630_);
v___x_4646_ = lean_box(0);
v_isShared_4647_ = v_isSharedCheck_4651_;
goto v_resetjp_4645_;
}
v_resetjp_4645_:
{
lean_object* v___x_4649_; 
if (v_isShared_4647_ == 0)
{
v___x_4649_ = v___x_4646_;
goto v_reusejp_4648_;
}
else
{
lean_object* v_reuseFailAlloc_4650_; 
v_reuseFailAlloc_4650_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4650_, 0, v_a_4644_);
v___x_4649_ = v_reuseFailAlloc_4650_;
goto v_reusejp_4648_;
}
v_reusejp_4648_:
{
return v___x_4649_;
}
}
}
}
}
else
{
lean_object* v___x_4653_; lean_object* v___x_4655_; 
lean_dec(v_a_4622_);
v___x_4653_ = lean_box(0);
if (v_isShared_4625_ == 0)
{
lean_ctor_set(v___x_4624_, 0, v___x_4653_);
v___x_4655_ = v___x_4624_;
goto v_reusejp_4654_;
}
else
{
lean_object* v_reuseFailAlloc_4656_; 
v_reuseFailAlloc_4656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4656_, 0, v___x_4653_);
v___x_4655_ = v_reuseFailAlloc_4656_;
goto v_reusejp_4654_;
}
v_reusejp_4654_:
{
return v___x_4655_;
}
}
}
}
else
{
lean_object* v_a_4658_; lean_object* v___x_4660_; uint8_t v_isShared_4661_; uint8_t v_isSharedCheck_4665_; 
v_a_4658_ = lean_ctor_get(v___x_4621_, 0);
v_isSharedCheck_4665_ = !lean_is_exclusive(v___x_4621_);
if (v_isSharedCheck_4665_ == 0)
{
v___x_4660_ = v___x_4621_;
v_isShared_4661_ = v_isSharedCheck_4665_;
goto v_resetjp_4659_;
}
else
{
lean_inc(v_a_4658_);
lean_dec(v___x_4621_);
v___x_4660_ = lean_box(0);
v_isShared_4661_ = v_isSharedCheck_4665_;
goto v_resetjp_4659_;
}
v_resetjp_4659_:
{
lean_object* v___x_4663_; 
if (v_isShared_4661_ == 0)
{
v___x_4663_ = v___x_4660_;
goto v_reusejp_4662_;
}
else
{
lean_object* v_reuseFailAlloc_4664_; 
v_reuseFailAlloc_4664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4664_, 0, v_a_4658_);
v___x_4663_ = v_reuseFailAlloc_4664_;
goto v_reusejp_4662_;
}
v_reusejp_4662_:
{
return v___x_4663_;
}
}
}
}
v___jp_4666_:
{
lean_object* v___x_4676_; 
v___x_4676_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_00_u03b1_4667_, v_00_u03b2_4668_, v_00_u03b3_4669_);
lean_dec_ref(v_00_u03b3_4669_);
lean_dec_ref(v_00_u03b2_4668_);
if (lean_obj_tag(v___x_4676_) == 1)
{
lean_object* v_val_4677_; 
v_val_4677_ = lean_ctor_get(v___x_4676_, 0);
lean_inc(v_val_4677_);
lean_dec_ref_known(v___x_4676_, 1);
v_val_4614_ = v_val_4677_;
v___y_4615_ = v___y_4670_;
v___y_4616_ = v___y_4671_;
v___y_4617_ = v___y_4672_;
v___y_4618_ = v___y_4673_;
v___y_4619_ = v___y_4674_;
v___y_4620_ = v___y_4675_;
goto v___jp_4613_;
}
else
{
lean_dec(v___x_4676_);
goto v___jp_4609_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f___boxed(lean_object* v_e_4721_, lean_object* v_a_4722_, lean_object* v_a_4723_, lean_object* v_a_4724_, lean_object* v_a_4725_, lean_object* v_a_4726_, lean_object* v_a_4727_, lean_object* v_a_4728_){
_start:
{
lean_object* v_res_4729_; 
v_res_4729_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f(v_e_4721_, v_a_4722_, v_a_4723_, v_a_4724_, v_a_4725_, v_a_4726_, v_a_4727_);
lean_dec(v_a_4727_);
lean_dec_ref(v_a_4726_);
lean_dec(v_a_4725_);
lean_dec_ref(v_a_4724_);
lean_dec(v_a_4723_);
lean_dec_ref(v_a_4722_);
return v_res_4729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__0(lean_object* v_inst_4730_, lean_object* v_inst_4731_, lean_object* v_inst_4732_, lean_object* v_e_4733_, lean_object* v_n_4734_, lean_object* v___y_4735_, lean_object* v___y_4736_){
_start:
{
lean_object* v___x_4737_; 
v___x_4737_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_4730_, v_inst_4731_, v_inst_4732_, v_e_4733_, v_n_4734_, v___y_4735_, v___y_4736_);
return v___x_4737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__0___boxed(lean_object* v_inst_4738_, lean_object* v_inst_4739_, lean_object* v_inst_4740_, lean_object* v_e_4741_, lean_object* v_n_4742_, lean_object* v___y_4743_, lean_object* v___y_4744_){
_start:
{
lean_object* v_res_4745_; 
v_res_4745_ = l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__0(v_inst_4738_, v_inst_4739_, v_inst_4740_, v_e_4741_, v_n_4742_, v___y_4743_, v___y_4744_);
lean_dec_ref(v___y_4743_);
return v_res_4745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__1(lean_object* v_inst_4746_, lean_object* v_inst_4747_, lean_object* v_inst_4748_, lean_object* v_simpAtom_4749_, lean_object* v_e_4750_, lean_object* v___x_4751_, lean_object* v___f_4752_, lean_object* v_toPure_4753_, lean_object* v_____x_4754_){
_start:
{
if (lean_obj_tag(v_____x_4754_) == 1)
{
lean_object* v_val_4755_; lean_object* v___x_4756_; lean_object* v___x_4757_; lean_object* v___x_4758_; 
lean_dec(v_toPure_4753_);
v_val_4755_ = lean_ctor_get(v_____x_4754_, 0);
lean_inc(v_val_4755_);
lean_dec_ref_known(v_____x_4754_, 1);
lean_inc(v_inst_4748_);
lean_inc_ref(v_inst_4746_);
v___x_4756_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___boxed), 8, 6);
lean_closure_set(v___x_4756_, 0, lean_box(0));
lean_closure_set(v___x_4756_, 1, v_inst_4746_);
lean_closure_set(v___x_4756_, 2, v_inst_4747_);
lean_closure_set(v___x_4756_, 3, v_inst_4748_);
lean_closure_set(v___x_4756_, 4, v_simpAtom_4749_);
lean_closure_set(v___x_4756_, 5, v_e_4750_);
v___x_4757_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_4757_, 0, lean_box(0));
lean_closure_set(v___x_4757_, 1, lean_box(0));
lean_closure_set(v___x_4757_, 2, v___x_4751_);
lean_closure_set(v___x_4757_, 3, lean_box(0));
lean_closure_set(v___x_4757_, 4, lean_box(0));
lean_closure_set(v___x_4757_, 5, v___x_4756_);
lean_closure_set(v___x_4757_, 6, v___f_4752_);
v___x_4758_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg(v_inst_4746_, v_inst_4748_, v_val_4755_, v___x_4757_);
return v___x_4758_;
}
else
{
lean_object* v___x_4759_; lean_object* v___x_4760_; 
lean_dec(v_____x_4754_);
lean_dec(v___f_4752_);
lean_dec_ref(v___x_4751_);
lean_dec_ref(v_e_4750_);
lean_dec(v_simpAtom_4749_);
lean_dec(v_inst_4748_);
lean_dec(v_inst_4747_);
lean_dec_ref(v_inst_4746_);
v___x_4759_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__0));
v___x_4760_ = lean_apply_2(v_toPure_4753_, lean_box(0), v___x_4759_);
return v___x_4760_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg(lean_object* v_inst_4761_, lean_object* v_inst_4762_, lean_object* v_inst_4763_, lean_object* v_e_4764_, lean_object* v_simpAtom_4765_){
_start:
{
lean_object* v_toApplicative_4766_; lean_object* v_toBind_4767_; lean_object* v___f_4768_; lean_object* v___f_4769_; lean_object* v___f_4770_; lean_object* v___f_4771_; lean_object* v___x_4772_; lean_object* v___x_4773_; lean_object* v___x_4774_; lean_object* v___x_4775_; lean_object* v___x_4776_; lean_object* v___x_4777_; lean_object* v_toPure_4778_; lean_object* v___f_4779_; lean_object* v___x_4780_; lean_object* v___x_4781_; lean_object* v___f_4782_; lean_object* v___x_4783_; 
v_toApplicative_4766_ = lean_ctor_get(v_inst_4761_, 0);
v_toBind_4767_ = lean_ctor_get(v_inst_4761_, 1);
lean_inc(v_toBind_4767_);
lean_inc_ref_n(v_inst_4761_, 8);
v___f_4768_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4768_, 0, v_inst_4761_);
v___f_4769_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4769_, 0, v_inst_4761_);
v___f_4770_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_4770_, 0, v_inst_4761_);
v___f_4771_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_4771_, 0, v_inst_4761_);
v___x_4772_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_4772_, 0, lean_box(0));
lean_closure_set(v___x_4772_, 1, lean_box(0));
lean_closure_set(v___x_4772_, 2, v_inst_4761_);
v___x_4773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4773_, 0, v___x_4772_);
lean_ctor_set(v___x_4773_, 1, v___f_4768_);
v___x_4774_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_4774_, 0, lean_box(0));
lean_closure_set(v___x_4774_, 1, lean_box(0));
lean_closure_set(v___x_4774_, 2, v_inst_4761_);
v___x_4775_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4775_, 0, v___x_4773_);
lean_ctor_set(v___x_4775_, 1, v___x_4774_);
lean_ctor_set(v___x_4775_, 2, v___f_4769_);
lean_ctor_set(v___x_4775_, 3, v___f_4770_);
lean_ctor_set(v___x_4775_, 4, v___f_4771_);
v___x_4776_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_4776_, 0, lean_box(0));
lean_closure_set(v___x_4776_, 1, lean_box(0));
lean_closure_set(v___x_4776_, 2, v_inst_4761_);
v___x_4777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4777_, 0, v___x_4775_);
lean_ctor_set(v___x_4777_, 1, v___x_4776_);
v_toPure_4778_ = lean_ctor_get(v_toApplicative_4766_, 1);
lean_inc(v_toPure_4778_);
lean_inc_ref_n(v_e_4764_, 2);
lean_inc(v_inst_4763_);
lean_inc_n(v_inst_4762_, 2);
v___f_4779_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__0___boxed), 7, 4);
lean_closure_set(v___f_4779_, 0, v_inst_4761_);
lean_closure_set(v___f_4779_, 1, v_inst_4762_);
lean_closure_set(v___f_4779_, 2, v_inst_4763_);
lean_closure_set(v___f_4779_, 3, v_e_4764_);
v___x_4780_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f___boxed), 8, 1);
lean_closure_set(v___x_4780_, 0, v_e_4764_);
v___x_4781_ = lean_apply_2(v_inst_4762_, lean_box(0), v___x_4780_);
v___f_4782_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__1), 9, 8);
lean_closure_set(v___f_4782_, 0, v_inst_4761_);
lean_closure_set(v___f_4782_, 1, v_inst_4762_);
lean_closure_set(v___f_4782_, 2, v_inst_4763_);
lean_closure_set(v___f_4782_, 3, v_simpAtom_4765_);
lean_closure_set(v___f_4782_, 4, v_e_4764_);
lean_closure_set(v___f_4782_, 5, v___x_4777_);
lean_closure_set(v___f_4782_, 6, v___f_4779_);
lean_closure_set(v___f_4782_, 7, v_toPure_4778_);
v___x_4783_ = lean_apply_4(v_toBind_4767_, lean_box(0), lean_box(0), v___x_4781_, v___f_4782_);
return v___x_4783_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f(lean_object* v_m_4784_, lean_object* v_inst_4785_, lean_object* v_inst_4786_, lean_object* v_inst_4787_, lean_object* v_e_4788_, lean_object* v_simpAtom_4789_){
_start:
{
lean_object* v___x_4790_; 
v___x_4790_ = l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg(v_inst_4785_, v_inst_4786_, v_inst_4787_, v_e_4788_, v_simpAtom_4789_);
return v___x_4790_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__0(lean_object* v_e_4791_, lean_object* v_toPure_4792_, lean_object* v_h_4793_, lean_object* v___y_4794_, lean_object* v___y_4795_){
_start:
{
lean_object* v___x_4796_; lean_object* v___x_4797_; lean_object* v___x_4798_; lean_object* v___x_4799_; 
v___x_4796_ = l_Lean_Meta_mkExpectedPropHint(v_h_4793_, v_e_4791_);
v___x_4797_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4797_, 0, v___x_4796_);
v___x_4798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4798_, 0, v___x_4797_);
lean_ctor_set(v___x_4798_, 1, v___y_4795_);
v___x_4799_ = lean_apply_2(v_toPure_4792_, lean_box(0), v___x_4798_);
return v___x_4799_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__0___boxed(lean_object* v_e_4800_, lean_object* v_toPure_4801_, lean_object* v_h_4802_, lean_object* v___y_4803_, lean_object* v___y_4804_){
_start:
{
lean_object* v_res_4805_; 
v_res_4805_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__0(v_e_4800_, v_toPure_4801_, v_h_4802_, v___y_4803_, v___y_4804_);
lean_dec_ref(v___y_4803_);
return v_res_4805_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2(lean_object* v___f_4806_, lean_object* v___y_4807_, lean_object* v_____x_4808_){
_start:
{
lean_object* v_fst_4809_; lean_object* v_snd_4810_; lean_object* v___x_4811_; 
v_fst_4809_ = lean_ctor_get(v_____x_4808_, 0);
lean_inc(v_fst_4809_);
v_snd_4810_ = lean_ctor_get(v_____x_4808_, 1);
lean_inc(v_snd_4810_);
lean_dec_ref(v_____x_4808_);
lean_inc_ref(v___y_4807_);
v___x_4811_ = lean_apply_3(v___f_4806_, v_fst_4809_, v___y_4807_, v_snd_4810_);
return v___x_4811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2___boxed(lean_object* v___f_4812_, lean_object* v___y_4813_, lean_object* v_____x_4814_){
_start:
{
lean_object* v_res_4815_; 
v_res_4815_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2(v___f_4812_, v___y_4813_, v_____x_4814_);
lean_dec_ref(v___y_4813_);
return v_res_4815_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__1(lean_object* v___y_4816_, lean_object* v_toPure_4817_, lean_object* v_a_4818_){
_start:
{
lean_object* v___x_4819_; lean_object* v___x_4820_; 
v___x_4819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4819_, 0, v_a_4818_);
lean_ctor_set(v___x_4819_, 1, v___y_4816_);
v___x_4820_ = lean_apply_2(v_toPure_4817_, lean_box(0), v___x_4819_);
return v___x_4820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4(lean_object* v_r_4822_, lean_object* v___f_4823_, lean_object* v_toPure_4824_, lean_object* v_toBind_4825_, lean_object* v_mod_4826_, lean_object* v___x_4827_, lean_object* v_arg_4828_, lean_object* v_arg_4829_, lean_object* v___x_4830_, lean_object* v_arg_4831_, lean_object* v_inst_4832_, lean_object* v_h_4833_, lean_object* v___y_4834_, lean_object* v___y_4835_){
_start:
{
if (lean_ptr_tag(v_r_4822_) == 0)
{
lean_object* v___f_4836_; lean_object* v___x_4837_; lean_object* v___x_4838_; lean_object* v___x_4839_; 
lean_dec_ref_known(v_r_4822_, 0);
lean_dec(v_inst_4832_);
lean_dec_ref(v_arg_4831_);
lean_dec_ref(v___x_4830_);
lean_dec_ref(v_arg_4829_);
lean_dec_ref(v_arg_4828_);
lean_dec_ref(v___x_4827_);
lean_dec_ref(v_mod_4826_);
lean_inc_ref(v___y_4834_);
v___f_4836_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_4836_, 0, v___f_4823_);
lean_closure_set(v___f_4836_, 1, v___y_4834_);
v___x_4837_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4837_, 0, v_h_4833_);
lean_ctor_set(v___x_4837_, 1, v___y_4835_);
v___x_4838_ = lean_apply_2(v_toPure_4824_, lean_box(0), v___x_4837_);
v___x_4839_ = lean_apply_4(v_toBind_4825_, lean_box(0), lean_box(0), v___x_4838_, v___f_4836_);
return v___x_4839_;
}
else
{
lean_object* v_proof_4840_; lean_object* v_u_4841_; lean_object* v___f_4842_; lean_object* v___f_4843_; lean_object* v___x_4844_; lean_object* v___x_4845_; lean_object* v___x_4846_; lean_object* v___x_4847_; lean_object* v___x_4848_; lean_object* v___x_4849_; lean_object* v___x_4850_; lean_object* v___x_4851_; lean_object* v___x_4852_; lean_object* v___x_4853_; lean_object* v___x_4854_; 
v_proof_4840_ = lean_ctor_get(v_r_4822_, 1);
lean_inc_ref(v_proof_4840_);
lean_dec_ref_known(v_r_4822_, 2);
v_u_4841_ = lean_ctor_get(v_mod_4826_, 2);
lean_inc(v_u_4841_);
lean_dec_ref(v_mod_4826_);
v___f_4842_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__1), 3, 2);
lean_closure_set(v___f_4842_, 0, v___y_4835_);
lean_closure_set(v___f_4842_, 1, v_toPure_4824_);
lean_inc_ref(v___y_4834_);
v___f_4843_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_4843_, 0, v___f_4823_);
lean_closure_set(v___f_4843_, 1, v___y_4834_);
v___x_4844_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4___closed__0));
v___x_4845_ = l_Lean_Name_mkStr2(v___x_4827_, v___x_4844_);
v___x_4846_ = l_Lean_Level_succ___override(v_u_4841_);
v___x_4847_ = lean_box(0);
v___x_4848_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4848_, 0, v___x_4846_);
lean_ctor_set(v___x_4848_, 1, v___x_4847_);
v___x_4849_ = l_Lean_mkConst(v___x_4845_, v___x_4848_);
lean_inc_ref(v___x_4830_);
lean_inc_ref(v_arg_4829_);
v___x_4850_ = l_Lean_mkApp4(v___x_4849_, v_arg_4828_, v_arg_4829_, v___x_4830_, v_proof_4840_);
v___x_4851_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkEqTrans___boxed), 12, 5);
lean_closure_set(v___x_4851_, 0, v_arg_4831_);
lean_closure_set(v___x_4851_, 1, v___x_4830_);
lean_closure_set(v___x_4851_, 2, v_h_4833_);
lean_closure_set(v___x_4851_, 3, v_arg_4829_);
lean_closure_set(v___x_4851_, 4, v___x_4850_);
v___x_4852_ = lean_apply_2(v_inst_4832_, lean_box(0), v___x_4851_);
lean_inc(v_toBind_4825_);
v___x_4853_ = lean_apply_4(v_toBind_4825_, lean_box(0), lean_box(0), v___x_4852_, v___f_4842_);
v___x_4854_ = lean_apply_4(v_toBind_4825_, lean_box(0), lean_box(0), v___x_4853_, v___f_4843_);
return v___x_4854_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4___boxed(lean_object* v_r_4855_, lean_object* v___f_4856_, lean_object* v_toPure_4857_, lean_object* v_toBind_4858_, lean_object* v_mod_4859_, lean_object* v___x_4860_, lean_object* v_arg_4861_, lean_object* v_arg_4862_, lean_object* v___x_4863_, lean_object* v_arg_4864_, lean_object* v_inst_4865_, lean_object* v_h_4866_, lean_object* v___y_4867_, lean_object* v___y_4868_){
_start:
{
lean_object* v_res_4869_; 
v_res_4869_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4(v_r_4855_, v___f_4856_, v_toPure_4857_, v_toBind_4858_, v_mod_4859_, v___x_4860_, v_arg_4861_, v_arg_4862_, v___x_4863_, v_arg_4864_, v_inst_4865_, v_h_4866_, v___y_4867_, v___y_4868_);
lean_dec_ref(v___y_4867_);
return v_res_4869_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__7(lean_object* v_r_4870_, lean_object* v_toPure_4871_, lean_object* v_toBind_4872_, lean_object* v___f_4873_, lean_object* v_arg_4874_, lean_object* v___x_4875_, lean_object* v___x_4876_, lean_object* v_inst_4877_, lean_object* v___f_4878_, lean_object* v_____x_4879_){
_start:
{
if (lean_ptr_tag(v_r_4870_) == 0)
{
lean_object* v___x_4880_; lean_object* v___x_4881_; 
lean_dec_ref_known(v_r_4870_, 0);
lean_dec(v___f_4878_);
lean_dec(v_inst_4877_);
lean_dec_ref(v___x_4876_);
lean_dec_ref(v___x_4875_);
lean_dec_ref(v_arg_4874_);
v___x_4880_ = lean_apply_2(v_toPure_4871_, lean_box(0), v_____x_4879_);
v___x_4881_ = lean_apply_4(v_toBind_4872_, lean_box(0), lean_box(0), v___x_4880_, v___f_4873_);
return v___x_4881_;
}
else
{
lean_object* v_fst_4882_; lean_object* v_snd_4883_; lean_object* v_proof_4884_; lean_object* v___f_4885_; lean_object* v___x_4886_; lean_object* v___x_4887_; lean_object* v___x_4888_; lean_object* v___x_4889_; 
lean_dec(v___f_4873_);
v_fst_4882_ = lean_ctor_get(v_____x_4879_, 0);
lean_inc(v_fst_4882_);
v_snd_4883_ = lean_ctor_get(v_____x_4879_, 1);
lean_inc(v_snd_4883_);
lean_dec_ref(v_____x_4879_);
v_proof_4884_ = lean_ctor_get(v_r_4870_, 1);
lean_inc_ref(v_proof_4884_);
lean_dec_ref_known(v_r_4870_, 2);
v___f_4885_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_4885_, 0, v_snd_4883_);
lean_closure_set(v___f_4885_, 1, v_toPure_4871_);
v___x_4886_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkEqTrans___boxed), 12, 5);
lean_closure_set(v___x_4886_, 0, v_arg_4874_);
lean_closure_set(v___x_4886_, 1, v___x_4875_);
lean_closure_set(v___x_4886_, 2, v_proof_4884_);
lean_closure_set(v___x_4886_, 3, v___x_4876_);
lean_closure_set(v___x_4886_, 4, v_fst_4882_);
v___x_4887_ = lean_apply_2(v_inst_4877_, lean_box(0), v___x_4886_);
lean_inc(v_toBind_4872_);
v___x_4888_ = lean_apply_4(v_toBind_4872_, lean_box(0), lean_box(0), v___x_4887_, v___f_4885_);
v___x_4889_ = lean_apply_4(v_toBind_4872_, lean_box(0), lean_box(0), v___x_4888_, v___f_4878_);
return v___x_4889_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__3(lean_object* v_p_4890_, lean_object* v_p_4891_, lean_object* v_toPure_4892_, lean_object* v_re_4893_, lean_object* v_re_4894_, lean_object* v_arg_4895_, lean_object* v_r_4896_, lean_object* v_arg_4897_, lean_object* v_r_4898_, lean_object* v___f_4899_, lean_object* v_toBind_4900_, lean_object* v_mod_4901_, lean_object* v___x_4902_, lean_object* v_arg_4903_, lean_object* v_inst_4904_, lean_object* v___y_4905_, lean_object* v_inst_4906_, lean_object* v_____x_4907_){
_start:
{
lean_object* v_fst_4908_; lean_object* v_snd_4909_; lean_object* v_fst_4910_; lean_object* v_snd_4911_; lean_object* v___x_4913_; uint8_t v_isShared_4914_; uint8_t v_isSharedCheck_4935_; 
v_fst_4908_ = lean_ctor_get(v_____x_4907_, 0);
lean_inc(v_fst_4908_);
v_snd_4909_ = lean_ctor_get(v_____x_4907_, 1);
lean_inc(v_snd_4909_);
lean_dec_ref(v_____x_4907_);
v_fst_4910_ = lean_ctor_get(v_fst_4908_, 0);
v_snd_4911_ = lean_ctor_get(v_fst_4908_, 1);
v_isSharedCheck_4935_ = !lean_is_exclusive(v_fst_4908_);
if (v_isSharedCheck_4935_ == 0)
{
v___x_4913_ = v_fst_4908_;
v_isShared_4914_ = v_isSharedCheck_4935_;
goto v_resetjp_4912_;
}
else
{
lean_inc(v_snd_4911_);
lean_inc(v_fst_4910_);
lean_dec(v_fst_4908_);
v___x_4913_ = lean_box(0);
v_isShared_4914_ = v_isSharedCheck_4935_;
goto v_resetjp_4912_;
}
v_resetjp_4912_:
{
lean_object* v___x_4915_; lean_object* v___x_4916_; uint8_t v___x_4917_; 
v___x_4915_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(v_p_4890_, v_fst_4910_);
v___x_4916_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(v_p_4891_, v_fst_4910_);
v___x_4917_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_4915_, v___x_4916_);
lean_dec(v___x_4916_);
lean_dec(v___x_4915_);
if (v___x_4917_ == 0)
{
lean_object* v___x_4918_; lean_object* v___x_4920_; 
lean_dec(v_snd_4911_);
lean_dec(v_fst_4910_);
lean_dec(v_inst_4906_);
lean_dec(v_inst_4904_);
lean_dec_ref(v_arg_4903_);
lean_dec_ref(v___x_4902_);
lean_dec_ref(v_mod_4901_);
lean_dec(v_toBind_4900_);
lean_dec(v___f_4899_);
lean_dec_ref(v_r_4898_);
lean_dec_ref(v_arg_4897_);
lean_dec_ref(v_r_4896_);
lean_dec_ref(v_arg_4895_);
lean_dec(v_re_4894_);
lean_dec(v_re_4893_);
v___x_4918_ = lean_box(0);
if (v_isShared_4914_ == 0)
{
lean_ctor_set(v___x_4913_, 1, v_snd_4909_);
lean_ctor_set(v___x_4913_, 0, v___x_4918_);
v___x_4920_ = v___x_4913_;
goto v_reusejp_4919_;
}
else
{
lean_object* v_reuseFailAlloc_4922_; 
v_reuseFailAlloc_4922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4922_, 0, v___x_4918_);
lean_ctor_set(v_reuseFailAlloc_4922_, 1, v_snd_4909_);
v___x_4920_ = v_reuseFailAlloc_4922_;
goto v_reusejp_4919_;
}
v_reusejp_4919_:
{
lean_object* v___x_4921_; 
v___x_4921_ = lean_apply_2(v_toPure_4892_, lean_box(0), v___x_4920_);
return v___x_4921_;
}
}
else
{
lean_object* v___f_4923_; lean_object* v___x_4924_; lean_object* v___x_4925_; lean_object* v___x_4926_; lean_object* v___x_4927_; lean_object* v___f_4928_; lean_object* v___f_4929_; lean_object* v___f_4930_; lean_object* v___x_4931_; lean_object* v___x_4932_; lean_object* v___x_4933_; lean_object* v___x_4934_; 
lean_del_object(v___x_4913_);
lean_inc_n(v_toPure_4892_, 2);
v___f_4923_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_4923_, 0, v_snd_4909_);
lean_closure_set(v___f_4923_, 1, v_toPure_4892_);
v___x_4924_ = l_Lean_Grind_Linarith_Expr_renameVars(v_re_4893_, v_fst_4910_);
v___x_4925_ = l_Lean_Grind_Linarith_Expr_renameVars(v_re_4894_, v_fst_4910_);
lean_dec(v_fst_4910_);
v___x_4926_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_arg_4895_, v_r_4896_);
v___x_4927_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_arg_4897_, v_r_4898_);
lean_inc(v_inst_4904_);
lean_inc_ref(v_arg_4895_);
lean_inc_ref_n(v___x_4927_, 2);
lean_inc_ref(v_mod_4901_);
lean_inc_n(v_toBind_4900_, 3);
v___f_4928_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4___boxed), 14, 11);
lean_closure_set(v___f_4928_, 0, v_r_4898_);
lean_closure_set(v___f_4928_, 1, v___f_4899_);
lean_closure_set(v___f_4928_, 2, v_toPure_4892_);
lean_closure_set(v___f_4928_, 3, v_toBind_4900_);
lean_closure_set(v___f_4928_, 4, v_mod_4901_);
lean_closure_set(v___f_4928_, 5, v___x_4902_);
lean_closure_set(v___f_4928_, 6, v_arg_4903_);
lean_closure_set(v___f_4928_, 7, v_arg_4897_);
lean_closure_set(v___f_4928_, 8, v___x_4927_);
lean_closure_set(v___f_4928_, 9, v_arg_4895_);
lean_closure_set(v___f_4928_, 10, v_inst_4904_);
lean_inc_ref(v___y_4905_);
v___f_4929_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_4929_, 0, v___f_4928_);
lean_closure_set(v___f_4929_, 1, v___y_4905_);
lean_inc_ref(v___x_4926_);
lean_inc_ref(v___f_4929_);
v___f_4930_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__7), 10, 9);
lean_closure_set(v___f_4930_, 0, v_r_4896_);
lean_closure_set(v___f_4930_, 1, v_toPure_4892_);
lean_closure_set(v___f_4930_, 2, v_toBind_4900_);
lean_closure_set(v___f_4930_, 3, v___f_4929_);
lean_closure_set(v___f_4930_, 4, v_arg_4895_);
lean_closure_set(v___f_4930_, 5, v___x_4926_);
lean_closure_set(v___f_4930_, 6, v___x_4927_);
lean_closure_set(v___f_4930_, 7, v_inst_4904_);
lean_closure_set(v___f_4930_, 8, v___f_4929_);
v___x_4931_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___boxed), 11, 6);
lean_closure_set(v___x_4931_, 0, v_mod_4901_);
lean_closure_set(v___x_4931_, 1, v_snd_4911_);
lean_closure_set(v___x_4931_, 2, v___x_4926_);
lean_closure_set(v___x_4931_, 3, v___x_4927_);
lean_closure_set(v___x_4931_, 4, v___x_4924_);
lean_closure_set(v___x_4931_, 5, v___x_4925_);
v___x_4932_ = lean_apply_2(v_inst_4906_, lean_box(0), v___x_4931_);
v___x_4933_ = lean_apply_4(v_toBind_4900_, lean_box(0), lean_box(0), v___x_4932_, v___f_4923_);
v___x_4934_ = lean_apply_4(v_toBind_4900_, lean_box(0), lean_box(0), v___x_4933_, v___f_4930_);
return v___x_4934_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__3___boxed(lean_object** _args){
lean_object* v_p_4936_ = _args[0];
lean_object* v_p_4937_ = _args[1];
lean_object* v_toPure_4938_ = _args[2];
lean_object* v_re_4939_ = _args[3];
lean_object* v_re_4940_ = _args[4];
lean_object* v_arg_4941_ = _args[5];
lean_object* v_r_4942_ = _args[6];
lean_object* v_arg_4943_ = _args[7];
lean_object* v_r_4944_ = _args[8];
lean_object* v___f_4945_ = _args[9];
lean_object* v_toBind_4946_ = _args[10];
lean_object* v_mod_4947_ = _args[11];
lean_object* v___x_4948_ = _args[12];
lean_object* v_arg_4949_ = _args[13];
lean_object* v_inst_4950_ = _args[14];
lean_object* v___y_4951_ = _args[15];
lean_object* v_inst_4952_ = _args[16];
lean_object* v_____x_4953_ = _args[17];
_start:
{
lean_object* v_res_4954_; 
v_res_4954_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__3(v_p_4936_, v_p_4937_, v_toPure_4938_, v_re_4939_, v_re_4940_, v_arg_4941_, v_r_4942_, v_arg_4943_, v_r_4944_, v___f_4945_, v_toBind_4946_, v_mod_4947_, v___x_4948_, v_arg_4949_, v_inst_4950_, v___y_4951_, v_inst_4952_, v_____x_4953_);
lean_dec_ref(v___y_4951_);
lean_dec(v_p_4937_);
lean_dec(v_p_4936_);
return v_res_4954_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__5(lean_object* v_nl_4955_, lean_object* v_toPure_4956_, lean_object* v_arg_4957_, lean_object* v_arg_4958_, lean_object* v___f_4959_, lean_object* v_toBind_4960_, lean_object* v_mod_4961_, lean_object* v___x_4962_, lean_object* v_arg_4963_, lean_object* v_inst_4964_, lean_object* v___y_4965_, lean_object* v_inst_4966_, lean_object* v_inst_4967_, lean_object* v_____x_4968_){
_start:
{
lean_object* v_fst_4969_; lean_object* v_snd_4970_; lean_object* v___x_4972_; uint8_t v_isShared_4973_; uint8_t v_isSharedCheck_4986_; 
v_fst_4969_ = lean_ctor_get(v_____x_4968_, 0);
v_snd_4970_ = lean_ctor_get(v_____x_4968_, 1);
v_isSharedCheck_4986_ = !lean_is_exclusive(v_____x_4968_);
if (v_isSharedCheck_4986_ == 0)
{
v___x_4972_ = v_____x_4968_;
v_isShared_4973_ = v_isSharedCheck_4986_;
goto v_resetjp_4971_;
}
else
{
lean_inc(v_snd_4970_);
lean_inc(v_fst_4969_);
lean_dec(v_____x_4968_);
v___x_4972_ = lean_box(0);
v_isShared_4973_ = v_isSharedCheck_4986_;
goto v_resetjp_4971_;
}
v_resetjp_4971_:
{
lean_object* v_r_4974_; lean_object* v_re_4975_; lean_object* v_p_4976_; lean_object* v_r_4977_; lean_object* v_re_4978_; lean_object* v_p_4979_; lean_object* v___f_4980_; lean_object* v___x_4982_; 
v_r_4974_ = lean_ctor_get(v_nl_4955_, 0);
lean_inc_ref(v_r_4974_);
v_re_4975_ = lean_ctor_get(v_nl_4955_, 1);
lean_inc_n(v_re_4975_, 2);
v_p_4976_ = lean_ctor_get(v_nl_4955_, 2);
lean_inc(v_p_4976_);
lean_dec_ref(v_nl_4955_);
v_r_4977_ = lean_ctor_get(v_fst_4969_, 0);
lean_inc_ref(v_r_4977_);
v_re_4978_ = lean_ctor_get(v_fst_4969_, 1);
lean_inc_n(v_re_4978_, 2);
v_p_4979_ = lean_ctor_get(v_fst_4969_, 2);
lean_inc(v_p_4979_);
lean_dec(v_fst_4969_);
lean_inc_ref(v___y_4965_);
lean_inc(v_toBind_4960_);
v___f_4980_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__3___boxed), 18, 17);
lean_closure_set(v___f_4980_, 0, v_p_4976_);
lean_closure_set(v___f_4980_, 1, v_p_4979_);
lean_closure_set(v___f_4980_, 2, v_toPure_4956_);
lean_closure_set(v___f_4980_, 3, v_re_4975_);
lean_closure_set(v___f_4980_, 4, v_re_4978_);
lean_closure_set(v___f_4980_, 5, v_arg_4957_);
lean_closure_set(v___f_4980_, 6, v_r_4974_);
lean_closure_set(v___f_4980_, 7, v_arg_4958_);
lean_closure_set(v___f_4980_, 8, v_r_4977_);
lean_closure_set(v___f_4980_, 9, v___f_4959_);
lean_closure_set(v___f_4980_, 10, v_toBind_4960_);
lean_closure_set(v___f_4980_, 11, v_mod_4961_);
lean_closure_set(v___f_4980_, 12, v___x_4962_);
lean_closure_set(v___f_4980_, 13, v_arg_4963_);
lean_closure_set(v___f_4980_, 14, v_inst_4964_);
lean_closure_set(v___f_4980_, 15, v___y_4965_);
lean_closure_set(v___f_4980_, 16, v_inst_4966_);
if (v_isShared_4973_ == 0)
{
lean_ctor_set_tag(v___x_4972_, 2);
lean_ctor_set(v___x_4972_, 1, v_re_4978_);
lean_ctor_set(v___x_4972_, 0, v_re_4975_);
v___x_4982_ = v___x_4972_;
goto v_reusejp_4981_;
}
else
{
lean_object* v_reuseFailAlloc_4985_; 
v_reuseFailAlloc_4985_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4985_, 0, v_re_4975_);
lean_ctor_set(v_reuseFailAlloc_4985_, 1, v_re_4978_);
v___x_4982_ = v_reuseFailAlloc_4985_;
goto v_reusejp_4981_;
}
v_reusejp_4981_:
{
lean_object* v___x_4983_; lean_object* v___x_4984_; 
v___x_4983_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg(v_inst_4967_, v___x_4982_, v_snd_4970_);
v___x_4984_ = lean_apply_4(v_toBind_4960_, lean_box(0), lean_box(0), v___x_4983_, v___f_4980_);
return v___x_4984_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__5___boxed(lean_object* v_nl_4987_, lean_object* v_toPure_4988_, lean_object* v_arg_4989_, lean_object* v_arg_4990_, lean_object* v___f_4991_, lean_object* v_toBind_4992_, lean_object* v_mod_4993_, lean_object* v___x_4994_, lean_object* v_arg_4995_, lean_object* v_inst_4996_, lean_object* v___y_4997_, lean_object* v_inst_4998_, lean_object* v_inst_4999_, lean_object* v_____x_5000_){
_start:
{
lean_object* v_res_5001_; 
v_res_5001_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__5(v_nl_4987_, v_toPure_4988_, v_arg_4989_, v_arg_4990_, v___f_4991_, v_toBind_4992_, v_mod_4993_, v___x_4994_, v_arg_4995_, v_inst_4996_, v___y_4997_, v_inst_4998_, v_inst_4999_, v_____x_5000_);
lean_dec_ref(v___y_4997_);
return v_res_5001_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__6(lean_object* v_toPure_5002_, lean_object* v_arg_5003_, lean_object* v_arg_5004_, lean_object* v___f_5005_, lean_object* v_toBind_5006_, lean_object* v_mod_5007_, lean_object* v___x_5008_, lean_object* v_arg_5009_, lean_object* v_inst_5010_, lean_object* v_inst_5011_, lean_object* v_inst_5012_, lean_object* v_simpAtom_5013_, lean_object* v_nl_5014_, lean_object* v___y_5015_, lean_object* v___y_5016_){
_start:
{
lean_object* v___f_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; 
lean_inc_ref(v_inst_5012_);
lean_inc(v_inst_5011_);
lean_inc_ref(v___y_5015_);
lean_inc(v_inst_5010_);
lean_inc(v_toBind_5006_);
lean_inc_ref(v_arg_5004_);
v___f_5017_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__5___boxed), 14, 13);
lean_closure_set(v___f_5017_, 0, v_nl_5014_);
lean_closure_set(v___f_5017_, 1, v_toPure_5002_);
lean_closure_set(v___f_5017_, 2, v_arg_5003_);
lean_closure_set(v___f_5017_, 3, v_arg_5004_);
lean_closure_set(v___f_5017_, 4, v___f_5005_);
lean_closure_set(v___f_5017_, 5, v_toBind_5006_);
lean_closure_set(v___f_5017_, 6, v_mod_5007_);
lean_closure_set(v___f_5017_, 7, v___x_5008_);
lean_closure_set(v___f_5017_, 8, v_arg_5009_);
lean_closure_set(v___f_5017_, 9, v_inst_5010_);
lean_closure_set(v___f_5017_, 10, v___y_5015_);
lean_closure_set(v___f_5017_, 11, v_inst_5011_);
lean_closure_set(v___f_5017_, 12, v_inst_5012_);
v___x_5018_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_5012_, v_inst_5010_, v_inst_5011_, v_simpAtom_5013_, v_arg_5004_, v___y_5015_, v___y_5016_);
v___x_5019_ = lean_apply_4(v_toBind_5006_, lean_box(0), lean_box(0), v___x_5018_, v___f_5017_);
return v___x_5019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__6___boxed(lean_object* v_toPure_5020_, lean_object* v_arg_5021_, lean_object* v_arg_5022_, lean_object* v___f_5023_, lean_object* v_toBind_5024_, lean_object* v_mod_5025_, lean_object* v___x_5026_, lean_object* v_arg_5027_, lean_object* v_inst_5028_, lean_object* v_inst_5029_, lean_object* v_inst_5030_, lean_object* v_simpAtom_5031_, lean_object* v_nl_5032_, lean_object* v___y_5033_, lean_object* v___y_5034_){
_start:
{
lean_object* v_res_5035_; 
v_res_5035_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__6(v_toPure_5020_, v_arg_5021_, v_arg_5022_, v___f_5023_, v_toBind_5024_, v_mod_5025_, v___x_5026_, v_arg_5027_, v_inst_5028_, v_inst_5029_, v_inst_5030_, v_simpAtom_5031_, v_nl_5032_, v___y_5033_, v___y_5034_);
lean_dec_ref(v___y_5033_);
return v_res_5035_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__8(lean_object* v___x_5036_, lean_object* v_val_5037_, lean_object* v_toPure_5038_, lean_object* v_arg_5039_, lean_object* v_arg_5040_, lean_object* v___f_5041_, lean_object* v_toBind_5042_, lean_object* v___x_5043_, lean_object* v_arg_5044_, lean_object* v_inst_5045_, lean_object* v_inst_5046_, lean_object* v_inst_5047_, lean_object* v_simpAtom_5048_, lean_object* v___x_5049_, lean_object* v_____do__lift_5050_){
_start:
{
lean_object* v_modules_5051_; lean_object* v_mod_5052_; lean_object* v___f_5053_; lean_object* v___x_5054_; lean_object* v___x_5055_; lean_object* v___x_5056_; 
v_modules_5051_ = lean_ctor_get(v_____do__lift_5050_, 8);
v_mod_5052_ = lean_array_get_borrowed(v___x_5036_, v_modules_5051_, v_val_5037_);
lean_inc(v_simpAtom_5048_);
lean_inc_ref_n(v_inst_5047_, 2);
lean_inc_n(v_inst_5046_, 2);
lean_inc(v_inst_5045_);
lean_inc_n(v_mod_5052_, 2);
lean_inc_ref(v_arg_5039_);
v___f_5053_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__6___boxed), 15, 12);
lean_closure_set(v___f_5053_, 0, v_toPure_5038_);
lean_closure_set(v___f_5053_, 1, v_arg_5039_);
lean_closure_set(v___f_5053_, 2, v_arg_5040_);
lean_closure_set(v___f_5053_, 3, v___f_5041_);
lean_closure_set(v___f_5053_, 4, v_toBind_5042_);
lean_closure_set(v___f_5053_, 5, v_mod_5052_);
lean_closure_set(v___f_5053_, 6, v___x_5043_);
lean_closure_set(v___f_5053_, 7, v_arg_5044_);
lean_closure_set(v___f_5053_, 8, v_inst_5045_);
lean_closure_set(v___f_5053_, 9, v_inst_5046_);
lean_closure_set(v___f_5053_, 10, v_inst_5047_);
lean_closure_set(v___f_5053_, 11, v_simpAtom_5048_);
v___x_5054_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___boxed), 8, 6);
lean_closure_set(v___x_5054_, 0, lean_box(0));
lean_closure_set(v___x_5054_, 1, v_inst_5047_);
lean_closure_set(v___x_5054_, 2, v_inst_5045_);
lean_closure_set(v___x_5054_, 3, v_inst_5046_);
lean_closure_set(v___x_5054_, 4, v_simpAtom_5048_);
lean_closure_set(v___x_5054_, 5, v_arg_5039_);
v___x_5055_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_5055_, 0, lean_box(0));
lean_closure_set(v___x_5055_, 1, lean_box(0));
lean_closure_set(v___x_5055_, 2, v___x_5049_);
lean_closure_set(v___x_5055_, 3, lean_box(0));
lean_closure_set(v___x_5055_, 4, lean_box(0));
lean_closure_set(v___x_5055_, 5, v___x_5054_);
lean_closure_set(v___x_5055_, 6, v___f_5053_);
v___x_5056_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg(v_inst_5047_, v_inst_5046_, v_mod_5052_, v___x_5055_);
return v___x_5056_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__8___boxed(lean_object* v___x_5057_, lean_object* v_val_5058_, lean_object* v_toPure_5059_, lean_object* v_arg_5060_, lean_object* v_arg_5061_, lean_object* v___f_5062_, lean_object* v_toBind_5063_, lean_object* v___x_5064_, lean_object* v_arg_5065_, lean_object* v_inst_5066_, lean_object* v_inst_5067_, lean_object* v_inst_5068_, lean_object* v_simpAtom_5069_, lean_object* v___x_5070_, lean_object* v_____do__lift_5071_){
_start:
{
lean_object* v_res_5072_; 
v_res_5072_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__8(v___x_5057_, v_val_5058_, v_toPure_5059_, v_arg_5060_, v_arg_5061_, v___f_5062_, v_toBind_5063_, v___x_5064_, v_arg_5065_, v_inst_5066_, v_inst_5067_, v_inst_5068_, v_simpAtom_5069_, v___x_5070_, v_____do__lift_5071_);
lean_dec_ref(v_____do__lift_5071_);
lean_dec(v_val_5058_);
lean_dec_ref(v___x_5057_);
return v_res_5072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__9(lean_object* v___x_5074_, lean_object* v_toPure_5075_, lean_object* v_arg_5076_, lean_object* v_arg_5077_, lean_object* v___f_5078_, lean_object* v_toBind_5079_, lean_object* v___x_5080_, lean_object* v_arg_5081_, lean_object* v_inst_5082_, lean_object* v_inst_5083_, lean_object* v_inst_5084_, lean_object* v_simpAtom_5085_, lean_object* v___x_5086_, lean_object* v_____x_5087_){
_start:
{
if (lean_obj_tag(v_____x_5087_) == 1)
{
lean_object* v_val_5088_; lean_object* v___f_5089_; lean_object* v___x_5090_; lean_object* v___x_5091_; lean_object* v___x_5092_; 
v_val_5088_ = lean_ctor_get(v_____x_5087_, 0);
lean_inc(v_val_5088_);
lean_dec_ref_known(v_____x_5087_, 1);
lean_inc(v_inst_5082_);
lean_inc(v_toBind_5079_);
v___f_5089_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__8___boxed), 15, 14);
lean_closure_set(v___f_5089_, 0, v___x_5074_);
lean_closure_set(v___f_5089_, 1, v_val_5088_);
lean_closure_set(v___f_5089_, 2, v_toPure_5075_);
lean_closure_set(v___f_5089_, 3, v_arg_5076_);
lean_closure_set(v___f_5089_, 4, v_arg_5077_);
lean_closure_set(v___f_5089_, 5, v___f_5078_);
lean_closure_set(v___f_5089_, 6, v_toBind_5079_);
lean_closure_set(v___f_5089_, 7, v___x_5080_);
lean_closure_set(v___f_5089_, 8, v_arg_5081_);
lean_closure_set(v___f_5089_, 9, v_inst_5082_);
lean_closure_set(v___f_5089_, 10, v_inst_5083_);
lean_closure_set(v___f_5089_, 11, v_inst_5084_);
lean_closure_set(v___f_5089_, 12, v_simpAtom_5085_);
lean_closure_set(v___f_5089_, 13, v___x_5086_);
v___x_5090_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__9___closed__0));
v___x_5091_ = lean_apply_2(v_inst_5082_, lean_box(0), v___x_5090_);
v___x_5092_ = lean_apply_4(v_toBind_5079_, lean_box(0), lean_box(0), v___x_5091_, v___f_5089_);
return v___x_5092_;
}
else
{
lean_object* v___x_5093_; lean_object* v___x_5094_; 
lean_dec(v_____x_5087_);
lean_dec_ref(v___x_5086_);
lean_dec(v_simpAtom_5085_);
lean_dec_ref(v_inst_5084_);
lean_dec(v_inst_5083_);
lean_dec(v_inst_5082_);
lean_dec_ref(v_arg_5081_);
lean_dec_ref(v___x_5080_);
lean_dec(v_toBind_5079_);
lean_dec(v___f_5078_);
lean_dec_ref(v_arg_5077_);
lean_dec_ref(v_arg_5076_);
lean_dec_ref(v___x_5074_);
v___x_5093_ = lean_box(0);
v___x_5094_ = lean_apply_2(v_toPure_5075_, lean_box(0), v___x_5093_);
return v___x_5094_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg(lean_object* v_inst_5095_, lean_object* v_inst_5096_, lean_object* v_inst_5097_, lean_object* v_e_5098_, lean_object* v_simpAtom_5099_){
_start:
{
lean_object* v_toApplicative_5100_; lean_object* v_toBind_5101_; lean_object* v___f_5102_; lean_object* v___f_5103_; lean_object* v___f_5104_; lean_object* v___f_5105_; lean_object* v___x_5106_; lean_object* v___x_5107_; lean_object* v___x_5108_; lean_object* v___x_5109_; lean_object* v___x_5110_; lean_object* v___x_5111_; lean_object* v_toPure_5112_; lean_object* v___x_5116_; uint8_t v___x_5117_; 
v_toApplicative_5100_ = lean_ctor_get(v_inst_5095_, 0);
v_toBind_5101_ = lean_ctor_get(v_inst_5095_, 1);
lean_inc(v_toBind_5101_);
lean_inc_ref_n(v_inst_5095_, 7);
v___f_5102_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5102_, 0, v_inst_5095_);
v___f_5103_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5103_, 0, v_inst_5095_);
v___f_5104_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_5104_, 0, v_inst_5095_);
v___f_5105_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_5105_, 0, v_inst_5095_);
v___x_5106_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_5106_, 0, lean_box(0));
lean_closure_set(v___x_5106_, 1, lean_box(0));
lean_closure_set(v___x_5106_, 2, v_inst_5095_);
v___x_5107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5107_, 0, v___x_5106_);
lean_ctor_set(v___x_5107_, 1, v___f_5102_);
v___x_5108_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_5108_, 0, lean_box(0));
lean_closure_set(v___x_5108_, 1, lean_box(0));
lean_closure_set(v___x_5108_, 2, v_inst_5095_);
v___x_5109_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5109_, 0, v___x_5107_);
lean_ctor_set(v___x_5109_, 1, v___x_5108_);
lean_ctor_set(v___x_5109_, 2, v___f_5103_);
lean_ctor_set(v___x_5109_, 3, v___f_5104_);
lean_ctor_set(v___x_5109_, 4, v___f_5105_);
v___x_5110_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_5110_, 0, lean_box(0));
lean_closure_set(v___x_5110_, 1, lean_box(0));
lean_closure_set(v___x_5110_, 2, v_inst_5095_);
v___x_5111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5111_, 0, v___x_5109_);
lean_ctor_set(v___x_5111_, 1, v___x_5110_);
v_toPure_5112_ = lean_ctor_get(v_toApplicative_5100_, 1);
lean_inc(v_toPure_5112_);
v___x_5116_ = l_Lean_Expr_cleanupAnnotations(v_e_5098_);
v___x_5117_ = l_Lean_Expr_isApp(v___x_5116_);
if (v___x_5117_ == 0)
{
lean_dec_ref(v___x_5116_);
lean_dec_ref_known(v___x_5111_, 2);
lean_dec(v_toBind_5101_);
lean_dec(v_simpAtom_5099_);
lean_dec_ref(v_e_5098_);
lean_dec(v_inst_5097_);
lean_dec(v_inst_5096_);
lean_dec_ref(v_inst_5095_);
goto v___jp_5113_;
}
else
{
lean_object* v___x_5118_; uint8_t v___x_5119_; 
v___x_5118_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5116_);
v___x_5119_ = l_Lean_Expr_isApp(v___x_5118_);
if (v___x_5119_ == 0)
{
lean_dec_ref(v___x_5118_);
lean_dec_ref(v___x_5116_);
lean_dec_ref_known(v___x_5111_, 2);
lean_dec(v_toBind_5101_);
lean_dec(v_simpAtom_5099_);
lean_dec_ref(v_e_5098_);
lean_dec(v_inst_5097_);
lean_dec(v_inst_5096_);
lean_dec_ref(v_inst_5095_);
goto v___jp_5113_;
}
else
{
lean_object* v___x_5120_; uint8_t v___x_5121_; 
v___x_5120_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5118_);
v___x_5121_ = l_Lean_Expr_isApp(v___x_5120_);
if (v___x_5121_ == 0)
{
lean_dec_ref(v___x_5120_);
lean_dec_ref(v___x_5118_);
lean_dec_ref(v___x_5116_);
lean_dec_ref_known(v___x_5111_, 2);
lean_dec(v_toBind_5101_);
lean_dec(v_simpAtom_5099_);
lean_dec_ref(v_e_5098_);
lean_dec(v_inst_5097_);
lean_dec(v_inst_5096_);
lean_dec_ref(v_inst_5095_);
goto v___jp_5113_;
}
else
{
lean_object* v___x_5122_; lean_object* v___x_5123_; lean_object* v___x_5124_; uint8_t v___x_5125_; 
v___x_5122_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5120_);
v___x_5123_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__0));
v___x_5124_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__1));
v___x_5125_ = l_Lean_Expr_isConstOf(v___x_5122_, v___x_5124_);
lean_dec_ref(v___x_5122_);
if (v___x_5125_ == 0)
{
lean_dec_ref(v___x_5120_);
lean_dec_ref(v___x_5118_);
lean_dec_ref(v___x_5116_);
lean_dec_ref_known(v___x_5111_, 2);
lean_dec(v_toBind_5101_);
lean_dec(v_simpAtom_5099_);
lean_dec_ref(v_e_5098_);
lean_dec(v_inst_5097_);
lean_dec(v_inst_5096_);
lean_dec_ref(v_inst_5095_);
goto v___jp_5113_;
}
else
{
lean_object* v_arg_5126_; lean_object* v_arg_5127_; lean_object* v_arg_5128_; lean_object* v___f_5129_; lean_object* v___x_5130_; lean_object* v___f_5131_; lean_object* v___x_5132_; lean_object* v___x_5133_; lean_object* v___x_5134_; 
v_arg_5126_ = lean_ctor_get(v___x_5116_, 1);
lean_inc_ref(v_arg_5126_);
lean_dec_ref(v___x_5116_);
v_arg_5127_ = lean_ctor_get(v___x_5118_, 1);
lean_inc_ref(v_arg_5127_);
lean_dec_ref(v___x_5118_);
v_arg_5128_ = lean_ctor_get(v___x_5120_, 1);
lean_inc_ref_n(v_arg_5128_, 2);
lean_dec_ref(v___x_5120_);
lean_inc(v_toPure_5112_);
v___f_5129_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_5129_, 0, v_e_5098_);
lean_closure_set(v___f_5129_, 1, v_toPure_5112_);
v___x_5130_ = l_Lean_Meta_Sym_Arith_instInhabitedModule_default;
lean_inc(v_inst_5096_);
lean_inc(v_toBind_5101_);
v___f_5131_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__9), 14, 13);
lean_closure_set(v___f_5131_, 0, v___x_5130_);
lean_closure_set(v___f_5131_, 1, v_toPure_5112_);
lean_closure_set(v___f_5131_, 2, v_arg_5127_);
lean_closure_set(v___f_5131_, 3, v_arg_5126_);
lean_closure_set(v___f_5131_, 4, v___f_5129_);
lean_closure_set(v___f_5131_, 5, v_toBind_5101_);
lean_closure_set(v___f_5131_, 6, v___x_5123_);
lean_closure_set(v___f_5131_, 7, v_arg_5128_);
lean_closure_set(v___f_5131_, 8, v_inst_5096_);
lean_closure_set(v___f_5131_, 9, v_inst_5097_);
lean_closure_set(v___f_5131_, 10, v_inst_5095_);
lean_closure_set(v___f_5131_, 11, v_simpAtom_5099_);
lean_closure_set(v___f_5131_, 12, v___x_5111_);
v___x_5132_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_classifyModule_x3f___boxed), 8, 1);
lean_closure_set(v___x_5132_, 0, v_arg_5128_);
v___x_5133_ = lean_apply_2(v_inst_5096_, lean_box(0), v___x_5132_);
v___x_5134_ = lean_apply_4(v_toBind_5101_, lean_box(0), lean_box(0), v___x_5133_, v___f_5131_);
return v___x_5134_;
}
}
}
}
v___jp_5113_:
{
lean_object* v___x_5114_; lean_object* v___x_5115_; 
v___x_5114_ = lean_box(0);
v___x_5115_ = lean_apply_2(v_toPure_5112_, lean_box(0), v___x_5114_);
return v___x_5115_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f(lean_object* v_m_5135_, lean_object* v_inst_5136_, lean_object* v_inst_5137_, lean_object* v_inst_5138_, lean_object* v_e_5139_, lean_object* v_simpAtom_5140_){
_start:
{
lean_object* v___x_5141_; 
v___x_5141_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg(v_inst_5136_, v_inst_5137_, v_inst_5138_, v_e_5139_, v_simpAtom_5140_);
return v___x_5141_;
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
