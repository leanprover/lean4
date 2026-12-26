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
if (lean_obj_tag(v___x_9_) == 0)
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
if (lean_obj_tag(v___x_132_) == 0)
{
lean_object* v_a_133_; 
v_a_133_ = lean_ctor_get(v___x_132_, 0);
lean_inc(v_a_133_);
lean_dec_ref_known(v___x_132_, 1);
if (lean_obj_tag(v_a_133_) == 0)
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
else
{
lean_object* v_val_134_; lean_object* v___x_135_; lean_object* v___x_136_; 
v_val_134_ = lean_ctor_get(v_a_133_, 0);
lean_inc_n(v_val_134_, 2);
lean_dec_ref_known(v_a_133_, 1);
v___x_135_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6));
v___x_136_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_135_, v_val_134_, v_inst_x27_114_, v___y_103_, v___y_104_, v___y_105_, v___y_106_);
if (lean_obj_tag(v___x_136_) == 0)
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
if (lean_obj_tag(v___x_225_) == 0)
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
if (lean_obj_tag(v___x_274_) == 0)
{
lean_object* v_a_275_; lean_object* v___x_276_; 
v_a_275_ = lean_ctor_get(v___x_274_, 0);
lean_inc_n(v_a_275_, 2);
lean_dec_ref_known(v___x_274_, 1);
lean_inc(v_declName_259_);
v___x_276_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v_declName_259_, v_a_275_, v_expectedInst_260_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
if (lean_obj_tag(v___x_276_) == 0)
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
if (lean_obj_tag(v___x_317_) == 0)
{
lean_object* v_a_318_; lean_object* v___x_319_; 
v_a_318_ = lean_ctor_get(v___x_317_, 0);
lean_inc_n(v_a_318_, 2);
lean_dec_ref_known(v___x_317_, 1);
lean_inc(v_declName_304_);
v___x_319_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v_declName_304_, v_a_318_, v_expectedInst_305_, v___y_308_, v___y_309_, v___y_310_, v___y_311_);
if (lean_obj_tag(v___x_319_) == 0)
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
lean_inc(v___y_447_);
v___x_458_ = l_Lean_mkConst(v___x_457_, v___y_447_);
lean_inc_ref(v_type_428_);
v___x_459_ = l_Lean_mkApp3(v___x_458_, v_type_428_, v___y_441_, v_ofNatInst_449_);
v___x_460_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn(v___x_459_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
if (lean_obj_tag(v___x_460_) == 0)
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
lean_inc_ref(v___y_444_);
lean_inc(v_a_461_);
lean_inc_ref(v___y_445_);
lean_inc_ref(v___y_446_);
lean_inc_ref(v_inst_430_);
lean_inc(v_u_429_);
lean_inc_ref(v_type_428_);
lean_inc(v___y_440_);
v_mod_466_ = lean_alloc_ctor(0, 11, 1);
lean_ctor_set(v_mod_466_, 0, v___y_440_);
lean_ctor_set(v_mod_466_, 1, v_type_428_);
lean_ctor_set(v_mod_466_, 2, v_u_429_);
lean_ctor_set(v_mod_466_, 3, v_inst_430_);
lean_ctor_set(v_mod_466_, 4, v___y_446_);
lean_ctor_set(v_mod_466_, 5, v___y_445_);
lean_ctor_set(v_mod_466_, 6, v_a_461_);
lean_ctor_set(v_mod_466_, 7, v___y_444_);
lean_ctor_set(v_mod_466_, 8, v___x_465_);
lean_ctor_set(v_mod_466_, 9, v___x_465_);
lean_ctor_set(v_mod_466_, 10, v___x_465_);
lean_ctor_set_uint8(v_mod_466_, sizeof(void*)*11, v_integers_431_);
if (v_integers_431_ == 0)
{
lean_object* v___x_468_; 
lean_dec(v_a_461_);
lean_dec(v___y_447_);
lean_dec_ref(v___y_446_);
lean_dec_ref(v___y_445_);
lean_dec_ref(v___y_444_);
lean_dec(v___y_440_);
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
lean_inc_ref_n(v___y_442_, 2);
lean_inc_ref_n(v___y_448_, 2);
v___x_472_ = l_Lean_Name_mkStr4(v___y_448_, v___y_442_, v___x_470_, v___x_471_);
lean_inc_n(v___y_447_, 3);
v___x_473_ = l_Lean_mkConst(v___x_472_, v___y_447_);
lean_inc_ref(v_inst_430_);
lean_inc_ref_n(v_type_428_, 4);
v_group_474_ = l_Lean_mkAppB(v___x_473_, v_type_428_, v_inst_430_);
v___x_475_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__4));
v___x_476_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6));
v___x_477_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__8));
v___x_478_ = l_Lean_mkConst(v___x_477_, v___y_447_);
v___x_479_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__9));
v___x_480_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__10));
v___x_481_ = l_Lean_Name_mkStr4(v___y_448_, v___y_442_, v___x_479_, v___x_480_);
v___x_482_ = l_Lean_mkConst(v___x_481_, v___y_447_);
lean_inc_ref(v_group_474_);
v___x_483_ = l_Lean_mkAppB(v___x_482_, v_type_428_, v_group_474_);
v___x_484_ = l_Lean_mkAppB(v___x_478_, v_type_428_, v___x_483_);
lean_inc(v_u_429_);
v___x_485_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0(v_type_428_, v_u_429_, v___x_475_, v___x_476_, v___x_484_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
if (lean_obj_tag(v___x_485_) == 0)
{
lean_object* v_a_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; 
v_a_486_ = lean_ctor_get(v___x_485_, 0);
lean_inc(v_a_486_);
lean_dec_ref_known(v___x_485_, 1);
v___x_487_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__12));
v___x_488_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_489_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__15));
lean_inc_ref(v___y_442_);
lean_inc_ref(v___y_448_);
v___x_490_ = l_Lean_Name_mkStr4(v___y_448_, v___y_442_, v___x_479_, v___x_489_);
lean_inc(v___y_447_);
v___x_491_ = l_Lean_mkConst(v___x_490_, v___y_447_);
lean_inc_ref_n(v_type_428_, 2);
v___x_492_ = l_Lean_mkAppB(v___x_491_, v_type_428_, v_group_474_);
lean_inc(v_u_429_);
v___x_493_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__2(v_type_428_, v_u_429_, v___x_487_, v___x_488_, v___x_492_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
if (lean_obj_tag(v___x_493_) == 0)
{
lean_object* v_a_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; 
v_a_494_ = lean_ctor_get(v___x_493_, 0);
lean_inc(v_a_494_);
lean_dec_ref_known(v___x_493_, 1);
v___x_495_ = l_Lean_Int_mkType;
v___x_496_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__16));
lean_inc_ref(v___y_442_);
lean_inc_ref(v___y_448_);
v___x_497_ = l_Lean_Name_mkStr4(v___y_448_, v___y_442_, v___x_470_, v___x_496_);
v___x_498_ = l_Lean_mkConst(v___x_497_, v___y_447_);
lean_inc_ref(v_inst_430_);
lean_inc_ref_n(v_type_428_, 2);
v___x_499_ = l_Lean_mkAppB(v___x_498_, v_type_428_, v_inst_430_);
lean_inc(v_u_429_);
v___x_500_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1(v_u_429_, v_type_428_, v___x_495_, v___x_499_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
if (lean_obj_tag(v___x_500_) == 0)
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
lean_ctor_set(v___x_508_, 0, v___y_440_);
lean_ctor_set(v___x_508_, 1, v_type_428_);
lean_ctor_set(v___x_508_, 2, v_u_429_);
lean_ctor_set(v___x_508_, 3, v_inst_430_);
lean_ctor_set(v___x_508_, 4, v___y_446_);
lean_ctor_set(v___x_508_, 5, v___y_445_);
lean_ctor_set(v___x_508_, 6, v_a_461_);
lean_ctor_set(v___x_508_, 7, v___y_444_);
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
lean_dec_ref(v___y_446_);
lean_dec_ref(v___y_445_);
lean_dec_ref(v___y_444_);
lean_dec(v___y_440_);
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
lean_dec(v___y_447_);
lean_dec_ref(v___y_446_);
lean_dec_ref(v___y_445_);
lean_dec_ref(v___y_444_);
lean_dec(v___y_440_);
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
lean_dec(v___y_447_);
lean_dec_ref(v___y_446_);
lean_dec_ref(v___y_445_);
lean_dec_ref(v___y_444_);
lean_dec(v___y_440_);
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
lean_dec(v___y_447_);
lean_dec_ref(v___y_446_);
lean_dec_ref(v___y_445_);
lean_dec_ref(v___y_444_);
lean_dec(v___y_440_);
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
lean_inc_ref(v___y_549_);
v___x_561_ = l_Lean_Name_mkStr2(v___y_549_, v___x_560_);
lean_inc(v___y_551_);
v___x_562_ = l_Lean_mkConst(v___x_561_, v___y_551_);
lean_inc_ref(v_zeroInst_553_);
lean_inc_ref(v_type_428_);
v___x_563_ = l_Lean_mkAppB(v___x_562_, v_type_428_, v_zeroInst_553_);
v___x_564_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn(v___x_563_, v___y_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_);
if (lean_obj_tag(v___x_564_) == 0)
{
lean_object* v_a_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v_ofNatInst_x27_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v_a_565_ = lean_ctor_get(v___x_564_, 0);
lean_inc(v_a_565_);
lean_dec_ref_known(v___x_564_, 1);
v___x_566_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__18));
lean_inc_ref(v___y_549_);
v___x_567_ = l_Lean_Name_mkStr2(v___y_549_, v___x_566_);
lean_inc_n(v___y_551_, 2);
v___x_568_ = l_Lean_mkConst(v___x_567_, v___y_551_);
lean_inc_ref_n(v_type_428_, 2);
v_ofNatInst_x27_569_ = l_Lean_mkAppB(v___x_568_, v_type_428_, v_zeroInst_553_);
v___x_570_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__19));
v___x_571_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__20));
v___x_572_ = l_Lean_mkConst(v___x_571_, v___y_551_);
v___x_573_ = lean_unsigned_to_nat(0u);
v___x_574_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__21, &l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__21_once, _init_l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__21);
v___x_575_ = l_Lean_mkAppB(v___x_572_, v_type_428_, v___x_574_);
v___x_576_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_575_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_);
if (lean_obj_tag(v___x_576_) == 0)
{
lean_object* v_a_577_; 
v_a_577_ = lean_ctor_get(v___x_576_, 0);
lean_inc(v_a_577_);
lean_dec_ref_known(v___x_576_, 1);
if (lean_obj_tag(v_a_577_) == 0)
{
v___y_440_ = v___x_573_;
v___y_441_ = v___x_574_;
v___y_442_ = v___y_547_;
v___y_443_ = v___x_570_;
v___y_444_ = v_a_565_;
v___y_445_ = v___y_548_;
v___y_446_ = v___y_550_;
v___y_447_ = v___y_551_;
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
else
{
lean_object* v_val_578_; lean_object* v___x_579_; lean_object* v___x_580_; 
v_val_578_ = lean_ctor_get(v_a_577_, 0);
lean_inc_n(v_val_578_, 2);
lean_dec_ref_known(v_a_577_, 1);
v___x_579_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22));
v___x_580_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_579_, v_val_578_, v_ofNatInst_x27_569_, v___y_556_, v___y_557_, v___y_558_, v___y_559_);
if (lean_obj_tag(v___x_580_) == 0)
{
lean_dec_ref_known(v___x_580_, 1);
v___y_440_ = v___x_573_;
v___y_441_ = v___x_574_;
v___y_442_ = v___y_547_;
v___y_443_ = v___x_570_;
v___y_444_ = v_a_565_;
v___y_445_ = v___y_548_;
v___y_446_ = v___y_550_;
v___y_447_ = v___y_551_;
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
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec_ref(v___y_548_);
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
}
else
{
lean_object* v_a_589_; lean_object* v___x_591_; uint8_t v_isShared_592_; uint8_t v_isSharedCheck_596_; 
lean_dec_ref(v_ofNatInst_x27_569_);
lean_dec(v_a_565_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec_ref(v___y_548_);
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
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec_ref(v___y_548_);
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
if (lean_obj_tag(v___x_622_) == 0)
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
if (lean_obj_tag(v___x_628_) == 0)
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
if (lean_obj_tag(v___x_637_) == 0)
{
lean_object* v_a_638_; 
v_a_638_ = lean_ctor_get(v___x_637_, 0);
lean_inc(v_a_638_);
lean_dec_ref_known(v___x_637_, 1);
if (lean_obj_tag(v_a_638_) == 0)
{
v___y_547_ = v___x_608_;
v___y_548_ = v_a_629_;
v___y_549_ = v___x_633_;
v___y_550_ = v_a_623_;
v___y_551_ = v___x_611_;
v___y_552_ = v___x_607_;
v_zeroInst_553_ = v_zeroInst_x27_632_;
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
lean_object* v_val_639_; lean_object* v___x_640_; lean_object* v___x_641_; 
v_val_639_ = lean_ctor_get(v_a_638_, 0);
lean_inc_n(v_val_639_, 2);
lean_dec_ref_known(v_a_638_, 1);
v___x_640_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__43));
v___x_641_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_640_, v_val_639_, v_zeroInst_x27_632_, v___y_434_, v___y_435_, v___y_436_, v___y_437_);
if (lean_obj_tag(v___x_641_) == 0)
{
lean_dec_ref_known(v___x_641_, 1);
v___y_547_ = v___x_608_;
v___y_548_ = v_a_629_;
v___y_549_ = v___x_633_;
v___y_550_ = v_a_623_;
v___y_551_ = v___x_611_;
v___y_552_ = v___x_607_;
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
if (lean_obj_tag(v___x_717_) == 0)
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
if (lean_obj_tag(v___x_816_) == 0)
{
lean_object* v_a_817_; 
v_a_817_ = lean_ctor_get(v___x_816_, 0);
lean_inc(v_a_817_);
lean_dec_ref_known(v___x_816_, 1);
if (lean_obj_tag(v_a_817_) == 0)
{
lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; 
v___x_818_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__5));
v___x_819_ = l_Lean_mkConst(v___x_818_, v___x_813_);
lean_inc_ref(v_type_706_);
v___x_820_ = l_Lean_Expr_app___override(v___x_819_, v_type_706_);
v___x_821_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_820_, v_a_708_, v_a_709_, v_a_710_, v_a_711_, v_a_712_);
if (lean_obj_tag(v___x_821_) == 0)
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
else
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
if (lean_obj_tag(v___x_735_) == 0)
{
lean_object* v_a_736_; lean_object* v___x_737_; 
lean_dec_ref(v_type_706_);
v_a_736_ = lean_ctor_get(v___x_735_, 0);
lean_inc(v_a_736_);
lean_dec_ref_known(v___x_735_, 1);
v___x_737_ = l_Lean_Meta_Sym_Arith_getArithState___redArg(v___y_730_, v___y_733_);
if (lean_obj_tag(v___x_737_) == 0)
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
if (lean_obj_tag(v___x_743_) == 0)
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
if (lean_obj_tag(v___x_784_) == 0)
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
if (lean_obj_tag(v___x_787_) == 0)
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
if (lean_obj_tag(v_x_932_) == 0)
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
lean_object* v___x_944_; uint8_t v_isShared_945_; uint8_t v_isSharedCheck_983_; 
lean_inc_ref(v_es_937_);
v_isSharedCheck_983_ = !lean_is_exclusive(v_x_932_);
if (v_isSharedCheck_983_ == 0)
{
lean_object* v_unused_984_; 
v_unused_984_ = lean_ctor_get(v_x_932_, 0);
lean_dec(v_unused_984_);
v___x_944_ = v_x_932_;
v_isShared_945_ = v_isSharedCheck_983_;
goto v_resetjp_943_;
}
else
{
lean_dec(v_x_932_);
v___x_944_ = lean_box(0);
v_isShared_945_ = v_isSharedCheck_983_;
goto v_resetjp_943_;
}
v_resetjp_943_:
{
lean_object* v_v_946_; lean_object* v___x_947_; lean_object* v_xs_x27_948_; lean_object* v___y_950_; 
v_v_946_ = lean_array_fget(v_es_937_, v_j_940_);
v___x_947_ = lean_box(0);
v_xs_x27_948_ = lean_array_fset(v_es_937_, v_j_940_, v___x_947_);
switch(lean_obj_tag(v_v_946_))
{
case 0:
{
lean_object* v_key_955_; lean_object* v_val_956_; lean_object* v___x_958_; uint8_t v_isShared_959_; uint8_t v_isSharedCheck_968_; 
v_key_955_ = lean_ctor_get(v_v_946_, 0);
v_val_956_ = lean_ctor_get(v_v_946_, 1);
v_isSharedCheck_968_ = !lean_is_exclusive(v_v_946_);
if (v_isSharedCheck_968_ == 0)
{
v___x_958_ = v_v_946_;
v_isShared_959_ = v_isSharedCheck_968_;
goto v_resetjp_957_;
}
else
{
lean_inc(v_val_956_);
lean_inc(v_key_955_);
lean_dec(v_v_946_);
v___x_958_ = lean_box(0);
v_isShared_959_ = v_isSharedCheck_968_;
goto v_resetjp_957_;
}
v_resetjp_957_:
{
size_t v___x_960_; size_t v___x_961_; uint8_t v___x_962_; 
v___x_960_ = lean_ptr_addr(v_x_935_);
v___x_961_ = lean_ptr_addr(v_key_955_);
v___x_962_ = lean_usize_dec_eq(v___x_960_, v___x_961_);
if (v___x_962_ == 0)
{
lean_object* v___x_963_; lean_object* v___x_964_; 
lean_del_object(v___x_958_);
v___x_963_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_955_, v_val_956_, v_x_935_, v_x_936_);
v___x_964_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_964_, 0, v___x_963_);
v___y_950_ = v___x_964_;
goto v___jp_949_;
}
else
{
lean_object* v___x_966_; 
lean_dec(v_val_956_);
lean_dec(v_key_955_);
if (v_isShared_959_ == 0)
{
lean_ctor_set(v___x_958_, 1, v_x_936_);
lean_ctor_set(v___x_958_, 0, v_x_935_);
v___x_966_ = v___x_958_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v_x_935_);
lean_ctor_set(v_reuseFailAlloc_967_, 1, v_x_936_);
v___x_966_ = v_reuseFailAlloc_967_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
v___y_950_ = v___x_966_;
goto v___jp_949_;
}
}
}
}
case 1:
{
lean_object* v_node_969_; lean_object* v___x_971_; uint8_t v_isShared_972_; uint8_t v_isSharedCheck_981_; 
v_node_969_ = lean_ctor_get(v_v_946_, 0);
v_isSharedCheck_981_ = !lean_is_exclusive(v_v_946_);
if (v_isSharedCheck_981_ == 0)
{
v___x_971_ = v_v_946_;
v_isShared_972_ = v_isSharedCheck_981_;
goto v_resetjp_970_;
}
else
{
lean_inc(v_node_969_);
lean_dec(v_v_946_);
v___x_971_ = lean_box(0);
v_isShared_972_ = v_isSharedCheck_981_;
goto v_resetjp_970_;
}
v_resetjp_970_:
{
size_t v___x_973_; size_t v___x_974_; size_t v___x_975_; size_t v___x_976_; lean_object* v___x_977_; lean_object* v___x_979_; 
v___x_973_ = ((size_t)5ULL);
v___x_974_ = lean_usize_shift_right(v_x_933_, v___x_973_);
v___x_975_ = ((size_t)1ULL);
v___x_976_ = lean_usize_add(v_x_934_, v___x_975_);
v___x_977_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(v_node_969_, v___x_974_, v___x_976_, v_x_935_, v_x_936_);
if (v_isShared_972_ == 0)
{
lean_ctor_set(v___x_971_, 0, v___x_977_);
v___x_979_ = v___x_971_;
goto v_reusejp_978_;
}
else
{
lean_object* v_reuseFailAlloc_980_; 
v_reuseFailAlloc_980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_980_, 0, v___x_977_);
v___x_979_ = v_reuseFailAlloc_980_;
goto v_reusejp_978_;
}
v_reusejp_978_:
{
v___y_950_ = v___x_979_;
goto v___jp_949_;
}
}
}
default: 
{
lean_object* v___x_982_; 
v___x_982_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_982_, 0, v_x_935_);
lean_ctor_set(v___x_982_, 1, v_x_936_);
v___y_950_ = v___x_982_;
goto v___jp_949_;
}
}
v___jp_949_:
{
lean_object* v___x_951_; lean_object* v___x_953_; 
v___x_951_ = lean_array_fset(v_xs_x27_948_, v_j_940_, v___y_950_);
lean_dec(v_j_940_);
if (v_isShared_945_ == 0)
{
lean_ctor_set(v___x_944_, 0, v___x_951_);
v___x_953_ = v___x_944_;
goto v_reusejp_952_;
}
else
{
lean_object* v_reuseFailAlloc_954_; 
v_reuseFailAlloc_954_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_954_, 0, v___x_951_);
v___x_953_ = v_reuseFailAlloc_954_;
goto v_reusejp_952_;
}
v_reusejp_952_:
{
return v___x_953_;
}
}
}
}
}
else
{
lean_object* v_ks_985_; lean_object* v_vs_986_; lean_object* v___x_988_; uint8_t v_isShared_989_; uint8_t v_isSharedCheck_1004_; 
v_ks_985_ = lean_ctor_get(v_x_932_, 0);
v_vs_986_ = lean_ctor_get(v_x_932_, 1);
v_isSharedCheck_1004_ = !lean_is_exclusive(v_x_932_);
if (v_isSharedCheck_1004_ == 0)
{
v___x_988_ = v_x_932_;
v_isShared_989_ = v_isSharedCheck_1004_;
goto v_resetjp_987_;
}
else
{
lean_inc(v_vs_986_);
lean_inc(v_ks_985_);
lean_dec(v_x_932_);
v___x_988_ = lean_box(0);
v_isShared_989_ = v_isSharedCheck_1004_;
goto v_resetjp_987_;
}
v_resetjp_987_:
{
lean_object* v___x_991_; 
if (v_isShared_989_ == 0)
{
v___x_991_ = v___x_988_;
goto v_reusejp_990_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v_ks_985_);
lean_ctor_set(v_reuseFailAlloc_1003_, 1, v_vs_986_);
v___x_991_ = v_reuseFailAlloc_1003_;
goto v_reusejp_990_;
}
v_reusejp_990_:
{
lean_object* v_newNode_992_; size_t v___x_993_; uint8_t v___x_994_; 
v_newNode_992_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4___redArg(v___x_991_, v_x_935_, v_x_936_);
v___x_993_ = ((size_t)7ULL);
v___x_994_ = lean_usize_dec_le(v___x_993_, v_x_934_);
if (v___x_994_ == 0)
{
lean_object* v___x_995_; lean_object* v___x_996_; uint8_t v___x_997_; 
v___x_995_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_992_);
v___x_996_ = lean_unsigned_to_nat(4u);
v___x_997_ = lean_nat_dec_lt(v___x_995_, v___x_996_);
lean_dec(v___x_995_);
if (v___x_997_ == 0)
{
lean_object* v_ks_998_; lean_object* v_vs_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; 
v_ks_998_ = lean_ctor_get(v_newNode_992_, 0);
lean_inc_ref(v_ks_998_);
v_vs_999_ = lean_ctor_get(v_newNode_992_, 1);
lean_inc_ref(v_vs_999_);
lean_dec_ref(v_newNode_992_);
v___x_1000_ = lean_unsigned_to_nat(0u);
v___x_1001_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg___closed__0);
v___x_1002_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___redArg(v_x_934_, v_ks_998_, v_vs_999_, v___x_1000_, v___x_1001_);
lean_dec_ref(v_vs_999_);
lean_dec_ref(v_ks_998_);
return v___x_1002_;
}
else
{
return v_newNode_992_;
}
}
else
{
return v_newNode_992_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___redArg(size_t v_depth_1005_, lean_object* v_keys_1006_, lean_object* v_vals_1007_, lean_object* v_i_1008_, lean_object* v_entries_1009_){
_start:
{
lean_object* v___x_1010_; uint8_t v___x_1011_; 
v___x_1010_ = lean_array_get_size(v_keys_1006_);
v___x_1011_ = lean_nat_dec_lt(v_i_1008_, v___x_1010_);
if (v___x_1011_ == 0)
{
lean_dec(v_i_1008_);
return v_entries_1009_;
}
else
{
lean_object* v_k_1012_; lean_object* v_v_1013_; size_t v___x_1014_; size_t v___x_1015_; size_t v___x_1016_; uint64_t v___x_1017_; size_t v_h_1018_; size_t v___x_1019_; lean_object* v___x_1020_; size_t v___x_1021_; size_t v___x_1022_; size_t v___x_1023_; size_t v_h_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; 
v_k_1012_ = lean_array_fget_borrowed(v_keys_1006_, v_i_1008_);
v_v_1013_ = lean_array_fget_borrowed(v_vals_1007_, v_i_1008_);
v___x_1014_ = lean_ptr_addr(v_k_1012_);
v___x_1015_ = ((size_t)3ULL);
v___x_1016_ = lean_usize_shift_right(v___x_1014_, v___x_1015_);
v___x_1017_ = lean_usize_to_uint64(v___x_1016_);
v_h_1018_ = lean_uint64_to_usize(v___x_1017_);
v___x_1019_ = ((size_t)5ULL);
v___x_1020_ = lean_unsigned_to_nat(1u);
v___x_1021_ = ((size_t)1ULL);
v___x_1022_ = lean_usize_sub(v_depth_1005_, v___x_1021_);
v___x_1023_ = lean_usize_mul(v___x_1019_, v___x_1022_);
v_h_1024_ = lean_usize_shift_right(v_h_1018_, v___x_1023_);
v___x_1025_ = lean_nat_add(v_i_1008_, v___x_1020_);
lean_dec(v_i_1008_);
lean_inc(v_v_1013_);
lean_inc(v_k_1012_);
v___x_1026_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(v_entries_1009_, v_h_1024_, v_depth_1005_, v_k_1012_, v_v_1013_);
v_i_1008_ = v___x_1025_;
v_entries_1009_ = v___x_1026_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_1028_, lean_object* v_keys_1029_, lean_object* v_vals_1030_, lean_object* v_i_1031_, lean_object* v_entries_1032_){
_start:
{
size_t v_depth_boxed_1033_; lean_object* v_res_1034_; 
v_depth_boxed_1033_ = lean_unbox_usize(v_depth_1028_);
lean_dec(v_depth_1028_);
v_res_1034_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___redArg(v_depth_boxed_1033_, v_keys_1029_, v_vals_1030_, v_i_1031_, v_entries_1032_);
lean_dec_ref(v_vals_1030_);
lean_dec_ref(v_keys_1029_);
return v_res_1034_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg___boxed(lean_object* v_x_1035_, lean_object* v_x_1036_, lean_object* v_x_1037_, lean_object* v_x_1038_, lean_object* v_x_1039_){
_start:
{
size_t v_x_1824__boxed_1040_; size_t v_x_1825__boxed_1041_; lean_object* v_res_1042_; 
v_x_1824__boxed_1040_ = lean_unbox_usize(v_x_1036_);
lean_dec(v_x_1036_);
v_x_1825__boxed_1041_ = lean_unbox_usize(v_x_1037_);
lean_dec(v_x_1037_);
v_res_1042_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(v_x_1035_, v_x_1824__boxed_1040_, v_x_1825__boxed_1041_, v_x_1038_, v_x_1039_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1___redArg(lean_object* v_x_1043_, lean_object* v_x_1044_, lean_object* v_x_1045_){
_start:
{
size_t v___x_1046_; size_t v___x_1047_; size_t v___x_1048_; uint64_t v___x_1049_; size_t v___x_1050_; size_t v___x_1051_; lean_object* v___x_1052_; 
v___x_1046_ = lean_ptr_addr(v_x_1044_);
v___x_1047_ = ((size_t)3ULL);
v___x_1048_ = lean_usize_shift_right(v___x_1046_, v___x_1047_);
v___x_1049_ = lean_usize_to_uint64(v___x_1048_);
v___x_1050_ = lean_uint64_to_usize(v___x_1049_);
v___x_1051_ = ((size_t)1ULL);
v___x_1052_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(v_x_1043_, v___x_1050_, v___x_1051_, v_x_1044_, v_x_1045_);
return v___x_1052_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classifyModule_x3f___lam__0(lean_object* v_type_1053_, lean_object* v_a_1054_, lean_object* v_s_1055_){
_start:
{
lean_object* v_exp_1056_; lean_object* v_rings_1057_; lean_object* v_semirings_1058_; lean_object* v_ncRings_1059_; lean_object* v_ncSemirings_1060_; lean_object* v_typeClassify_1061_; lean_object* v_orders_1062_; lean_object* v_typeOrderClassify_1063_; lean_object* v_modules_1064_; lean_object* v_typeModuleClassify_1065_; lean_object* v___x_1067_; uint8_t v_isShared_1068_; uint8_t v_isSharedCheck_1073_; 
v_exp_1056_ = lean_ctor_get(v_s_1055_, 0);
v_rings_1057_ = lean_ctor_get(v_s_1055_, 1);
v_semirings_1058_ = lean_ctor_get(v_s_1055_, 2);
v_ncRings_1059_ = lean_ctor_get(v_s_1055_, 3);
v_ncSemirings_1060_ = lean_ctor_get(v_s_1055_, 4);
v_typeClassify_1061_ = lean_ctor_get(v_s_1055_, 5);
v_orders_1062_ = lean_ctor_get(v_s_1055_, 6);
v_typeOrderClassify_1063_ = lean_ctor_get(v_s_1055_, 7);
v_modules_1064_ = lean_ctor_get(v_s_1055_, 8);
v_typeModuleClassify_1065_ = lean_ctor_get(v_s_1055_, 9);
v_isSharedCheck_1073_ = !lean_is_exclusive(v_s_1055_);
if (v_isSharedCheck_1073_ == 0)
{
v___x_1067_ = v_s_1055_;
v_isShared_1068_ = v_isSharedCheck_1073_;
goto v_resetjp_1066_;
}
else
{
lean_inc(v_typeModuleClassify_1065_);
lean_inc(v_modules_1064_);
lean_inc(v_typeOrderClassify_1063_);
lean_inc(v_orders_1062_);
lean_inc(v_typeClassify_1061_);
lean_inc(v_ncSemirings_1060_);
lean_inc(v_ncRings_1059_);
lean_inc(v_semirings_1058_);
lean_inc(v_rings_1057_);
lean_inc(v_exp_1056_);
lean_dec(v_s_1055_);
v___x_1067_ = lean_box(0);
v_isShared_1068_ = v_isSharedCheck_1073_;
goto v_resetjp_1066_;
}
v_resetjp_1066_:
{
lean_object* v___x_1069_; lean_object* v___x_1071_; 
v___x_1069_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1___redArg(v_typeModuleClassify_1065_, v_type_1053_, v_a_1054_);
if (v_isShared_1068_ == 0)
{
lean_ctor_set(v___x_1067_, 9, v___x_1069_);
v___x_1071_ = v___x_1067_;
goto v_reusejp_1070_;
}
else
{
lean_object* v_reuseFailAlloc_1072_; 
v_reuseFailAlloc_1072_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1072_, 0, v_exp_1056_);
lean_ctor_set(v_reuseFailAlloc_1072_, 1, v_rings_1057_);
lean_ctor_set(v_reuseFailAlloc_1072_, 2, v_semirings_1058_);
lean_ctor_set(v_reuseFailAlloc_1072_, 3, v_ncRings_1059_);
lean_ctor_set(v_reuseFailAlloc_1072_, 4, v_ncSemirings_1060_);
lean_ctor_set(v_reuseFailAlloc_1072_, 5, v_typeClassify_1061_);
lean_ctor_set(v_reuseFailAlloc_1072_, 6, v_orders_1062_);
lean_ctor_set(v_reuseFailAlloc_1072_, 7, v_typeOrderClassify_1063_);
lean_ctor_set(v_reuseFailAlloc_1072_, 8, v_modules_1064_);
lean_ctor_set(v_reuseFailAlloc_1072_, 9, v___x_1069_);
v___x_1071_ = v_reuseFailAlloc_1072_;
goto v_reusejp_1070_;
}
v_reusejp_1070_:
{
return v___x_1071_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1074_, lean_object* v_vals_1075_, lean_object* v_i_1076_, lean_object* v_k_1077_){
_start:
{
lean_object* v___x_1078_; uint8_t v___x_1079_; 
v___x_1078_ = lean_array_get_size(v_keys_1074_);
v___x_1079_ = lean_nat_dec_lt(v_i_1076_, v___x_1078_);
if (v___x_1079_ == 0)
{
lean_object* v___x_1080_; 
lean_dec(v_i_1076_);
v___x_1080_ = lean_box(0);
return v___x_1080_;
}
else
{
lean_object* v_k_x27_1081_; size_t v___x_1082_; size_t v___x_1083_; uint8_t v___x_1084_; 
v_k_x27_1081_ = lean_array_fget_borrowed(v_keys_1074_, v_i_1076_);
v___x_1082_ = lean_ptr_addr(v_k_1077_);
v___x_1083_ = lean_ptr_addr(v_k_x27_1081_);
v___x_1084_ = lean_usize_dec_eq(v___x_1082_, v___x_1083_);
if (v___x_1084_ == 0)
{
lean_object* v___x_1085_; lean_object* v___x_1086_; 
v___x_1085_ = lean_unsigned_to_nat(1u);
v___x_1086_ = lean_nat_add(v_i_1076_, v___x_1085_);
lean_dec(v_i_1076_);
v_i_1076_ = v___x_1086_;
goto _start;
}
else
{
lean_object* v___x_1088_; lean_object* v___x_1089_; 
v___x_1088_ = lean_array_fget_borrowed(v_vals_1075_, v_i_1076_);
lean_dec(v_i_1076_);
lean_inc(v___x_1088_);
v___x_1089_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1088_);
return v___x_1089_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1090_, lean_object* v_vals_1091_, lean_object* v_i_1092_, lean_object* v_k_1093_){
_start:
{
lean_object* v_res_1094_; 
v_res_1094_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1090_, v_vals_1091_, v_i_1092_, v_k_1093_);
lean_dec_ref(v_k_1093_);
lean_dec_ref(v_vals_1091_);
lean_dec_ref(v_keys_1090_);
return v_res_1094_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg(lean_object* v_x_1095_, size_t v_x_1096_, lean_object* v_x_1097_){
_start:
{
if (lean_obj_tag(v_x_1095_) == 0)
{
lean_object* v_es_1098_; lean_object* v___x_1099_; size_t v___x_1100_; size_t v___x_1101_; lean_object* v_j_1102_; lean_object* v___x_1103_; 
v_es_1098_ = lean_ctor_get(v_x_1095_, 0);
v___x_1099_ = lean_box(2);
v___x_1100_ = ((size_t)31ULL);
v___x_1101_ = lean_usize_land(v_x_1096_, v___x_1100_);
v_j_1102_ = lean_usize_to_nat(v___x_1101_);
v___x_1103_ = lean_array_get_borrowed(v___x_1099_, v_es_1098_, v_j_1102_);
lean_dec(v_j_1102_);
switch(lean_obj_tag(v___x_1103_))
{
case 0:
{
lean_object* v_key_1104_; lean_object* v_val_1105_; size_t v___x_1106_; size_t v___x_1107_; uint8_t v___x_1108_; 
v_key_1104_ = lean_ctor_get(v___x_1103_, 0);
v_val_1105_ = lean_ctor_get(v___x_1103_, 1);
v___x_1106_ = lean_ptr_addr(v_x_1097_);
v___x_1107_ = lean_ptr_addr(v_key_1104_);
v___x_1108_ = lean_usize_dec_eq(v___x_1106_, v___x_1107_);
if (v___x_1108_ == 0)
{
lean_object* v___x_1109_; 
v___x_1109_ = lean_box(0);
return v___x_1109_;
}
else
{
lean_object* v___x_1110_; 
lean_inc(v_val_1105_);
v___x_1110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1110_, 0, v_val_1105_);
return v___x_1110_;
}
}
case 1:
{
lean_object* v_node_1111_; size_t v___x_1112_; size_t v___x_1113_; 
v_node_1111_ = lean_ctor_get(v___x_1103_, 0);
v___x_1112_ = ((size_t)5ULL);
v___x_1113_ = lean_usize_shift_right(v_x_1096_, v___x_1112_);
v_x_1095_ = v_node_1111_;
v_x_1096_ = v___x_1113_;
goto _start;
}
default: 
{
lean_object* v___x_1115_; 
v___x_1115_ = lean_box(0);
return v___x_1115_;
}
}
}
else
{
lean_object* v_ks_1116_; lean_object* v_vs_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; 
v_ks_1116_ = lean_ctor_get(v_x_1095_, 0);
v_vs_1117_ = lean_ctor_get(v_x_1095_, 1);
v___x_1118_ = lean_unsigned_to_nat(0u);
v___x_1119_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg(v_ks_1116_, v_vs_1117_, v___x_1118_, v_x_1097_);
return v___x_1119_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_1120_, lean_object* v_x_1121_, lean_object* v_x_1122_){
_start:
{
size_t v_x_2043__boxed_1123_; lean_object* v_res_1124_; 
v_x_2043__boxed_1123_ = lean_unbox_usize(v_x_1121_);
lean_dec(v_x_1121_);
v_res_1124_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg(v_x_1120_, v_x_2043__boxed_1123_, v_x_1122_);
lean_dec_ref(v_x_1122_);
lean_dec_ref(v_x_1120_);
return v_res_1124_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg(lean_object* v_x_1125_, lean_object* v_x_1126_){
_start:
{
size_t v___x_1127_; size_t v___x_1128_; size_t v___x_1129_; uint64_t v___x_1130_; size_t v___x_1131_; lean_object* v___x_1132_; 
v___x_1127_ = lean_ptr_addr(v_x_1126_);
v___x_1128_ = ((size_t)3ULL);
v___x_1129_ = lean_usize_shift_right(v___x_1127_, v___x_1128_);
v___x_1130_ = lean_usize_to_uint64(v___x_1129_);
v___x_1131_ = lean_uint64_to_usize(v___x_1130_);
v___x_1132_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg(v_x_1125_, v___x_1131_, v_x_1126_);
return v___x_1132_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg___boxed(lean_object* v_x_1133_, lean_object* v_x_1134_){
_start:
{
lean_object* v_res_1135_; 
v_res_1135_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg(v_x_1133_, v_x_1134_);
lean_dec_ref(v_x_1134_);
lean_dec_ref(v_x_1133_);
return v_res_1135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classifyModule_x3f(lean_object* v_type_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_, lean_object* v_a_1142_){
_start:
{
lean_object* v___x_1144_; 
v___x_1144_ = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_1138_, v_a_1141_);
if (lean_obj_tag(v___x_1144_) == 0)
{
lean_object* v_a_1145_; lean_object* v___x_1147_; uint8_t v_isShared_1148_; uint8_t v_isSharedCheck_1176_; 
v_a_1145_ = lean_ctor_get(v___x_1144_, 0);
v_isSharedCheck_1176_ = !lean_is_exclusive(v___x_1144_);
if (v_isSharedCheck_1176_ == 0)
{
v___x_1147_ = v___x_1144_;
v_isShared_1148_ = v_isSharedCheck_1176_;
goto v_resetjp_1146_;
}
else
{
lean_inc(v_a_1145_);
lean_dec(v___x_1144_);
v___x_1147_ = lean_box(0);
v_isShared_1148_ = v_isSharedCheck_1176_;
goto v_resetjp_1146_;
}
v_resetjp_1146_:
{
lean_object* v_typeModuleClassify_1149_; lean_object* v___x_1150_; 
v_typeModuleClassify_1149_ = lean_ctor_get(v_a_1145_, 9);
lean_inc_ref(v_typeModuleClassify_1149_);
lean_dec(v_a_1145_);
v___x_1150_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg(v_typeModuleClassify_1149_, v_type_1136_);
lean_dec_ref(v_typeModuleClassify_1149_);
if (lean_obj_tag(v___x_1150_) == 1)
{
lean_object* v_val_1151_; lean_object* v___x_1153_; 
lean_dec_ref(v_type_1136_);
v_val_1151_ = lean_ctor_get(v___x_1150_, 0);
lean_inc(v_val_1151_);
lean_dec_ref_known(v___x_1150_, 1);
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 0, v_val_1151_);
v___x_1153_ = v___x_1147_;
goto v_reusejp_1152_;
}
else
{
lean_object* v_reuseFailAlloc_1154_; 
v_reuseFailAlloc_1154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1154_, 0, v_val_1151_);
v___x_1153_ = v_reuseFailAlloc_1154_;
goto v_reusejp_1152_;
}
v_reusejp_1152_:
{
return v___x_1153_;
}
}
else
{
lean_object* v___x_1155_; 
lean_dec(v___x_1150_);
lean_del_object(v___x_1147_);
lean_inc_ref(v_type_1136_);
v___x_1155_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f(v_type_1136_, v_a_1137_, v_a_1138_, v_a_1139_, v_a_1140_, v_a_1141_, v_a_1142_);
if (lean_obj_tag(v___x_1155_) == 0)
{
lean_object* v_a_1156_; lean_object* v___f_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; 
v_a_1156_ = lean_ctor_get(v___x_1155_, 0);
lean_inc_n(v_a_1156_, 2);
lean_dec_ref_known(v___x_1155_, 1);
v___f_1157_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_classifyModule_x3f___lam__0), 3, 2);
lean_closure_set(v___f_1157_, 0, v_type_1136_);
lean_closure_set(v___f_1157_, 1, v_a_1156_);
v___x_1158_ = l_Lean_Meta_Sym_Arith_arithExt;
v___x_1159_ = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_1158_, v___f_1157_, v_a_1138_);
if (lean_obj_tag(v___x_1159_) == 0)
{
lean_object* v___x_1161_; uint8_t v_isShared_1162_; uint8_t v_isSharedCheck_1166_; 
v_isSharedCheck_1166_ = !lean_is_exclusive(v___x_1159_);
if (v_isSharedCheck_1166_ == 0)
{
lean_object* v_unused_1167_; 
v_unused_1167_ = lean_ctor_get(v___x_1159_, 0);
lean_dec(v_unused_1167_);
v___x_1161_ = v___x_1159_;
v_isShared_1162_ = v_isSharedCheck_1166_;
goto v_resetjp_1160_;
}
else
{
lean_dec(v___x_1159_);
v___x_1161_ = lean_box(0);
v_isShared_1162_ = v_isSharedCheck_1166_;
goto v_resetjp_1160_;
}
v_resetjp_1160_:
{
lean_object* v___x_1164_; 
if (v_isShared_1162_ == 0)
{
lean_ctor_set(v___x_1161_, 0, v_a_1156_);
v___x_1164_ = v___x_1161_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1165_; 
v_reuseFailAlloc_1165_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1165_, 0, v_a_1156_);
v___x_1164_ = v_reuseFailAlloc_1165_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
return v___x_1164_;
}
}
}
else
{
lean_object* v_a_1168_; lean_object* v___x_1170_; uint8_t v_isShared_1171_; uint8_t v_isSharedCheck_1175_; 
lean_dec(v_a_1156_);
v_a_1168_ = lean_ctor_get(v___x_1159_, 0);
v_isSharedCheck_1175_ = !lean_is_exclusive(v___x_1159_);
if (v_isSharedCheck_1175_ == 0)
{
v___x_1170_ = v___x_1159_;
v_isShared_1171_ = v_isSharedCheck_1175_;
goto v_resetjp_1169_;
}
else
{
lean_inc(v_a_1168_);
lean_dec(v___x_1159_);
v___x_1170_ = lean_box(0);
v_isShared_1171_ = v_isSharedCheck_1175_;
goto v_resetjp_1169_;
}
v_resetjp_1169_:
{
lean_object* v___x_1173_; 
if (v_isShared_1171_ == 0)
{
v___x_1173_ = v___x_1170_;
goto v_reusejp_1172_;
}
else
{
lean_object* v_reuseFailAlloc_1174_; 
v_reuseFailAlloc_1174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1174_, 0, v_a_1168_);
v___x_1173_ = v_reuseFailAlloc_1174_;
goto v_reusejp_1172_;
}
v_reusejp_1172_:
{
return v___x_1173_;
}
}
}
}
else
{
lean_dec_ref(v_type_1136_);
return v___x_1155_;
}
}
}
}
else
{
lean_object* v_a_1177_; lean_object* v___x_1179_; uint8_t v_isShared_1180_; uint8_t v_isSharedCheck_1184_; 
lean_dec_ref(v_type_1136_);
v_a_1177_ = lean_ctor_get(v___x_1144_, 0);
v_isSharedCheck_1184_ = !lean_is_exclusive(v___x_1144_);
if (v_isSharedCheck_1184_ == 0)
{
v___x_1179_ = v___x_1144_;
v_isShared_1180_ = v_isSharedCheck_1184_;
goto v_resetjp_1178_;
}
else
{
lean_inc(v_a_1177_);
lean_dec(v___x_1144_);
v___x_1179_ = lean_box(0);
v_isShared_1180_ = v_isSharedCheck_1184_;
goto v_resetjp_1178_;
}
v_resetjp_1178_:
{
lean_object* v___x_1182_; 
if (v_isShared_1180_ == 0)
{
v___x_1182_ = v___x_1179_;
goto v_reusejp_1181_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v_a_1177_);
v___x_1182_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1181_;
}
v_reusejp_1181_:
{
return v___x_1182_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classifyModule_x3f___boxed(lean_object* v_type_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_){
_start:
{
lean_object* v_res_1193_; 
v_res_1193_ = l_Lean_Meta_Sym_Arith_classifyModule_x3f(v_type_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
lean_dec(v_a_1191_);
lean_dec_ref(v_a_1190_);
lean_dec(v_a_1189_);
lean_dec_ref(v_a_1188_);
lean_dec(v_a_1187_);
lean_dec_ref(v_a_1186_);
return v_res_1193_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0(lean_object* v_00_u03b2_1194_, lean_object* v_x_1195_, lean_object* v_x_1196_){
_start:
{
lean_object* v___x_1197_; 
v___x_1197_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg(v_x_1195_, v_x_1196_);
return v___x_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___boxed(lean_object* v_00_u03b2_1198_, lean_object* v_x_1199_, lean_object* v_x_1200_){
_start:
{
lean_object* v_res_1201_; 
v_res_1201_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0(v_00_u03b2_1198_, v_x_1199_, v_x_1200_);
lean_dec_ref(v_x_1200_);
lean_dec_ref(v_x_1199_);
return v_res_1201_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1(lean_object* v_00_u03b2_1202_, lean_object* v_x_1203_, lean_object* v_x_1204_, lean_object* v_x_1205_){
_start:
{
lean_object* v___x_1206_; 
v___x_1206_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1___redArg(v_x_1203_, v_x_1204_, v_x_1205_);
return v___x_1206_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0(lean_object* v_00_u03b2_1207_, lean_object* v_x_1208_, size_t v_x_1209_, lean_object* v_x_1210_){
_start:
{
lean_object* v___x_1211_; 
v___x_1211_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg(v_x_1208_, v_x_1209_, v_x_1210_);
return v___x_1211_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1212_, lean_object* v_x_1213_, lean_object* v_x_1214_, lean_object* v_x_1215_){
_start:
{
size_t v_x_2213__boxed_1216_; lean_object* v_res_1217_; 
v_x_2213__boxed_1216_ = lean_unbox_usize(v_x_1214_);
lean_dec(v_x_1214_);
v_res_1217_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0(v_00_u03b2_1212_, v_x_1213_, v_x_2213__boxed_1216_, v_x_1215_);
lean_dec_ref(v_x_1215_);
lean_dec_ref(v_x_1213_);
return v_res_1217_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2(lean_object* v_00_u03b2_1218_, lean_object* v_x_1219_, size_t v_x_1220_, size_t v_x_1221_, lean_object* v_x_1222_, lean_object* v_x_1223_){
_start:
{
lean_object* v___x_1224_; 
v___x_1224_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(v_x_1219_, v_x_1220_, v_x_1221_, v_x_1222_, v_x_1223_);
return v___x_1224_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1225_, lean_object* v_x_1226_, lean_object* v_x_1227_, lean_object* v_x_1228_, lean_object* v_x_1229_, lean_object* v_x_1230_){
_start:
{
size_t v_x_2224__boxed_1231_; size_t v_x_2225__boxed_1232_; lean_object* v_res_1233_; 
v_x_2224__boxed_1231_ = lean_unbox_usize(v_x_1227_);
lean_dec(v_x_1227_);
v_x_2225__boxed_1232_ = lean_unbox_usize(v_x_1228_);
lean_dec(v_x_1228_);
v_res_1233_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2(v_00_u03b2_1225_, v_x_1226_, v_x_2224__boxed_1231_, v_x_2225__boxed_1232_, v_x_1229_, v_x_1230_);
return v_res_1233_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1234_, lean_object* v_keys_1235_, lean_object* v_vals_1236_, lean_object* v_heq_1237_, lean_object* v_i_1238_, lean_object* v_k_1239_){
_start:
{
lean_object* v___x_1240_; 
v___x_1240_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1235_, v_vals_1236_, v_i_1238_, v_k_1239_);
return v___x_1240_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1241_, lean_object* v_keys_1242_, lean_object* v_vals_1243_, lean_object* v_heq_1244_, lean_object* v_i_1245_, lean_object* v_k_1246_){
_start:
{
lean_object* v_res_1247_; 
v_res_1247_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1(v_00_u03b2_1241_, v_keys_1242_, v_vals_1243_, v_heq_1244_, v_i_1245_, v_k_1246_);
lean_dec_ref(v_k_1246_);
lean_dec_ref(v_vals_1243_);
lean_dec_ref(v_keys_1242_);
return v_res_1247_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1248_, lean_object* v_n_1249_, lean_object* v_k_1250_, lean_object* v_v_1251_){
_start:
{
lean_object* v___x_1252_; 
v___x_1252_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4___redArg(v_n_1249_, v_k_1250_, v_v_1251_);
return v___x_1252_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_1253_, size_t v_depth_1254_, lean_object* v_keys_1255_, lean_object* v_vals_1256_, lean_object* v_heq_1257_, lean_object* v_i_1258_, lean_object* v_entries_1259_){
_start:
{
lean_object* v___x_1260_; 
v___x_1260_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___redArg(v_depth_1254_, v_keys_1255_, v_vals_1256_, v_i_1258_, v_entries_1259_);
return v___x_1260_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1261_, lean_object* v_depth_1262_, lean_object* v_keys_1263_, lean_object* v_vals_1264_, lean_object* v_heq_1265_, lean_object* v_i_1266_, lean_object* v_entries_1267_){
_start:
{
size_t v_depth_boxed_1268_; lean_object* v_res_1269_; 
v_depth_boxed_1268_ = lean_unbox_usize(v_depth_1262_);
lean_dec(v_depth_1262_);
v_res_1269_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5(v_00_u03b2_1261_, v_depth_boxed_1268_, v_keys_1263_, v_vals_1264_, v_heq_1265_, v_i_1266_, v_entries_1267_);
lean_dec_ref(v_vals_1264_);
lean_dec_ref(v_keys_1263_);
return v_res_1269_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_1270_, lean_object* v_x_1271_, lean_object* v_x_1272_, lean_object* v_x_1273_, lean_object* v_x_1274_){
_start:
{
lean_object* v___x_1275_; 
v___x_1275_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4_spec__5___redArg(v_x_1271_, v_x_1272_, v_x_1273_, v_x_1274_);
return v___x_1275_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength(lean_object* v_x_1276_){
_start:
{
if (lean_obj_tag(v_x_1276_) == 0)
{
lean_object* v___x_1277_; 
v___x_1277_ = lean_unsigned_to_nat(0u);
return v___x_1277_;
}
else
{
lean_object* v_p_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; 
v_p_1278_ = lean_ctor_get(v_x_1276_, 2);
v___x_1279_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength(v_p_1278_);
v___x_1280_ = lean_unsigned_to_nat(1u);
v___x_1281_ = lean_nat_add(v___x_1279_, v___x_1280_);
lean_dec(v___x_1279_);
return v___x_1281_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength___boxed(lean_object* v_x_1282_){
_start:
{
lean_object* v_res_1283_; 
v_res_1283_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength(v_x_1282_);
lean_dec(v_x_1282_);
return v_res_1283_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults(lean_object* v_e_1292_, lean_object* v_e_u2081_1293_, lean_object* v_r_u2081_1294_, lean_object* v_r_u2082_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_){
_start:
{
if (lean_obj_tag(v_r_u2081_1294_) == 0)
{
lean_dec_ref(v_e_u2081_1293_);
lean_dec_ref(v_e_1292_);
if (lean_obj_tag(v_r_u2082_1295_) == 0)
{
uint8_t v_contextDependent_1303_; uint8_t v_done_1304_; uint8_t v_contextDependent_1305_; lean_object* v___x_1307_; uint8_t v_isShared_1308_; uint8_t v_isSharedCheck_1315_; 
v_contextDependent_1303_ = lean_ctor_get_uint8(v_r_u2081_1294_, 1);
lean_dec_ref_known(v_r_u2081_1294_, 0);
v_done_1304_ = lean_ctor_get_uint8(v_r_u2082_1295_, 0);
v_contextDependent_1305_ = lean_ctor_get_uint8(v_r_u2082_1295_, 1);
v_isSharedCheck_1315_ = !lean_is_exclusive(v_r_u2082_1295_);
if (v_isSharedCheck_1315_ == 0)
{
v___x_1307_ = v_r_u2082_1295_;
v_isShared_1308_ = v_isSharedCheck_1315_;
goto v_resetjp_1306_;
}
else
{
lean_dec(v_r_u2082_1295_);
v___x_1307_ = lean_box(0);
v_isShared_1308_ = v_isSharedCheck_1315_;
goto v_resetjp_1306_;
}
v_resetjp_1306_:
{
uint8_t v___y_1310_; 
if (v_contextDependent_1303_ == 0)
{
v___y_1310_ = v_contextDependent_1305_;
goto v___jp_1309_;
}
else
{
v___y_1310_ = v_contextDependent_1303_;
goto v___jp_1309_;
}
v___jp_1309_:
{
lean_object* v___x_1312_; 
if (v_isShared_1308_ == 0)
{
v___x_1312_ = v___x_1307_;
goto v_reusejp_1311_;
}
else
{
lean_object* v_reuseFailAlloc_1314_; 
v_reuseFailAlloc_1314_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v_reuseFailAlloc_1314_, 0, v_done_1304_);
v___x_1312_ = v_reuseFailAlloc_1314_;
goto v_reusejp_1311_;
}
v_reusejp_1311_:
{
lean_object* v___x_1313_; 
lean_ctor_set_uint8(v___x_1312_, 1, v___y_1310_);
v___x_1313_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1313_, 0, v___x_1312_);
return v___x_1313_;
}
}
}
}
else
{
uint8_t v_contextDependent_1316_; lean_object* v_e_x27_1317_; lean_object* v_proof_1318_; uint8_t v_done_1319_; uint8_t v_contextDependent_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1330_; 
v_contextDependent_1316_ = lean_ctor_get_uint8(v_r_u2081_1294_, 1);
lean_dec_ref_known(v_r_u2081_1294_, 0);
v_e_x27_1317_ = lean_ctor_get(v_r_u2082_1295_, 0);
v_proof_1318_ = lean_ctor_get(v_r_u2082_1295_, 1);
v_done_1319_ = lean_ctor_get_uint8(v_r_u2082_1295_, sizeof(void*)*2);
v_contextDependent_1320_ = lean_ctor_get_uint8(v_r_u2082_1295_, sizeof(void*)*2 + 1);
v_isSharedCheck_1330_ = !lean_is_exclusive(v_r_u2082_1295_);
if (v_isSharedCheck_1330_ == 0)
{
v___x_1322_ = v_r_u2082_1295_;
v_isShared_1323_ = v_isSharedCheck_1330_;
goto v_resetjp_1321_;
}
else
{
lean_inc(v_proof_1318_);
lean_inc(v_e_x27_1317_);
lean_dec(v_r_u2082_1295_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1330_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
uint8_t v___y_1325_; 
if (v_contextDependent_1316_ == 0)
{
v___y_1325_ = v_contextDependent_1320_;
goto v___jp_1324_;
}
else
{
v___y_1325_ = v_contextDependent_1316_;
goto v___jp_1324_;
}
v___jp_1324_:
{
lean_object* v___x_1327_; 
if (v_isShared_1323_ == 0)
{
v___x_1327_ = v___x_1322_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1329_; 
v_reuseFailAlloc_1329_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1329_, 0, v_e_x27_1317_);
lean_ctor_set(v_reuseFailAlloc_1329_, 1, v_proof_1318_);
lean_ctor_set_uint8(v_reuseFailAlloc_1329_, sizeof(void*)*2, v_done_1319_);
v___x_1327_ = v_reuseFailAlloc_1329_;
goto v_reusejp_1326_;
}
v_reusejp_1326_:
{
lean_object* v___x_1328_; 
lean_ctor_set_uint8(v___x_1327_, sizeof(void*)*2 + 1, v___y_1325_);
v___x_1328_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1328_, 0, v___x_1327_);
return v___x_1328_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_u2082_1295_) == 0)
{
lean_object* v_proof_1331_; uint8_t v_contextDependent_1332_; lean_object* v___x_1334_; uint8_t v_isShared_1335_; uint8_t v_isSharedCheck_1344_; 
lean_dec_ref(v_e_1292_);
v_proof_1331_ = lean_ctor_get(v_r_u2081_1294_, 1);
v_contextDependent_1332_ = lean_ctor_get_uint8(v_r_u2081_1294_, sizeof(void*)*2 + 1);
v_isSharedCheck_1344_ = !lean_is_exclusive(v_r_u2081_1294_);
if (v_isSharedCheck_1344_ == 0)
{
lean_object* v_unused_1345_; 
v_unused_1345_ = lean_ctor_get(v_r_u2081_1294_, 0);
lean_dec(v_unused_1345_);
v___x_1334_ = v_r_u2081_1294_;
v_isShared_1335_ = v_isSharedCheck_1344_;
goto v_resetjp_1333_;
}
else
{
lean_inc(v_proof_1331_);
lean_dec(v_r_u2081_1294_);
v___x_1334_ = lean_box(0);
v_isShared_1335_ = v_isSharedCheck_1344_;
goto v_resetjp_1333_;
}
v_resetjp_1333_:
{
uint8_t v_done_1336_; uint8_t v_contextDependent_1337_; uint8_t v___y_1339_; 
v_done_1336_ = lean_ctor_get_uint8(v_r_u2082_1295_, 0);
v_contextDependent_1337_ = lean_ctor_get_uint8(v_r_u2082_1295_, 1);
lean_dec_ref_known(v_r_u2082_1295_, 0);
if (v_contextDependent_1332_ == 0)
{
v___y_1339_ = v_contextDependent_1337_;
goto v___jp_1338_;
}
else
{
v___y_1339_ = v_contextDependent_1332_;
goto v___jp_1338_;
}
v___jp_1338_:
{
lean_object* v___x_1341_; 
if (v_isShared_1335_ == 0)
{
lean_ctor_set(v___x_1334_, 0, v_e_u2081_1293_);
v___x_1341_ = v___x_1334_;
goto v_reusejp_1340_;
}
else
{
lean_object* v_reuseFailAlloc_1343_; 
v_reuseFailAlloc_1343_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1343_, 0, v_e_u2081_1293_);
lean_ctor_set(v_reuseFailAlloc_1343_, 1, v_proof_1331_);
v___x_1341_ = v_reuseFailAlloc_1343_;
goto v_reusejp_1340_;
}
v_reusejp_1340_:
{
lean_object* v___x_1342_; 
lean_ctor_set_uint8(v___x_1341_, sizeof(void*)*2, v_done_1336_);
lean_ctor_set_uint8(v___x_1341_, sizeof(void*)*2 + 1, v___y_1339_);
v___x_1342_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1342_, 0, v___x_1341_);
return v___x_1342_;
}
}
}
}
else
{
lean_object* v_proof_1346_; uint8_t v_contextDependent_1347_; lean_object* v_e_x27_1348_; lean_object* v_proof_1349_; uint8_t v_done_1350_; uint8_t v_contextDependent_1351_; lean_object* v___x_1353_; uint8_t v_isShared_1354_; uint8_t v_isSharedCheck_1377_; 
v_proof_1346_ = lean_ctor_get(v_r_u2081_1294_, 1);
lean_inc_ref(v_proof_1346_);
v_contextDependent_1347_ = lean_ctor_get_uint8(v_r_u2081_1294_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_r_u2081_1294_, 2);
v_e_x27_1348_ = lean_ctor_get(v_r_u2082_1295_, 0);
v_proof_1349_ = lean_ctor_get(v_r_u2082_1295_, 1);
v_done_1350_ = lean_ctor_get_uint8(v_r_u2082_1295_, sizeof(void*)*2);
v_contextDependent_1351_ = lean_ctor_get_uint8(v_r_u2082_1295_, sizeof(void*)*2 + 1);
v_isSharedCheck_1377_ = !lean_is_exclusive(v_r_u2082_1295_);
if (v_isSharedCheck_1377_ == 0)
{
v___x_1353_ = v_r_u2082_1295_;
v_isShared_1354_ = v_isSharedCheck_1377_;
goto v_resetjp_1352_;
}
else
{
lean_inc(v_proof_1349_);
lean_inc(v_e_x27_1348_);
lean_dec(v_r_u2082_1295_);
v___x_1353_ = lean_box(0);
v_isShared_1354_ = v_isSharedCheck_1377_;
goto v_resetjp_1352_;
}
v_resetjp_1352_:
{
lean_object* v___x_1355_; 
lean_inc_ref(v_e_x27_1348_);
v___x_1355_ = l_Lean_Meta_Sym_Simp_mkEqTrans(v_e_1292_, v_e_u2081_1293_, v_proof_1346_, v_e_x27_1348_, v_proof_1349_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_, v_a_1300_, v_a_1301_);
if (lean_obj_tag(v___x_1355_) == 0)
{
lean_object* v_a_1356_; lean_object* v___x_1358_; uint8_t v_isShared_1359_; uint8_t v_isSharedCheck_1368_; 
v_a_1356_ = lean_ctor_get(v___x_1355_, 0);
v_isSharedCheck_1368_ = !lean_is_exclusive(v___x_1355_);
if (v_isSharedCheck_1368_ == 0)
{
v___x_1358_ = v___x_1355_;
v_isShared_1359_ = v_isSharedCheck_1368_;
goto v_resetjp_1357_;
}
else
{
lean_inc(v_a_1356_);
lean_dec(v___x_1355_);
v___x_1358_ = lean_box(0);
v_isShared_1359_ = v_isSharedCheck_1368_;
goto v_resetjp_1357_;
}
v_resetjp_1357_:
{
uint8_t v___y_1361_; 
if (v_contextDependent_1347_ == 0)
{
v___y_1361_ = v_contextDependent_1351_;
goto v___jp_1360_;
}
else
{
v___y_1361_ = v_contextDependent_1347_;
goto v___jp_1360_;
}
v___jp_1360_:
{
lean_object* v___x_1363_; 
if (v_isShared_1354_ == 0)
{
lean_ctor_set(v___x_1353_, 1, v_a_1356_);
v___x_1363_ = v___x_1353_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1367_; 
v_reuseFailAlloc_1367_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1367_, 0, v_e_x27_1348_);
lean_ctor_set(v_reuseFailAlloc_1367_, 1, v_a_1356_);
lean_ctor_set_uint8(v_reuseFailAlloc_1367_, sizeof(void*)*2, v_done_1350_);
v___x_1363_ = v_reuseFailAlloc_1367_;
goto v_reusejp_1362_;
}
v_reusejp_1362_:
{
lean_object* v___x_1365_; 
lean_ctor_set_uint8(v___x_1363_, sizeof(void*)*2 + 1, v___y_1361_);
if (v_isShared_1359_ == 0)
{
lean_ctor_set(v___x_1358_, 0, v___x_1363_);
v___x_1365_ = v___x_1358_;
goto v_reusejp_1364_;
}
else
{
lean_object* v_reuseFailAlloc_1366_; 
v_reuseFailAlloc_1366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1366_, 0, v___x_1363_);
v___x_1365_ = v_reuseFailAlloc_1366_;
goto v_reusejp_1364_;
}
v_reusejp_1364_:
{
return v___x_1365_;
}
}
}
}
}
else
{
lean_object* v_a_1369_; lean_object* v___x_1371_; uint8_t v_isShared_1372_; uint8_t v_isSharedCheck_1376_; 
lean_del_object(v___x_1353_);
lean_dec_ref(v_e_x27_1348_);
v_a_1369_ = lean_ctor_get(v___x_1355_, 0);
v_isSharedCheck_1376_ = !lean_is_exclusive(v___x_1355_);
if (v_isSharedCheck_1376_ == 0)
{
v___x_1371_ = v___x_1355_;
v_isShared_1372_ = v_isSharedCheck_1376_;
goto v_resetjp_1370_;
}
else
{
lean_inc(v_a_1369_);
lean_dec(v___x_1355_);
v___x_1371_ = lean_box(0);
v_isShared_1372_ = v_isSharedCheck_1376_;
goto v_resetjp_1370_;
}
v_resetjp_1370_:
{
lean_object* v___x_1374_; 
if (v_isShared_1372_ == 0)
{
v___x_1374_ = v___x_1371_;
goto v_reusejp_1373_;
}
else
{
lean_object* v_reuseFailAlloc_1375_; 
v_reuseFailAlloc_1375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1375_, 0, v_a_1369_);
v___x_1374_ = v_reuseFailAlloc_1375_;
goto v_reusejp_1373_;
}
v_reusejp_1373_:
{
return v___x_1374_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults___boxed(lean_object* v_e_1378_, lean_object* v_e_u2081_1379_, lean_object* v_r_u2081_1380_, lean_object* v_r_u2082_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_, lean_object* v_a_1385_, lean_object* v_a_1386_, lean_object* v_a_1387_, lean_object* v_a_1388_){
_start:
{
lean_object* v_res_1389_; 
v_res_1389_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults(v_e_1378_, v_e_u2081_1379_, v_r_u2081_1380_, v_r_u2082_1381_, v_a_1382_, v_a_1383_, v_a_1384_, v_a_1385_, v_a_1386_, v_a_1387_);
lean_dec(v_a_1387_);
lean_dec_ref(v_a_1386_);
lean_dec(v_a_1385_);
lean_dec_ref(v_a_1384_);
lean_dec(v_a_1383_);
lean_dec_ref(v_a_1382_);
return v_res_1389_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__0(lean_object* v___x_1390_, lean_object* v_toPure_1391_, lean_object* v_____x_1392_){
_start:
{
lean_object* v_snd_1393_; lean_object* v___x_1395_; uint8_t v_isShared_1396_; uint8_t v_isSharedCheck_1401_; 
v_snd_1393_ = lean_ctor_get(v_____x_1392_, 1);
v_isSharedCheck_1401_ = !lean_is_exclusive(v_____x_1392_);
if (v_isSharedCheck_1401_ == 0)
{
lean_object* v_unused_1402_; 
v_unused_1402_ = lean_ctor_get(v_____x_1392_, 0);
lean_dec(v_unused_1402_);
v___x_1395_ = v_____x_1392_;
v_isShared_1396_ = v_isSharedCheck_1401_;
goto v_resetjp_1394_;
}
else
{
lean_inc(v_snd_1393_);
lean_dec(v_____x_1392_);
v___x_1395_ = lean_box(0);
v_isShared_1396_ = v_isSharedCheck_1401_;
goto v_resetjp_1394_;
}
v_resetjp_1394_:
{
lean_object* v___x_1398_; 
if (v_isShared_1396_ == 0)
{
lean_ctor_set(v___x_1395_, 0, v___x_1390_);
v___x_1398_ = v___x_1395_;
goto v_reusejp_1397_;
}
else
{
lean_object* v_reuseFailAlloc_1400_; 
v_reuseFailAlloc_1400_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1400_, 0, v___x_1390_);
lean_ctor_set(v_reuseFailAlloc_1400_, 1, v_snd_1393_);
v___x_1398_ = v_reuseFailAlloc_1400_;
goto v_reusejp_1397_;
}
v_reusejp_1397_:
{
lean_object* v___x_1399_; 
v___x_1399_ = lean_apply_2(v_toPure_1391_, lean_box(0), v___x_1398_);
return v___x_1399_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__1(lean_object* v_toPure_1403_, lean_object* v_e_1404_, lean_object* v___f_1405_, lean_object* v___f_1406_, lean_object* v_toBind_1407_, lean_object* v_____x_1408_){
_start:
{
lean_object* v_fst_1409_; lean_object* v_snd_1410_; lean_object* v___x_1412_; uint8_t v_isShared_1413_; uint8_t v_isSharedCheck_1436_; 
v_fst_1409_ = lean_ctor_get(v_____x_1408_, 0);
v_snd_1410_ = lean_ctor_get(v_____x_1408_, 1);
v_isSharedCheck_1436_ = !lean_is_exclusive(v_____x_1408_);
if (v_isSharedCheck_1436_ == 0)
{
v___x_1412_ = v_____x_1408_;
v_isShared_1413_ = v_isSharedCheck_1436_;
goto v_resetjp_1411_;
}
else
{
lean_inc(v_snd_1410_);
lean_inc(v_fst_1409_);
lean_dec(v_____x_1408_);
v___x_1412_ = lean_box(0);
v_isShared_1413_ = v_isSharedCheck_1436_;
goto v_resetjp_1411_;
}
v_resetjp_1411_:
{
lean_object* v_vars_1414_; lean_object* v_vars_1415_; lean_object* v_varMap_1416_; lean_object* v_one_x3f_1417_; lean_object* v_maxTerms_1418_; lean_object* v___x_1420_; uint8_t v_isShared_1421_; uint8_t v_isSharedCheck_1435_; 
v_vars_1414_ = lean_ctor_get(v_fst_1409_, 0);
lean_inc_ref(v_vars_1414_);
lean_dec(v_fst_1409_);
v_vars_1415_ = lean_ctor_get(v_snd_1410_, 0);
v_varMap_1416_ = lean_ctor_get(v_snd_1410_, 1);
v_one_x3f_1417_ = lean_ctor_get(v_snd_1410_, 2);
v_maxTerms_1418_ = lean_ctor_get(v_snd_1410_, 3);
v_isSharedCheck_1435_ = !lean_is_exclusive(v_snd_1410_);
if (v_isSharedCheck_1435_ == 0)
{
v___x_1420_ = v_snd_1410_;
v_isShared_1421_ = v_isSharedCheck_1435_;
goto v_resetjp_1419_;
}
else
{
lean_inc(v_maxTerms_1418_);
lean_inc(v_one_x3f_1417_);
lean_inc(v_varMap_1416_);
lean_inc(v_vars_1415_);
lean_dec(v_snd_1410_);
v___x_1420_ = lean_box(0);
v_isShared_1421_ = v_isSharedCheck_1435_;
goto v_resetjp_1419_;
}
v_resetjp_1419_:
{
lean_object* v___x_1422_; lean_object* v___f_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1428_; 
v___x_1422_ = lean_array_get_size(v_vars_1414_);
lean_dec_ref(v_vars_1414_);
lean_inc(v_toPure_1403_);
v___f_1423_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1423_, 0, v___x_1422_);
lean_closure_set(v___f_1423_, 1, v_toPure_1403_);
v___x_1424_ = lean_box(0);
lean_inc_ref(v_e_1404_);
v___x_1425_ = lean_array_push(v_vars_1415_, v_e_1404_);
v___x_1426_ = l_Lean_PersistentHashMap_insert___redArg(v___f_1405_, v___f_1406_, v_varMap_1416_, v_e_1404_, v___x_1422_);
if (v_isShared_1421_ == 0)
{
lean_ctor_set(v___x_1420_, 1, v___x_1426_);
lean_ctor_set(v___x_1420_, 0, v___x_1425_);
v___x_1428_ = v___x_1420_;
goto v_reusejp_1427_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v___x_1425_);
lean_ctor_set(v_reuseFailAlloc_1434_, 1, v___x_1426_);
lean_ctor_set(v_reuseFailAlloc_1434_, 2, v_one_x3f_1417_);
lean_ctor_set(v_reuseFailAlloc_1434_, 3, v_maxTerms_1418_);
v___x_1428_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1427_;
}
v_reusejp_1427_:
{
lean_object* v___x_1430_; 
if (v_isShared_1413_ == 0)
{
lean_ctor_set(v___x_1412_, 1, v___x_1428_);
lean_ctor_set(v___x_1412_, 0, v___x_1424_);
v___x_1430_ = v___x_1412_;
goto v_reusejp_1429_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v___x_1424_);
lean_ctor_set(v_reuseFailAlloc_1433_, 1, v___x_1428_);
v___x_1430_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1429_;
}
v_reusejp_1429_:
{
lean_object* v___x_1431_; lean_object* v___x_1432_; 
v___x_1431_ = lean_apply_2(v_toPure_1403_, lean_box(0), v___x_1430_);
v___x_1432_ = lean_apply_4(v_toBind_1407_, lean_box(0), lean_box(0), v___x_1431_, v___f_1423_);
return v___x_1432_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__2(lean_object* v___f_1437_, lean_object* v___f_1438_, lean_object* v_e_1439_, lean_object* v_toPure_1440_, lean_object* v_toBind_1441_, lean_object* v___f_1442_, lean_object* v_____x_1443_){
_start:
{
lean_object* v_fst_1444_; lean_object* v_snd_1445_; lean_object* v___x_1447_; uint8_t v_isShared_1448_; uint8_t v_isSharedCheck_1461_; 
v_fst_1444_ = lean_ctor_get(v_____x_1443_, 0);
v_snd_1445_ = lean_ctor_get(v_____x_1443_, 1);
v_isSharedCheck_1461_ = !lean_is_exclusive(v_____x_1443_);
if (v_isSharedCheck_1461_ == 0)
{
v___x_1447_ = v_____x_1443_;
v_isShared_1448_ = v_isSharedCheck_1461_;
goto v_resetjp_1446_;
}
else
{
lean_inc(v_snd_1445_);
lean_inc(v_fst_1444_);
lean_dec(v_____x_1443_);
v___x_1447_ = lean_box(0);
v_isShared_1448_ = v_isSharedCheck_1461_;
goto v_resetjp_1446_;
}
v_resetjp_1446_:
{
lean_object* v_varMap_1449_; lean_object* v___x_1450_; 
v_varMap_1449_ = lean_ctor_get(v_fst_1444_, 1);
lean_inc_ref(v_varMap_1449_);
lean_dec(v_fst_1444_);
v___x_1450_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___f_1437_, v___f_1438_, v_varMap_1449_, v_e_1439_);
lean_dec_ref(v_varMap_1449_);
if (lean_obj_tag(v___x_1450_) == 1)
{
lean_object* v_val_1451_; lean_object* v___x_1453_; 
lean_dec(v___f_1442_);
lean_dec(v_toBind_1441_);
v_val_1451_ = lean_ctor_get(v___x_1450_, 0);
lean_inc(v_val_1451_);
lean_dec_ref_known(v___x_1450_, 1);
if (v_isShared_1448_ == 0)
{
lean_ctor_set(v___x_1447_, 0, v_val_1451_);
v___x_1453_ = v___x_1447_;
goto v_reusejp_1452_;
}
else
{
lean_object* v_reuseFailAlloc_1455_; 
v_reuseFailAlloc_1455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1455_, 0, v_val_1451_);
lean_ctor_set(v_reuseFailAlloc_1455_, 1, v_snd_1445_);
v___x_1453_ = v_reuseFailAlloc_1455_;
goto v_reusejp_1452_;
}
v_reusejp_1452_:
{
lean_object* v___x_1454_; 
v___x_1454_ = lean_apply_2(v_toPure_1440_, lean_box(0), v___x_1453_);
return v___x_1454_;
}
}
else
{
lean_object* v___x_1457_; 
lean_dec(v___x_1450_);
lean_inc(v_snd_1445_);
if (v_isShared_1448_ == 0)
{
lean_ctor_set(v___x_1447_, 0, v_snd_1445_);
v___x_1457_ = v___x_1447_;
goto v_reusejp_1456_;
}
else
{
lean_object* v_reuseFailAlloc_1460_; 
v_reuseFailAlloc_1460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1460_, 0, v_snd_1445_);
lean_ctor_set(v_reuseFailAlloc_1460_, 1, v_snd_1445_);
v___x_1457_ = v_reuseFailAlloc_1460_;
goto v_reusejp_1456_;
}
v_reusejp_1456_:
{
lean_object* v___x_1458_; lean_object* v___x_1459_; 
v___x_1458_ = lean_apply_2(v_toPure_1440_, lean_box(0), v___x_1457_);
v___x_1459_ = lean_apply_4(v_toBind_1441_, lean_box(0), lean_box(0), v___x_1458_, v___f_1442_);
return v___x_1459_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg(lean_object* v_inst_1464_, lean_object* v_e_1465_, lean_object* v_a_1466_){
_start:
{
lean_object* v_toApplicative_1467_; lean_object* v_toBind_1468_; lean_object* v___x_1470_; uint8_t v_isShared_1471_; uint8_t v_isSharedCheck_1482_; 
v_toApplicative_1467_ = lean_ctor_get(v_inst_1464_, 0);
v_toBind_1468_ = lean_ctor_get(v_inst_1464_, 1);
v_isSharedCheck_1482_ = !lean_is_exclusive(v_inst_1464_);
if (v_isSharedCheck_1482_ == 0)
{
v___x_1470_ = v_inst_1464_;
v_isShared_1471_ = v_isSharedCheck_1482_;
goto v_resetjp_1469_;
}
else
{
lean_inc(v_toBind_1468_);
lean_inc(v_toApplicative_1467_);
lean_dec(v_inst_1464_);
v___x_1470_ = lean_box(0);
v_isShared_1471_ = v_isSharedCheck_1482_;
goto v_resetjp_1469_;
}
v_resetjp_1469_:
{
lean_object* v_toPure_1472_; lean_object* v___f_1473_; lean_object* v___f_1474_; lean_object* v___f_1475_; lean_object* v___f_1476_; lean_object* v___x_1478_; 
v_toPure_1472_ = lean_ctor_get(v_toApplicative_1467_, 1);
lean_inc_n(v_toPure_1472_, 3);
lean_dec_ref(v_toApplicative_1467_);
v___f_1473_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___closed__0));
v___f_1474_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___closed__1));
lean_inc_n(v_toBind_1468_, 2);
lean_inc_ref(v_e_1465_);
v___f_1475_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__1), 6, 5);
lean_closure_set(v___f_1475_, 0, v_toPure_1472_);
lean_closure_set(v___f_1475_, 1, v_e_1465_);
lean_closure_set(v___f_1475_, 2, v___f_1473_);
lean_closure_set(v___f_1475_, 3, v___f_1474_);
lean_closure_set(v___f_1475_, 4, v_toBind_1468_);
v___f_1476_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__2), 7, 6);
lean_closure_set(v___f_1476_, 0, v___f_1473_);
lean_closure_set(v___f_1476_, 1, v___f_1474_);
lean_closure_set(v___f_1476_, 2, v_e_1465_);
lean_closure_set(v___f_1476_, 3, v_toPure_1472_);
lean_closure_set(v___f_1476_, 4, v_toBind_1468_);
lean_closure_set(v___f_1476_, 5, v___f_1475_);
lean_inc_ref(v_a_1466_);
if (v_isShared_1471_ == 0)
{
lean_ctor_set(v___x_1470_, 1, v_a_1466_);
lean_ctor_set(v___x_1470_, 0, v_a_1466_);
v___x_1478_ = v___x_1470_;
goto v_reusejp_1477_;
}
else
{
lean_object* v_reuseFailAlloc_1481_; 
v_reuseFailAlloc_1481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1481_, 0, v_a_1466_);
lean_ctor_set(v_reuseFailAlloc_1481_, 1, v_a_1466_);
v___x_1478_ = v_reuseFailAlloc_1481_;
goto v_reusejp_1477_;
}
v_reusejp_1477_:
{
lean_object* v___x_1479_; lean_object* v___x_1480_; 
v___x_1479_ = lean_apply_2(v_toPure_1472_, lean_box(0), v___x_1478_);
v___x_1480_ = lean_apply_4(v_toBind_1468_, lean_box(0), lean_box(0), v___x_1479_, v___f_1476_);
return v___x_1480_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar(lean_object* v_m_1483_, lean_object* v_inst_1484_, lean_object* v_e_1485_, lean_object* v_a_1486_, lean_object* v_a_1487_){
_start:
{
lean_object* v___x_1488_; 
v___x_1488_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg(v_inst_1484_, v_e_1485_, v_a_1487_);
return v___x_1488_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___boxed(lean_object* v_m_1489_, lean_object* v_inst_1490_, lean_object* v_e_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_){
_start:
{
lean_object* v_res_1494_; 
v_res_1494_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar(v_m_1489_, v_inst_1490_, v_e_1491_, v_a_1492_, v_a_1493_);
lean_dec_ref(v_a_1492_);
return v_res_1494_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1495_; lean_object* v___x_1496_; 
v___x_1495_ = lean_unsigned_to_nat(1u);
v___x_1496_ = lean_nat_to_int(v___x_1495_);
return v___x_1496_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0(lean_object* v_toApplicative_1497_, lean_object* v_r_1498_, uint8_t v_kept_1499_, lean_object* v_____x_1500_){
_start:
{
lean_object* v_fst_1501_; lean_object* v_snd_1502_; lean_object* v___x_1504_; uint8_t v_isShared_1505_; uint8_t v_isSharedCheck_1516_; 
v_fst_1501_ = lean_ctor_get(v_____x_1500_, 0);
v_snd_1502_ = lean_ctor_get(v_____x_1500_, 1);
v_isSharedCheck_1516_ = !lean_is_exclusive(v_____x_1500_);
if (v_isSharedCheck_1516_ == 0)
{
v___x_1504_ = v_____x_1500_;
v_isShared_1505_ = v_isSharedCheck_1516_;
goto v_resetjp_1503_;
}
else
{
lean_inc(v_snd_1502_);
lean_inc(v_fst_1501_);
lean_dec(v_____x_1500_);
v___x_1504_ = lean_box(0);
v_isShared_1505_ = v_isSharedCheck_1516_;
goto v_resetjp_1503_;
}
v_resetjp_1503_:
{
lean_object* v_toPure_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1513_; 
v_toPure_1506_ = lean_ctor_get(v_toApplicative_1497_, 1);
lean_inc(v_toPure_1506_);
lean_dec_ref(v_toApplicative_1497_);
lean_inc(v_fst_1501_);
v___x_1507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1507_, 0, v_fst_1501_);
v___x_1508_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_1509_ = lean_box(0);
v___x_1510_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1510_, 0, v___x_1508_);
lean_ctor_set(v___x_1510_, 1, v_fst_1501_);
lean_ctor_set(v___x_1510_, 2, v___x_1509_);
v___x_1511_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1511_, 0, v_r_1498_);
lean_ctor_set(v___x_1511_, 1, v___x_1507_);
lean_ctor_set(v___x_1511_, 2, v___x_1510_);
lean_ctor_set_uint8(v___x_1511_, sizeof(void*)*3, v_kept_1499_);
if (v_isShared_1505_ == 0)
{
lean_ctor_set(v___x_1504_, 0, v___x_1511_);
v___x_1513_ = v___x_1504_;
goto v_reusejp_1512_;
}
else
{
lean_object* v_reuseFailAlloc_1515_; 
v_reuseFailAlloc_1515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1515_, 0, v___x_1511_);
lean_ctor_set(v_reuseFailAlloc_1515_, 1, v_snd_1502_);
v___x_1513_ = v_reuseFailAlloc_1515_;
goto v_reusejp_1512_;
}
v_reusejp_1512_:
{
lean_object* v___x_1514_; 
v___x_1514_ = lean_apply_2(v_toPure_1506_, lean_box(0), v___x_1513_);
return v___x_1514_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___boxed(lean_object* v_toApplicative_1517_, lean_object* v_r_1518_, lean_object* v_kept_1519_, lean_object* v_____x_1520_){
_start:
{
uint8_t v_kept_boxed_1521_; lean_object* v_res_1522_; 
v_kept_boxed_1521_ = lean_unbox(v_kept_1519_);
v_res_1522_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0(v_toApplicative_1517_, v_r_1518_, v_kept_boxed_1521_, v_____x_1520_);
return v_res_1522_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(lean_object* v_inst_1523_, lean_object* v_e_u2081_1524_, lean_object* v_r_1525_, uint8_t v_kept_1526_, lean_object* v_a_1527_){
_start:
{
lean_object* v_toApplicative_1528_; lean_object* v_toBind_1529_; lean_object* v___x_1530_; lean_object* v___f_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; 
v_toApplicative_1528_ = lean_ctor_get(v_inst_1523_, 0);
v_toBind_1529_ = lean_ctor_get(v_inst_1523_, 1);
lean_inc(v_toBind_1529_);
v___x_1530_ = lean_box(v_kept_1526_);
lean_inc_ref(v_toApplicative_1528_);
v___f_1531_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1531_, 0, v_toApplicative_1528_);
lean_closure_set(v___f_1531_, 1, v_r_1525_);
lean_closure_set(v___f_1531_, 2, v___x_1530_);
v___x_1532_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg(v_inst_1523_, v_e_u2081_1524_, v_a_1527_);
v___x_1533_ = lean_apply_4(v_toBind_1529_, lean_box(0), lean_box(0), v___x_1532_, v___f_1531_);
return v___x_1533_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___boxed(lean_object* v_inst_1534_, lean_object* v_e_u2081_1535_, lean_object* v_r_1536_, lean_object* v_kept_1537_, lean_object* v_a_1538_){
_start:
{
uint8_t v_kept_boxed_1539_; lean_object* v_res_1540_; 
v_kept_boxed_1539_ = lean_unbox(v_kept_1537_);
v_res_1540_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_1534_, v_e_u2081_1535_, v_r_1536_, v_kept_boxed_1539_, v_a_1538_);
return v_res_1540_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom(lean_object* v_m_1541_, lean_object* v_inst_1542_, lean_object* v_e_u2081_1543_, lean_object* v_r_1544_, uint8_t v_kept_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_){
_start:
{
lean_object* v___x_1548_; 
v___x_1548_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_1542_, v_e_u2081_1543_, v_r_1544_, v_kept_1545_, v_a_1547_);
return v___x_1548_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___boxed(lean_object* v_m_1549_, lean_object* v_inst_1550_, lean_object* v_e_u2081_1551_, lean_object* v_r_1552_, lean_object* v_kept_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_){
_start:
{
uint8_t v_kept_boxed_1556_; lean_object* v_res_1557_; 
v_kept_boxed_1556_ = lean_unbox(v_kept_1553_);
v_res_1557_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom(v_m_1549_, v_inst_1550_, v_e_u2081_1551_, v_r_1552_, v_kept_boxed_1556_, v_a_1554_, v_a_1555_);
lean_dec_ref(v_a_1554_);
return v_res_1557_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__0(lean_object* v_fn_1558_, lean_object* v_toPure_1559_, lean_object* v_____x_1560_){
_start:
{
lean_object* v_fst_1561_; lean_object* v_snd_1562_; lean_object* v___x_1564_; uint8_t v_isShared_1565_; uint8_t v_isSharedCheck_1574_; 
v_fst_1561_ = lean_ctor_get(v_____x_1560_, 0);
v_snd_1562_ = lean_ctor_get(v_____x_1560_, 1);
v_isSharedCheck_1574_ = !lean_is_exclusive(v_____x_1560_);
if (v_isSharedCheck_1574_ == 0)
{
v___x_1564_ = v_____x_1560_;
v_isShared_1565_ = v_isSharedCheck_1574_;
goto v_resetjp_1563_;
}
else
{
lean_inc(v_snd_1562_);
lean_inc(v_fst_1561_);
lean_dec(v_____x_1560_);
v___x_1564_ = lean_box(0);
v_isShared_1565_ = v_isSharedCheck_1574_;
goto v_resetjp_1563_;
}
v_resetjp_1563_:
{
size_t v___x_1566_; size_t v___x_1567_; uint8_t v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1571_; 
v___x_1566_ = lean_ptr_addr(v_fn_1558_);
v___x_1567_ = lean_ptr_addr(v_fst_1561_);
lean_dec(v_fst_1561_);
v___x_1568_ = lean_usize_dec_eq(v___x_1566_, v___x_1567_);
v___x_1569_ = lean_box(v___x_1568_);
if (v_isShared_1565_ == 0)
{
lean_ctor_set(v___x_1564_, 0, v___x_1569_);
v___x_1571_ = v___x_1564_;
goto v_reusejp_1570_;
}
else
{
lean_object* v_reuseFailAlloc_1573_; 
v_reuseFailAlloc_1573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1573_, 0, v___x_1569_);
lean_ctor_set(v_reuseFailAlloc_1573_, 1, v_snd_1562_);
v___x_1571_ = v_reuseFailAlloc_1573_;
goto v_reusejp_1570_;
}
v_reusejp_1570_:
{
lean_object* v___x_1572_; 
v___x_1572_ = lean_apply_2(v_toPure_1559_, lean_box(0), v___x_1571_);
return v___x_1572_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__0___boxed(lean_object* v_fn_1575_, lean_object* v_toPure_1576_, lean_object* v_____x_1577_){
_start:
{
lean_object* v_res_1578_; 
v_res_1578_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__0(v_fn_1575_, v_toPure_1576_, v_____x_1577_);
lean_dec_ref(v_fn_1575_);
return v_res_1578_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__1(lean_object* v_a_1579_, lean_object* v_toPure_1580_, lean_object* v_a_1581_){
_start:
{
lean_object* v___x_1582_; lean_object* v___x_1583_; 
v___x_1582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1582_, 0, v_a_1581_);
lean_ctor_set(v___x_1582_, 1, v_a_1579_);
v___x_1583_ = lean_apply_2(v_toPure_1580_, lean_box(0), v___x_1582_);
return v___x_1583_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(lean_object* v_inst_1584_, lean_object* v_inst_1585_, lean_object* v_fn_1586_, lean_object* v_pre_1587_, lean_object* v_a_1588_){
_start:
{
size_t v___x_1589_; size_t v___x_1590_; uint8_t v___x_1591_; 
v___x_1589_ = lean_ptr_addr(v_fn_1586_);
v___x_1590_ = lean_ptr_addr(v_pre_1587_);
v___x_1591_ = lean_usize_dec_eq(v___x_1589_, v___x_1590_);
if (v___x_1591_ == 0)
{
lean_object* v_toApplicative_1592_; lean_object* v_toBind_1593_; lean_object* v_toPure_1594_; lean_object* v___f_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___f_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; 
v_toApplicative_1592_ = lean_ctor_get(v_inst_1584_, 0);
lean_inc_ref(v_toApplicative_1592_);
v_toBind_1593_ = lean_ctor_get(v_inst_1584_, 1);
lean_inc_n(v_toBind_1593_, 2);
lean_dec_ref(v_inst_1584_);
v_toPure_1594_ = lean_ctor_get(v_toApplicative_1592_, 1);
lean_inc_n(v_toPure_1594_, 2);
lean_dec_ref(v_toApplicative_1592_);
v___f_1595_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1595_, 0, v_fn_1586_);
lean_closure_set(v___f_1595_, 1, v_toPure_1594_);
v___x_1596_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed), 8, 1);
lean_closure_set(v___x_1596_, 0, v_pre_1587_);
v___x_1597_ = lean_apply_2(v_inst_1585_, lean_box(0), v___x_1596_);
v___f_1598_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1598_, 0, v_a_1588_);
lean_closure_set(v___f_1598_, 1, v_toPure_1594_);
v___x_1599_ = lean_apply_4(v_toBind_1593_, lean_box(0), lean_box(0), v___x_1597_, v___f_1598_);
v___x_1600_ = lean_apply_4(v_toBind_1593_, lean_box(0), lean_box(0), v___x_1599_, v___f_1595_);
return v___x_1600_;
}
else
{
lean_object* v_toApplicative_1601_; lean_object* v___x_1603_; uint8_t v_isShared_1604_; uint8_t v_isSharedCheck_1611_; 
lean_dec_ref(v_pre_1587_);
lean_dec_ref(v_fn_1586_);
lean_dec(v_inst_1585_);
v_toApplicative_1601_ = lean_ctor_get(v_inst_1584_, 0);
v_isSharedCheck_1611_ = !lean_is_exclusive(v_inst_1584_);
if (v_isSharedCheck_1611_ == 0)
{
lean_object* v_unused_1612_; 
v_unused_1612_ = lean_ctor_get(v_inst_1584_, 1);
lean_dec(v_unused_1612_);
v___x_1603_ = v_inst_1584_;
v_isShared_1604_ = v_isSharedCheck_1611_;
goto v_resetjp_1602_;
}
else
{
lean_inc(v_toApplicative_1601_);
lean_dec(v_inst_1584_);
v___x_1603_ = lean_box(0);
v_isShared_1604_ = v_isSharedCheck_1611_;
goto v_resetjp_1602_;
}
v_resetjp_1602_:
{
lean_object* v_toPure_1605_; lean_object* v___x_1606_; lean_object* v___x_1608_; 
v_toPure_1605_ = lean_ctor_get(v_toApplicative_1601_, 1);
lean_inc(v_toPure_1605_);
lean_dec_ref(v_toApplicative_1601_);
v___x_1606_ = lean_box(v___x_1591_);
if (v_isShared_1604_ == 0)
{
lean_ctor_set(v___x_1603_, 1, v_a_1588_);
lean_ctor_set(v___x_1603_, 0, v___x_1606_);
v___x_1608_ = v___x_1603_;
goto v_reusejp_1607_;
}
else
{
lean_object* v_reuseFailAlloc_1610_; 
v_reuseFailAlloc_1610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1610_, 0, v___x_1606_);
lean_ctor_set(v_reuseFailAlloc_1610_, 1, v_a_1588_);
v___x_1608_ = v_reuseFailAlloc_1610_;
goto v_reusejp_1607_;
}
v_reusejp_1607_:
{
lean_object* v___x_1609_; 
v___x_1609_ = lean_apply_2(v_toPure_1605_, lean_box(0), v___x_1608_);
return v___x_1609_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst(lean_object* v_m_1613_, lean_object* v_inst_1614_, lean_object* v_inst_1615_, lean_object* v_fn_1616_, lean_object* v_pre_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_){
_start:
{
lean_object* v___x_1620_; 
v___x_1620_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(v_inst_1614_, v_inst_1615_, v_fn_1616_, v_pre_1617_, v_a_1619_);
return v___x_1620_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___boxed(lean_object* v_m_1621_, lean_object* v_inst_1622_, lean_object* v_inst_1623_, lean_object* v_fn_1624_, lean_object* v_pre_1625_, lean_object* v_a_1626_, lean_object* v_a_1627_){
_start:
{
lean_object* v_res_1628_; 
v_res_1628_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst(v_m_1621_, v_inst_1622_, v_inst_1623_, v_fn_1624_, v_pre_1625_, v_a_1626_, v_a_1627_);
lean_dec_ref(v_a_1626_);
return v_res_1628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__0(lean_object* v_fst_1629_, lean_object* v_toPure_1630_, lean_object* v_____x_1631_){
_start:
{
lean_object* v_snd_1632_; lean_object* v___x_1634_; uint8_t v_isShared_1635_; uint8_t v_isSharedCheck_1640_; 
v_snd_1632_ = lean_ctor_get(v_____x_1631_, 1);
v_isSharedCheck_1640_ = !lean_is_exclusive(v_____x_1631_);
if (v_isSharedCheck_1640_ == 0)
{
lean_object* v_unused_1641_; 
v_unused_1641_ = lean_ctor_get(v_____x_1631_, 0);
lean_dec(v_unused_1641_);
v___x_1634_ = v_____x_1631_;
v_isShared_1635_ = v_isSharedCheck_1640_;
goto v_resetjp_1633_;
}
else
{
lean_inc(v_snd_1632_);
lean_dec(v_____x_1631_);
v___x_1634_ = lean_box(0);
v_isShared_1635_ = v_isSharedCheck_1640_;
goto v_resetjp_1633_;
}
v_resetjp_1633_:
{
lean_object* v___x_1637_; 
if (v_isShared_1635_ == 0)
{
lean_ctor_set(v___x_1634_, 0, v_fst_1629_);
v___x_1637_ = v___x_1634_;
goto v_reusejp_1636_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v_fst_1629_);
lean_ctor_set(v_reuseFailAlloc_1639_, 1, v_snd_1632_);
v___x_1637_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1636_;
}
v_reusejp_1636_:
{
lean_object* v___x_1638_; 
v___x_1638_ = lean_apply_2(v_toPure_1630_, lean_box(0), v___x_1637_);
return v___x_1638_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__1(lean_object* v_toPure_1642_, lean_object* v_toBind_1643_, lean_object* v_____x_1644_){
_start:
{
lean_object* v_snd_1645_; lean_object* v_fst_1646_; lean_object* v___x_1648_; uint8_t v_isShared_1649_; uint8_t v_isSharedCheck_1669_; 
v_snd_1645_ = lean_ctor_get(v_____x_1644_, 1);
v_fst_1646_ = lean_ctor_get(v_____x_1644_, 0);
v_isSharedCheck_1669_ = !lean_is_exclusive(v_____x_1644_);
if (v_isSharedCheck_1669_ == 0)
{
v___x_1648_ = v_____x_1644_;
v_isShared_1649_ = v_isSharedCheck_1669_;
goto v_resetjp_1647_;
}
else
{
lean_inc(v_snd_1645_);
lean_inc(v_fst_1646_);
lean_dec(v_____x_1644_);
v___x_1648_ = lean_box(0);
v_isShared_1649_ = v_isSharedCheck_1669_;
goto v_resetjp_1647_;
}
v_resetjp_1647_:
{
lean_object* v_vars_1650_; lean_object* v_varMap_1651_; lean_object* v_maxTerms_1652_; lean_object* v___x_1654_; uint8_t v_isShared_1655_; uint8_t v_isSharedCheck_1667_; 
v_vars_1650_ = lean_ctor_get(v_snd_1645_, 0);
v_varMap_1651_ = lean_ctor_get(v_snd_1645_, 1);
v_maxTerms_1652_ = lean_ctor_get(v_snd_1645_, 3);
v_isSharedCheck_1667_ = !lean_is_exclusive(v_snd_1645_);
if (v_isSharedCheck_1667_ == 0)
{
lean_object* v_unused_1668_; 
v_unused_1668_ = lean_ctor_get(v_snd_1645_, 2);
lean_dec(v_unused_1668_);
v___x_1654_ = v_snd_1645_;
v_isShared_1655_ = v_isSharedCheck_1667_;
goto v_resetjp_1653_;
}
else
{
lean_inc(v_maxTerms_1652_);
lean_inc(v_varMap_1651_);
lean_inc(v_vars_1650_);
lean_dec(v_snd_1645_);
v___x_1654_ = lean_box(0);
v_isShared_1655_ = v_isSharedCheck_1667_;
goto v_resetjp_1653_;
}
v_resetjp_1653_:
{
lean_object* v___f_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1660_; 
lean_inc(v_toPure_1642_);
lean_inc(v_fst_1646_);
v___f_1656_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1656_, 0, v_fst_1646_);
lean_closure_set(v___f_1656_, 1, v_toPure_1642_);
v___x_1657_ = lean_box(0);
v___x_1658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1658_, 0, v_fst_1646_);
if (v_isShared_1655_ == 0)
{
lean_ctor_set(v___x_1654_, 2, v___x_1658_);
v___x_1660_ = v___x_1654_;
goto v_reusejp_1659_;
}
else
{
lean_object* v_reuseFailAlloc_1666_; 
v_reuseFailAlloc_1666_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1666_, 0, v_vars_1650_);
lean_ctor_set(v_reuseFailAlloc_1666_, 1, v_varMap_1651_);
lean_ctor_set(v_reuseFailAlloc_1666_, 2, v___x_1658_);
lean_ctor_set(v_reuseFailAlloc_1666_, 3, v_maxTerms_1652_);
v___x_1660_ = v_reuseFailAlloc_1666_;
goto v_reusejp_1659_;
}
v_reusejp_1659_:
{
lean_object* v___x_1662_; 
if (v_isShared_1649_ == 0)
{
lean_ctor_set(v___x_1648_, 1, v___x_1660_);
lean_ctor_set(v___x_1648_, 0, v___x_1657_);
v___x_1662_ = v___x_1648_;
goto v_reusejp_1661_;
}
else
{
lean_object* v_reuseFailAlloc_1665_; 
v_reuseFailAlloc_1665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1665_, 0, v___x_1657_);
lean_ctor_set(v_reuseFailAlloc_1665_, 1, v___x_1660_);
v___x_1662_ = v_reuseFailAlloc_1665_;
goto v_reusejp_1661_;
}
v_reusejp_1661_:
{
lean_object* v___x_1663_; lean_object* v___x_1664_; 
v___x_1663_ = lean_apply_2(v_toPure_1642_, lean_box(0), v___x_1662_);
v___x_1664_ = lean_apply_4(v_toBind_1643_, lean_box(0), lean_box(0), v___x_1663_, v___f_1656_);
return v___x_1664_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2(lean_object* v_snd_1670_, lean_object* v_toPure_1671_, lean_object* v_a_1672_){
_start:
{
lean_object* v___x_1673_; lean_object* v___x_1674_; 
v___x_1673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1673_, 0, v_a_1672_);
lean_ctor_set(v___x_1673_, 1, v_snd_1670_);
v___x_1674_ = lean_apply_2(v_toPure_1671_, lean_box(0), v___x_1673_);
return v___x_1674_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0(void){
_start:
{
lean_object* v___x_1675_; lean_object* v___x_1676_; 
v___x_1675_ = lean_unsigned_to_nat(0u);
v___x_1676_ = lean_nat_to_int(v___x_1675_);
return v___x_1676_;
}
}
static uint8_t _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__1(void){
_start:
{
lean_object* v___x_1677_; lean_object* v___x_1678_; uint8_t v___x_1679_; 
v___x_1677_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_1678_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0);
v___x_1679_ = lean_int_dec_le(v___x_1678_, v___x_1677_);
return v___x_1679_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__2(void){
_start:
{
lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; 
v___x_1680_ = lean_box(0);
v___x_1681_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2);
v___x_1682_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1682_, 0, v___x_1681_);
lean_ctor_set(v___x_1682_, 1, v___x_1680_);
return v___x_1682_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3(void){
_start:
{
lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; 
v___x_1683_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__2, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__2);
v___x_1684_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_1685_ = l_Lean_Expr_const___override(v___x_1684_, v___x_1683_);
return v___x_1685_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6(void){
_start:
{
lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; 
v___x_1689_ = lean_box(0);
v___x_1690_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5));
v___x_1691_ = l_Lean_Expr_const___override(v___x_1690_, v___x_1689_);
return v___x_1691_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9(void){
_start:
{
lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; 
v___x_1696_ = lean_box(0);
v___x_1697_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__8));
v___x_1698_ = l_Lean_Expr_const___override(v___x_1697_, v___x_1696_);
return v___x_1698_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10(void){
_start:
{
lean_object* v___x_1699_; lean_object* v___x_1700_; 
v___x_1699_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_1700_ = lean_int_neg(v___x_1699_);
return v___x_1700_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__11(void){
_start:
{
lean_object* v___x_1701_; lean_object* v___x_1702_; 
v___x_1701_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10);
v___x_1702_ = l_Int_toNat(v___x_1701_);
return v___x_1702_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__12(void){
_start:
{
lean_object* v___x_1703_; lean_object* v___x_1704_; 
v___x_1703_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__11, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__11_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__11);
v___x_1704_ = l_Lean_instToExprInt_mkNat(v___x_1703_);
return v___x_1704_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__13(void){
_start:
{
lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; 
v___x_1705_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__12, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__12_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__12);
v___x_1706_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9);
v___x_1707_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6);
v___x_1708_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3);
v___x_1709_ = l_Lean_mkApp3(v___x_1708_, v___x_1707_, v___x_1706_, v___x_1705_);
return v___x_1709_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__14(void){
_start:
{
lean_object* v___x_1710_; lean_object* v___x_1711_; 
v___x_1710_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_1711_ = l_Int_toNat(v___x_1710_);
return v___x_1711_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__15(void){
_start:
{
lean_object* v___x_1712_; lean_object* v___x_1713_; 
v___x_1712_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__14, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__14_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__14);
v___x_1713_ = l_Lean_instToExprInt_mkNat(v___x_1712_);
return v___x_1713_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__16(void){
_start:
{
lean_object* v___x_1714_; lean_object* v___x_1715_; 
v___x_1714_ = lean_unsigned_to_nat(1u);
v___x_1715_ = l_Lean_mkNatLit(v___x_1714_);
return v___x_1715_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3(lean_object* v_toPure_1716_, lean_object* v_inst_1717_, lean_object* v_toBind_1718_, lean_object* v___f_1719_, uint8_t v_isNat_1720_, lean_object* v_____x_1721_){
_start:
{
lean_object* v_fst_1722_; lean_object* v_snd_1723_; lean_object* v___x_1725_; uint8_t v_isShared_1726_; uint8_t v_isSharedCheck_1744_; 
v_fst_1722_ = lean_ctor_get(v_____x_1721_, 0);
v_snd_1723_ = lean_ctor_get(v_____x_1721_, 1);
v_isSharedCheck_1744_ = !lean_is_exclusive(v_____x_1721_);
if (v_isSharedCheck_1744_ == 0)
{
v___x_1725_ = v_____x_1721_;
v_isShared_1726_ = v_isSharedCheck_1744_;
goto v_resetjp_1724_;
}
else
{
lean_inc(v_snd_1723_);
lean_inc(v_fst_1722_);
lean_dec(v_____x_1721_);
v___x_1725_ = lean_box(0);
v_isShared_1726_ = v_isSharedCheck_1744_;
goto v_resetjp_1724_;
}
v_resetjp_1724_:
{
lean_object* v___y_1728_; lean_object* v_one_x3f_1734_; 
v_one_x3f_1734_ = lean_ctor_get(v_fst_1722_, 2);
lean_inc(v_one_x3f_1734_);
lean_dec(v_fst_1722_);
if (lean_obj_tag(v_one_x3f_1734_) == 1)
{
lean_object* v_val_1735_; lean_object* v___x_1737_; 
lean_dec(v___f_1719_);
lean_dec(v_toBind_1718_);
lean_dec(v_inst_1717_);
v_val_1735_ = lean_ctor_get(v_one_x3f_1734_, 0);
lean_inc(v_val_1735_);
lean_dec_ref_known(v_one_x3f_1734_, 1);
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 0, v_val_1735_);
v___x_1737_ = v___x_1725_;
goto v_reusejp_1736_;
}
else
{
lean_object* v_reuseFailAlloc_1739_; 
v_reuseFailAlloc_1739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1739_, 0, v_val_1735_);
lean_ctor_set(v_reuseFailAlloc_1739_, 1, v_snd_1723_);
v___x_1737_ = v_reuseFailAlloc_1739_;
goto v_reusejp_1736_;
}
v_reusejp_1736_:
{
lean_object* v___x_1738_; 
v___x_1738_ = lean_apply_2(v_toPure_1716_, lean_box(0), v___x_1737_);
return v___x_1738_;
}
}
else
{
lean_dec(v_one_x3f_1734_);
lean_del_object(v___x_1725_);
if (v_isNat_1720_ == 0)
{
uint8_t v___x_1740_; 
v___x_1740_ = lean_uint8_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__1, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__1);
if (v___x_1740_ == 0)
{
lean_object* v___x_1741_; 
v___x_1741_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__13, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__13_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__13);
v___y_1728_ = v___x_1741_;
goto v___jp_1727_;
}
else
{
lean_object* v___x_1742_; 
v___x_1742_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__15, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__15_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__15);
v___y_1728_ = v___x_1742_;
goto v___jp_1727_;
}
}
else
{
lean_object* v___x_1743_; 
v___x_1743_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__16, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__16_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__16);
v___y_1728_ = v___x_1743_;
goto v___jp_1727_;
}
}
v___jp_1727_:
{
lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___f_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; 
lean_inc_ref(v___y_1728_);
v___x_1729_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed), 8, 1);
lean_closure_set(v___x_1729_, 0, v___y_1728_);
v___x_1730_ = lean_apply_2(v_inst_1717_, lean_box(0), v___x_1729_);
v___f_1731_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_1731_, 0, v_snd_1723_);
lean_closure_set(v___f_1731_, 1, v_toPure_1716_);
lean_inc(v_toBind_1718_);
v___x_1732_ = lean_apply_4(v_toBind_1718_, lean_box(0), lean_box(0), v___x_1730_, v___f_1731_);
v___x_1733_ = lean_apply_4(v_toBind_1718_, lean_box(0), lean_box(0), v___x_1732_, v___f_1719_);
return v___x_1733_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___boxed(lean_object* v_toPure_1745_, lean_object* v_inst_1746_, lean_object* v_toBind_1747_, lean_object* v___f_1748_, lean_object* v_isNat_1749_, lean_object* v_____x_1750_){
_start:
{
uint8_t v_isNat_boxed_1751_; lean_object* v_res_1752_; 
v_isNat_boxed_1751_ = lean_unbox(v_isNat_1749_);
v_res_1752_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3(v_toPure_1745_, v_inst_1746_, v_toBind_1747_, v___f_1748_, v_isNat_boxed_1751_, v_____x_1750_);
return v_res_1752_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg(lean_object* v_inst_1753_, lean_object* v_inst_1754_, uint8_t v_isNat_1755_, lean_object* v_a_1756_){
_start:
{
lean_object* v_toApplicative_1757_; lean_object* v_toBind_1758_; lean_object* v___x_1760_; uint8_t v_isShared_1761_; uint8_t v_isSharedCheck_1771_; 
v_toApplicative_1757_ = lean_ctor_get(v_inst_1753_, 0);
v_toBind_1758_ = lean_ctor_get(v_inst_1753_, 1);
v_isSharedCheck_1771_ = !lean_is_exclusive(v_inst_1753_);
if (v_isSharedCheck_1771_ == 0)
{
v___x_1760_ = v_inst_1753_;
v_isShared_1761_ = v_isSharedCheck_1771_;
goto v_resetjp_1759_;
}
else
{
lean_inc(v_toBind_1758_);
lean_inc(v_toApplicative_1757_);
lean_dec(v_inst_1753_);
v___x_1760_ = lean_box(0);
v_isShared_1761_ = v_isSharedCheck_1771_;
goto v_resetjp_1759_;
}
v_resetjp_1759_:
{
lean_object* v_toPure_1762_; lean_object* v___f_1763_; lean_object* v___x_1764_; lean_object* v___f_1765_; lean_object* v___x_1767_; 
v_toPure_1762_ = lean_ctor_get(v_toApplicative_1757_, 1);
lean_inc_n(v_toPure_1762_, 3);
lean_dec_ref(v_toApplicative_1757_);
lean_inc_n(v_toBind_1758_, 2);
v___f_1763_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1763_, 0, v_toPure_1762_);
lean_closure_set(v___f_1763_, 1, v_toBind_1758_);
v___x_1764_ = lean_box(v_isNat_1755_);
v___f_1765_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___boxed), 6, 5);
lean_closure_set(v___f_1765_, 0, v_toPure_1762_);
lean_closure_set(v___f_1765_, 1, v_inst_1754_);
lean_closure_set(v___f_1765_, 2, v_toBind_1758_);
lean_closure_set(v___f_1765_, 3, v___f_1763_);
lean_closure_set(v___f_1765_, 4, v___x_1764_);
lean_inc_ref(v_a_1756_);
if (v_isShared_1761_ == 0)
{
lean_ctor_set(v___x_1760_, 1, v_a_1756_);
lean_ctor_set(v___x_1760_, 0, v_a_1756_);
v___x_1767_ = v___x_1760_;
goto v_reusejp_1766_;
}
else
{
lean_object* v_reuseFailAlloc_1770_; 
v_reuseFailAlloc_1770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1770_, 0, v_a_1756_);
lean_ctor_set(v_reuseFailAlloc_1770_, 1, v_a_1756_);
v___x_1767_ = v_reuseFailAlloc_1770_;
goto v_reusejp_1766_;
}
v_reusejp_1766_:
{
lean_object* v___x_1768_; lean_object* v___x_1769_; 
v___x_1768_ = lean_apply_2(v_toPure_1762_, lean_box(0), v___x_1767_);
v___x_1769_ = lean_apply_4(v_toBind_1758_, lean_box(0), lean_box(0), v___x_1768_, v___f_1765_);
return v___x_1769_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___boxed(lean_object* v_inst_1772_, lean_object* v_inst_1773_, lean_object* v_isNat_1774_, lean_object* v_a_1775_){
_start:
{
uint8_t v_isNat_boxed_1776_; lean_object* v_res_1777_; 
v_isNat_boxed_1776_ = lean_unbox(v_isNat_1774_);
v_res_1777_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg(v_inst_1772_, v_inst_1773_, v_isNat_boxed_1776_, v_a_1775_);
return v_res_1777_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne(lean_object* v_m_1778_, lean_object* v_inst_1779_, lean_object* v_inst_1780_, uint8_t v_isNat_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_){
_start:
{
lean_object* v___x_1784_; 
v___x_1784_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg(v_inst_1779_, v_inst_1780_, v_isNat_1781_, v_a_1783_);
return v___x_1784_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___boxed(lean_object* v_m_1785_, lean_object* v_inst_1786_, lean_object* v_inst_1787_, lean_object* v_isNat_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_){
_start:
{
uint8_t v_isNat_boxed_1791_; lean_object* v_res_1792_; 
v_isNat_boxed_1791_ = lean_unbox(v_isNat_1788_);
v_res_1792_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne(v_m_1785_, v_inst_1786_, v_inst_1787_, v_isNat_boxed_1791_, v_a_1789_, v_a_1790_);
lean_dec_ref(v_a_1789_);
return v_res_1792_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__0(lean_object* v_toPure_1793_, lean_object* v_val_1794_, lean_object* v_____x_1795_){
_start:
{
lean_object* v_fst_1796_; lean_object* v_snd_1797_; lean_object* v___x_1799_; uint8_t v_isShared_1800_; uint8_t v_isSharedCheck_1810_; 
v_fst_1796_ = lean_ctor_get(v_____x_1795_, 0);
v_snd_1797_ = lean_ctor_get(v_____x_1795_, 1);
v_isSharedCheck_1810_ = !lean_is_exclusive(v_____x_1795_);
if (v_isSharedCheck_1810_ == 0)
{
v___x_1799_ = v_____x_1795_;
v_isShared_1800_ = v_isSharedCheck_1810_;
goto v_resetjp_1798_;
}
else
{
lean_inc(v_snd_1797_);
lean_inc(v_fst_1796_);
lean_dec(v_____x_1795_);
v___x_1799_ = lean_box(0);
v_isShared_1800_ = v_isSharedCheck_1810_;
goto v_resetjp_1798_;
}
v_resetjp_1798_:
{
lean_object* v___y_1802_; uint8_t v___x_1807_; 
v___x_1807_ = lean_unbox(v_fst_1796_);
lean_dec(v_fst_1796_);
if (v___x_1807_ == 0)
{
lean_object* v___x_1808_; 
lean_dec(v_val_1794_);
v___x_1808_ = lean_box(0);
v___y_1802_ = v___x_1808_;
goto v___jp_1801_;
}
else
{
lean_object* v___x_1809_; 
v___x_1809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1809_, 0, v_val_1794_);
v___y_1802_ = v___x_1809_;
goto v___jp_1801_;
}
v___jp_1801_:
{
lean_object* v___x_1804_; 
if (v_isShared_1800_ == 0)
{
lean_ctor_set(v___x_1799_, 0, v___y_1802_);
v___x_1804_ = v___x_1799_;
goto v_reusejp_1803_;
}
else
{
lean_object* v_reuseFailAlloc_1806_; 
v_reuseFailAlloc_1806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1806_, 0, v___y_1802_);
lean_ctor_set(v_reuseFailAlloc_1806_, 1, v_snd_1797_);
v___x_1804_ = v_reuseFailAlloc_1806_;
goto v_reusejp_1803_;
}
v_reusejp_1803_:
{
lean_object* v___x_1805_; 
v___x_1805_ = lean_apply_2(v_toPure_1793_, lean_box(0), v___x_1804_);
return v___x_1805_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1(lean_object* v_a_1811_, lean_object* v_toPure_1812_, uint8_t v_a_1813_){
_start:
{
lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; 
v___x_1814_ = lean_box(v_a_1813_);
v___x_1815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1815_, 0, v___x_1814_);
lean_ctor_set(v___x_1815_, 1, v_a_1811_);
v___x_1816_ = lean_apply_2(v_toPure_1812_, lean_box(0), v___x_1815_);
return v___x_1816_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1___boxed(lean_object* v_a_1817_, lean_object* v_toPure_1818_, lean_object* v_a_1819_){
_start:
{
uint8_t v_a_boxed_1820_; lean_object* v_res_1821_; 
v_a_boxed_1820_ = lean_unbox(v_a_1819_);
v_res_1821_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1(v_a_1817_, v_toPure_1818_, v_a_boxed_1820_);
return v_res_1821_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg(lean_object* v_inst_1825_, lean_object* v_inst_1826_, lean_object* v_e_1827_, lean_object* v_a_1828_){
_start:
{
lean_object* v___y_1830_; lean_object* v___y_1844_; lean_object* v___x_1857_; uint8_t v___x_1858_; 
v___x_1857_ = l_Lean_Expr_cleanupAnnotations(v_e_1827_);
v___x_1858_ = l_Lean_Expr_isApp(v___x_1857_);
if (v___x_1858_ == 0)
{
lean_dec_ref(v___x_1857_);
lean_dec(v_inst_1826_);
v___y_1830_ = v_a_1828_;
goto v___jp_1829_;
}
else
{
lean_object* v___x_1859_; uint8_t v___x_1860_; 
v___x_1859_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1857_);
v___x_1860_ = l_Lean_Expr_isApp(v___x_1859_);
if (v___x_1860_ == 0)
{
lean_dec_ref(v___x_1859_);
lean_dec_ref(v___x_1857_);
lean_dec(v_inst_1826_);
v___y_1830_ = v_a_1828_;
goto v___jp_1829_;
}
else
{
lean_object* v___x_1861_; uint8_t v___x_1862_; 
v___x_1861_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1859_);
v___x_1862_ = l_Lean_Expr_isApp(v___x_1861_);
if (v___x_1862_ == 0)
{
lean_dec_ref(v___x_1861_);
lean_dec_ref(v___x_1859_);
lean_dec_ref(v___x_1857_);
lean_dec(v_inst_1826_);
v___y_1830_ = v_a_1828_;
goto v___jp_1829_;
}
else
{
lean_object* v___x_1863_; lean_object* v___x_1864_; uint8_t v___x_1865_; 
v___x_1863_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1861_);
v___x_1864_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22));
v___x_1865_ = l_Lean_Expr_isConstOf(v___x_1863_, v___x_1864_);
lean_dec_ref(v___x_1863_);
if (v___x_1865_ == 0)
{
lean_dec_ref(v___x_1861_);
lean_dec_ref(v___x_1859_);
lean_dec_ref(v___x_1857_);
lean_dec(v_inst_1826_);
v___y_1830_ = v_a_1828_;
goto v___jp_1829_;
}
else
{
lean_object* v_arg_1866_; 
v_arg_1866_ = lean_ctor_get(v___x_1859_, 1);
lean_inc_ref(v_arg_1866_);
lean_dec_ref(v___x_1859_);
if (lean_obj_tag(v_arg_1866_) == 9)
{
lean_object* v_a_1867_; 
v_a_1867_ = lean_ctor_get(v_arg_1866_, 0);
lean_inc_ref(v_a_1867_);
lean_dec_ref_known(v_arg_1866_, 1);
if (lean_obj_tag(v_a_1867_) == 0)
{
lean_object* v_val_1868_; lean_object* v_arg_1869_; lean_object* v_arg_1870_; lean_object* v___x_1871_; uint8_t v___x_1872_; 
v_val_1868_ = lean_ctor_get(v_a_1867_, 0);
lean_inc(v_val_1868_);
lean_dec_ref_known(v_a_1867_, 1);
v_arg_1869_ = lean_ctor_get(v___x_1857_, 1);
lean_inc_ref(v_arg_1869_);
lean_dec_ref(v___x_1857_);
v_arg_1870_ = lean_ctor_get(v___x_1861_, 1);
lean_inc_ref(v_arg_1870_);
lean_dec_ref(v___x_1861_);
v___x_1871_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_1872_ = l_Lean_Expr_isConstOf(v_arg_1870_, v___x_1871_);
if (v___x_1872_ == 0)
{
lean_object* v___x_1873_; uint8_t v___x_1874_; 
v___x_1873_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5));
v___x_1874_ = l_Lean_Expr_isConstOf(v_arg_1870_, v___x_1873_);
lean_dec_ref(v_arg_1870_);
if (v___x_1874_ == 0)
{
lean_object* v_toApplicative_1875_; lean_object* v___x_1877_; uint8_t v_isShared_1878_; uint8_t v_isSharedCheck_1885_; 
lean_dec_ref(v_arg_1869_);
lean_dec(v_val_1868_);
lean_dec(v_inst_1826_);
v_toApplicative_1875_ = lean_ctor_get(v_inst_1825_, 0);
v_isSharedCheck_1885_ = !lean_is_exclusive(v_inst_1825_);
if (v_isSharedCheck_1885_ == 0)
{
lean_object* v_unused_1886_; 
v_unused_1886_ = lean_ctor_get(v_inst_1825_, 1);
lean_dec(v_unused_1886_);
v___x_1877_ = v_inst_1825_;
v_isShared_1878_ = v_isSharedCheck_1885_;
goto v_resetjp_1876_;
}
else
{
lean_inc(v_toApplicative_1875_);
lean_dec(v_inst_1825_);
v___x_1877_ = lean_box(0);
v_isShared_1878_ = v_isSharedCheck_1885_;
goto v_resetjp_1876_;
}
v_resetjp_1876_:
{
lean_object* v_toPure_1879_; lean_object* v___x_1880_; lean_object* v___x_1882_; 
v_toPure_1879_ = lean_ctor_get(v_toApplicative_1875_, 1);
lean_inc(v_toPure_1879_);
lean_dec_ref(v_toApplicative_1875_);
v___x_1880_ = lean_box(0);
if (v_isShared_1878_ == 0)
{
lean_ctor_set(v___x_1877_, 1, v_a_1828_);
lean_ctor_set(v___x_1877_, 0, v___x_1880_);
v___x_1882_ = v___x_1877_;
goto v_reusejp_1881_;
}
else
{
lean_object* v_reuseFailAlloc_1884_; 
v_reuseFailAlloc_1884_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1884_, 0, v___x_1880_);
lean_ctor_set(v_reuseFailAlloc_1884_, 1, v_a_1828_);
v___x_1882_ = v_reuseFailAlloc_1884_;
goto v_reusejp_1881_;
}
v_reusejp_1881_:
{
lean_object* v___x_1883_; 
v___x_1883_ = lean_apply_2(v_toPure_1879_, lean_box(0), v___x_1882_);
return v___x_1883_;
}
}
}
else
{
lean_object* v_toApplicative_1887_; lean_object* v_toBind_1888_; lean_object* v_toPure_1889_; lean_object* v___f_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___f_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; 
v_toApplicative_1887_ = lean_ctor_get(v_inst_1825_, 0);
lean_inc_ref(v_toApplicative_1887_);
v_toBind_1888_ = lean_ctor_get(v_inst_1825_, 1);
lean_inc_n(v_toBind_1888_, 2);
lean_dec_ref(v_inst_1825_);
v_toPure_1889_ = lean_ctor_get(v_toApplicative_1887_, 1);
lean_inc_n(v_toPure_1889_, 2);
lean_dec_ref(v_toApplicative_1887_);
v___f_1890_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1890_, 0, v_toPure_1889_);
lean_closure_set(v___f_1890_, 1, v_val_1868_);
v___x_1891_ = lean_alloc_closure((void*)(l_Lean_Meta_Structural_isInstOfNatInt___boxed), 6, 1);
lean_closure_set(v___x_1891_, 0, v_arg_1869_);
v___x_1892_ = lean_apply_2(v_inst_1826_, lean_box(0), v___x_1891_);
v___f_1893_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_1893_, 0, v_a_1828_);
lean_closure_set(v___f_1893_, 1, v_toPure_1889_);
v___x_1894_ = lean_apply_4(v_toBind_1888_, lean_box(0), lean_box(0), v___x_1892_, v___f_1893_);
v___x_1895_ = lean_apply_4(v_toBind_1888_, lean_box(0), lean_box(0), v___x_1894_, v___f_1890_);
return v___x_1895_;
}
}
else
{
lean_object* v_toApplicative_1896_; lean_object* v_toBind_1897_; lean_object* v_toPure_1898_; lean_object* v___f_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___f_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; 
lean_dec_ref(v_arg_1870_);
v_toApplicative_1896_ = lean_ctor_get(v_inst_1825_, 0);
lean_inc_ref(v_toApplicative_1896_);
v_toBind_1897_ = lean_ctor_get(v_inst_1825_, 1);
lean_inc_n(v_toBind_1897_, 2);
lean_dec_ref(v_inst_1825_);
v_toPure_1898_ = lean_ctor_get(v_toApplicative_1896_, 1);
lean_inc_n(v_toPure_1898_, 2);
lean_dec_ref(v_toApplicative_1896_);
v___f_1899_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1899_, 0, v_toPure_1898_);
lean_closure_set(v___f_1899_, 1, v_val_1868_);
v___x_1900_ = lean_alloc_closure((void*)(l_Lean_Meta_Structural_isInstOfNatNat___boxed), 6, 1);
lean_closure_set(v___x_1900_, 0, v_arg_1869_);
v___x_1901_ = lean_apply_2(v_inst_1826_, lean_box(0), v___x_1900_);
v___f_1902_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_1902_, 0, v_a_1828_);
lean_closure_set(v___f_1902_, 1, v_toPure_1898_);
v___x_1903_ = lean_apply_4(v_toBind_1897_, lean_box(0), lean_box(0), v___x_1901_, v___f_1902_);
v___x_1904_ = lean_apply_4(v_toBind_1897_, lean_box(0), lean_box(0), v___x_1903_, v___f_1899_);
return v___x_1904_;
}
}
else
{
lean_dec_ref(v_a_1867_);
lean_dec_ref(v___x_1861_);
lean_dec_ref(v___x_1857_);
lean_dec(v_inst_1826_);
v___y_1844_ = v_a_1828_;
goto v___jp_1843_;
}
}
else
{
lean_dec_ref(v_arg_1866_);
lean_dec_ref(v___x_1861_);
lean_dec_ref(v___x_1857_);
lean_dec(v_inst_1826_);
v___y_1844_ = v_a_1828_;
goto v___jp_1843_;
}
}
}
}
}
v___jp_1829_:
{
lean_object* v_toApplicative_1831_; lean_object* v___x_1833_; uint8_t v_isShared_1834_; uint8_t v_isSharedCheck_1841_; 
v_toApplicative_1831_ = lean_ctor_get(v_inst_1825_, 0);
v_isSharedCheck_1841_ = !lean_is_exclusive(v_inst_1825_);
if (v_isSharedCheck_1841_ == 0)
{
lean_object* v_unused_1842_; 
v_unused_1842_ = lean_ctor_get(v_inst_1825_, 1);
lean_dec(v_unused_1842_);
v___x_1833_ = v_inst_1825_;
v_isShared_1834_ = v_isSharedCheck_1841_;
goto v_resetjp_1832_;
}
else
{
lean_inc(v_toApplicative_1831_);
lean_dec(v_inst_1825_);
v___x_1833_ = lean_box(0);
v_isShared_1834_ = v_isSharedCheck_1841_;
goto v_resetjp_1832_;
}
v_resetjp_1832_:
{
lean_object* v_toPure_1835_; lean_object* v___x_1836_; lean_object* v___x_1838_; 
v_toPure_1835_ = lean_ctor_get(v_toApplicative_1831_, 1);
lean_inc(v_toPure_1835_);
lean_dec_ref(v_toApplicative_1831_);
v___x_1836_ = lean_box(0);
if (v_isShared_1834_ == 0)
{
lean_ctor_set(v___x_1833_, 1, v___y_1830_);
lean_ctor_set(v___x_1833_, 0, v___x_1836_);
v___x_1838_ = v___x_1833_;
goto v_reusejp_1837_;
}
else
{
lean_object* v_reuseFailAlloc_1840_; 
v_reuseFailAlloc_1840_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1840_, 0, v___x_1836_);
lean_ctor_set(v_reuseFailAlloc_1840_, 1, v___y_1830_);
v___x_1838_ = v_reuseFailAlloc_1840_;
goto v_reusejp_1837_;
}
v_reusejp_1837_:
{
lean_object* v___x_1839_; 
v___x_1839_ = lean_apply_2(v_toPure_1835_, lean_box(0), v___x_1838_);
return v___x_1839_;
}
}
}
v___jp_1843_:
{
lean_object* v_toApplicative_1845_; lean_object* v___x_1847_; uint8_t v_isShared_1848_; uint8_t v_isSharedCheck_1855_; 
v_toApplicative_1845_ = lean_ctor_get(v_inst_1825_, 0);
v_isSharedCheck_1855_ = !lean_is_exclusive(v_inst_1825_);
if (v_isSharedCheck_1855_ == 0)
{
lean_object* v_unused_1856_; 
v_unused_1856_ = lean_ctor_get(v_inst_1825_, 1);
lean_dec(v_unused_1856_);
v___x_1847_ = v_inst_1825_;
v_isShared_1848_ = v_isSharedCheck_1855_;
goto v_resetjp_1846_;
}
else
{
lean_inc(v_toApplicative_1845_);
lean_dec(v_inst_1825_);
v___x_1847_ = lean_box(0);
v_isShared_1848_ = v_isSharedCheck_1855_;
goto v_resetjp_1846_;
}
v_resetjp_1846_:
{
lean_object* v_toPure_1849_; lean_object* v___x_1850_; lean_object* v___x_1852_; 
v_toPure_1849_ = lean_ctor_get(v_toApplicative_1845_, 1);
lean_inc(v_toPure_1849_);
lean_dec_ref(v_toApplicative_1845_);
v___x_1850_ = lean_box(0);
if (v_isShared_1848_ == 0)
{
lean_ctor_set(v___x_1847_, 1, v___y_1844_);
lean_ctor_set(v___x_1847_, 0, v___x_1850_);
v___x_1852_ = v___x_1847_;
goto v_reusejp_1851_;
}
else
{
lean_object* v_reuseFailAlloc_1854_; 
v_reuseFailAlloc_1854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1854_, 0, v___x_1850_);
lean_ctor_set(v_reuseFailAlloc_1854_, 1, v___y_1844_);
v___x_1852_ = v_reuseFailAlloc_1854_;
goto v_reusejp_1851_;
}
v_reusejp_1851_:
{
lean_object* v___x_1853_; 
v___x_1853_ = lean_apply_2(v_toPure_1849_, lean_box(0), v___x_1852_);
return v___x_1853_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___boxed(lean_object* v_inst_1905_, lean_object* v_inst_1906_, lean_object* v_e_1907_, lean_object* v_a_1908_){
_start:
{
lean_object* v_res_1909_; 
v_res_1909_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg(v_inst_1905_, v_inst_1906_, v_e_1907_, v_a_1908_);
lean_dec_ref(v_e_1907_);
return v_res_1909_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f(lean_object* v_m_1910_, lean_object* v_inst_1911_, lean_object* v_inst_1912_, lean_object* v_e_1913_, lean_object* v_a_1914_, lean_object* v_a_1915_){
_start:
{
lean_object* v___x_1916_; 
v___x_1916_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg(v_inst_1911_, v_inst_1912_, v_e_1913_, v_a_1915_);
return v___x_1916_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___boxed(lean_object* v_m_1917_, lean_object* v_inst_1918_, lean_object* v_inst_1919_, lean_object* v_e_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_){
_start:
{
lean_object* v_res_1923_; 
v_res_1923_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f(v_m_1917_, v_inst_1918_, v_inst_1919_, v_e_1920_, v_a_1921_, v_a_1922_);
lean_dec_ref(v_a_1921_);
lean_dec_ref(v_e_1920_);
return v_res_1923_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted(lean_object* v_e_1924_){
_start:
{
lean_object* v___x_1925_; lean_object* v___x_1926_; uint8_t v___x_1927_; 
v___x_1925_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31));
v___x_1926_ = lean_unsigned_to_nat(6u);
v___x_1927_ = l_Lean_Expr_isAppOfArity(v_e_1924_, v___x_1925_, v___x_1926_);
if (v___x_1927_ == 0)
{
lean_object* v___x_1928_; uint8_t v___x_1929_; 
v___x_1928_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6));
v___x_1929_ = l_Lean_Expr_isAppOfArity(v_e_1924_, v___x_1928_, v___x_1926_);
if (v___x_1929_ == 0)
{
lean_object* v___x_1930_; lean_object* v___x_1931_; uint8_t v___x_1932_; 
v___x_1930_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_1931_ = lean_unsigned_to_nat(3u);
v___x_1932_ = l_Lean_Expr_isAppOfArity(v_e_1924_, v___x_1930_, v___x_1931_);
if (v___x_1932_ == 0)
{
lean_object* v___x_1933_; uint8_t v___x_1934_; 
v___x_1933_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6));
v___x_1934_ = l_Lean_Expr_isAppOfArity(v_e_1924_, v___x_1933_, v___x_1926_);
if (v___x_1934_ == 0)
{
lean_object* v___x_1935_; uint8_t v___x_1936_; 
v___x_1935_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22));
v___x_1936_ = l_Lean_Expr_isAppOfArity(v_e_1924_, v___x_1935_, v___x_1931_);
if (v___x_1936_ == 0)
{
lean_object* v___x_1937_; lean_object* v___x_1938_; uint8_t v___x_1939_; 
v___x_1937_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__43));
v___x_1938_ = lean_unsigned_to_nat(2u);
v___x_1939_ = l_Lean_Expr_isAppOfArity(v_e_1924_, v___x_1937_, v___x_1938_);
return v___x_1939_;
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
else
{
return v___x_1932_;
}
}
else
{
return v___x_1929_;
}
}
else
{
return v___x_1927_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted___boxed(lean_object* v_e_1940_){
_start:
{
uint8_t v_res_1941_; lean_object* v_r_1942_; 
v_res_1941_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted(v_e_1940_);
lean_dec_ref(v_e_1940_);
v_r_1942_ = lean_box(v_res_1941_);
return v_r_1942_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg(lean_object* v_e_1943_, lean_object* v_fa_1944_, lean_object* v_f_1945_, lean_object* v_a_1946_, lean_object* v_b_1947_, lean_object* v_ra_1948_, lean_object* v_rb_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_, lean_object* v_a_1955_){
_start:
{
lean_object* v___x_1957_; 
lean_inc_ref(v_fa_1944_);
v___x_1957_ = l_Lean_Meta_Sym_Simp_mkCongrArg___redArg(v_fa_1944_, v_f_1945_, v_a_1946_, v_ra_1948_, v_a_1950_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_);
if (lean_obj_tag(v___x_1957_) == 0)
{
lean_object* v_a_1958_; lean_object* v___x_1959_; 
v_a_1958_ = lean_ctor_get(v___x_1957_, 0);
lean_inc(v_a_1958_);
lean_dec_ref_known(v___x_1957_, 1);
v___x_1959_ = l_Lean_Meta_Sym_Simp_mkCongr___redArg(v_e_1943_, v_fa_1944_, v_b_1947_, v_a_1958_, v_rb_1949_, v_a_1950_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_);
return v___x_1959_;
}
else
{
lean_dec_ref(v_rb_1949_);
lean_dec_ref(v_b_1947_);
lean_dec_ref(v_fa_1944_);
lean_dec_ref(v_e_1943_);
return v___x_1957_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg___boxed(lean_object* v_e_1960_, lean_object* v_fa_1961_, lean_object* v_f_1962_, lean_object* v_a_1963_, lean_object* v_b_1964_, lean_object* v_ra_1965_, lean_object* v_rb_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_, lean_object* v_a_1969_, lean_object* v_a_1970_, lean_object* v_a_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_){
_start:
{
lean_object* v_res_1974_; 
v_res_1974_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg(v_e_1960_, v_fa_1961_, v_f_1962_, v_a_1963_, v_b_1964_, v_ra_1965_, v_rb_1966_, v_a_1967_, v_a_1968_, v_a_1969_, v_a_1970_, v_a_1971_, v_a_1972_);
lean_dec(v_a_1972_);
lean_dec_ref(v_a_1971_);
lean_dec(v_a_1970_);
lean_dec_ref(v_a_1969_);
lean_dec(v_a_1968_);
lean_dec_ref(v_a_1967_);
return v_res_1974_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin(lean_object* v_e_1975_, lean_object* v_fa_1976_, lean_object* v_f_1977_, lean_object* v_a_1978_, lean_object* v_b_1979_, lean_object* v_ra_1980_, lean_object* v_rb_1981_, lean_object* v_h_u2081_1982_, lean_object* v_h_u2082_1983_, lean_object* v_a_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_){
_start:
{
lean_object* v___x_1991_; 
v___x_1991_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg(v_e_1975_, v_fa_1976_, v_f_1977_, v_a_1978_, v_b_1979_, v_ra_1980_, v_rb_1981_, v_a_1984_, v_a_1985_, v_a_1986_, v_a_1987_, v_a_1988_, v_a_1989_);
return v___x_1991_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___boxed(lean_object* v_e_1992_, lean_object* v_fa_1993_, lean_object* v_f_1994_, lean_object* v_a_1995_, lean_object* v_b_1996_, lean_object* v_ra_1997_, lean_object* v_rb_1998_, lean_object* v_h_u2081_1999_, lean_object* v_h_u2082_2000_, lean_object* v_a_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_, lean_object* v_a_2004_, lean_object* v_a_2005_, lean_object* v_a_2006_, lean_object* v_a_2007_){
_start:
{
lean_object* v_res_2008_; 
v_res_2008_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin(v_e_1992_, v_fa_1993_, v_f_1994_, v_a_1995_, v_b_1996_, v_ra_1997_, v_rb_1998_, v_h_u2081_1999_, v_h_u2082_2000_, v_a_2001_, v_a_2002_, v_a_2003_, v_a_2004_, v_a_2005_, v_a_2006_);
lean_dec(v_a_2006_);
lean_dec_ref(v_a_2005_);
lean_dec(v_a_2004_);
lean_dec_ref(v_a_2003_);
lean_dec(v_a_2002_);
lean_dec_ref(v_a_2001_);
return v_res_2008_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly_go(lean_object* v_mod_2009_, lean_object* v_term_2010_, lean_object* v_a_2011_){
_start:
{
if (lean_obj_tag(v_a_2011_) == 0)
{
lean_object* v_zeroNum_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; 
lean_dec_ref(v_term_2010_);
v_zeroNum_2012_ = lean_ctor_get(v_mod_2009_, 6);
lean_inc_ref(v_zeroNum_2012_);
lean_dec_ref(v_mod_2009_);
v___x_2013_ = lean_box(0);
v___x_2014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2014_, 0, v___x_2013_);
lean_ctor_set(v___x_2014_, 1, v_zeroNum_2012_);
return v___x_2014_;
}
else
{
lean_object* v_p_2015_; 
v_p_2015_ = lean_ctor_get(v_a_2011_, 2);
if (lean_obj_tag(v_p_2015_) == 0)
{
lean_object* v_k_2016_; lean_object* v_v_2017_; lean_object* v___x_2018_; 
lean_dec_ref(v_mod_2009_);
v_k_2016_ = lean_ctor_get(v_a_2011_, 0);
lean_inc(v_k_2016_);
v_v_2017_ = lean_ctor_get(v_a_2011_, 1);
lean_inc(v_v_2017_);
lean_dec_ref_known(v_a_2011_, 3);
v___x_2018_ = lean_apply_2(v_term_2010_, v_k_2016_, v_v_2017_);
return v___x_2018_;
}
else
{
lean_object* v_k_2019_; lean_object* v_v_2020_; lean_object* v___x_2021_; lean_object* v_fst_2022_; lean_object* v_snd_2023_; lean_object* v___x_2025_; uint8_t v_isShared_2026_; uint8_t v_isSharedCheck_2042_; 
lean_inc(v_p_2015_);
v_k_2019_ = lean_ctor_get(v_a_2011_, 0);
lean_inc(v_k_2019_);
v_v_2020_ = lean_ctor_get(v_a_2011_, 1);
lean_inc(v_v_2020_);
lean_dec_ref_known(v_a_2011_, 3);
lean_inc_ref(v_term_2010_);
v___x_2021_ = lean_apply_2(v_term_2010_, v_k_2019_, v_v_2020_);
v_fst_2022_ = lean_ctor_get(v___x_2021_, 0);
v_snd_2023_ = lean_ctor_get(v___x_2021_, 1);
v_isSharedCheck_2042_ = !lean_is_exclusive(v___x_2021_);
if (v_isSharedCheck_2042_ == 0)
{
v___x_2025_ = v___x_2021_;
v_isShared_2026_ = v_isSharedCheck_2042_;
goto v_resetjp_2024_;
}
else
{
lean_inc(v_snd_2023_);
lean_inc(v_fst_2022_);
lean_dec(v___x_2021_);
v___x_2025_ = lean_box(0);
v_isShared_2026_ = v_isSharedCheck_2042_;
goto v_resetjp_2024_;
}
v_resetjp_2024_:
{
lean_object* v___x_2027_; lean_object* v_fst_2028_; lean_object* v_snd_2029_; lean_object* v___x_2031_; uint8_t v_isShared_2032_; uint8_t v_isSharedCheck_2041_; 
lean_inc_ref(v_mod_2009_);
v___x_2027_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly_go(v_mod_2009_, v_term_2010_, v_p_2015_);
v_fst_2028_ = lean_ctor_get(v___x_2027_, 0);
v_snd_2029_ = lean_ctor_get(v___x_2027_, 1);
v_isSharedCheck_2041_ = !lean_is_exclusive(v___x_2027_);
if (v_isSharedCheck_2041_ == 0)
{
v___x_2031_ = v___x_2027_;
v_isShared_2032_ = v_isSharedCheck_2041_;
goto v_resetjp_2030_;
}
else
{
lean_inc(v_snd_2029_);
lean_inc(v_fst_2028_);
lean_dec(v___x_2027_);
v___x_2031_ = lean_box(0);
v_isShared_2032_ = v_isSharedCheck_2041_;
goto v_resetjp_2030_;
}
v_resetjp_2030_:
{
lean_object* v_addFn_2033_; lean_object* v___x_2035_; 
v_addFn_2033_ = lean_ctor_get(v_mod_2009_, 4);
lean_inc_ref(v_addFn_2033_);
lean_dec_ref(v_mod_2009_);
if (v_isShared_2026_ == 0)
{
lean_ctor_set_tag(v___x_2025_, 2);
lean_ctor_set(v___x_2025_, 1, v_fst_2028_);
v___x_2035_ = v___x_2025_;
goto v_reusejp_2034_;
}
else
{
lean_object* v_reuseFailAlloc_2040_; 
v_reuseFailAlloc_2040_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2040_, 0, v_fst_2022_);
lean_ctor_set(v_reuseFailAlloc_2040_, 1, v_fst_2028_);
v___x_2035_ = v_reuseFailAlloc_2040_;
goto v_reusejp_2034_;
}
v_reusejp_2034_:
{
lean_object* v___x_2036_; lean_object* v___x_2038_; 
v___x_2036_ = l_Lean_mkAppB(v_addFn_2033_, v_snd_2023_, v_snd_2029_);
if (v_isShared_2032_ == 0)
{
lean_ctor_set(v___x_2031_, 1, v___x_2036_);
lean_ctor_set(v___x_2031_, 0, v___x_2035_);
v___x_2038_ = v___x_2031_;
goto v_reusejp_2037_;
}
else
{
lean_object* v_reuseFailAlloc_2039_; 
v_reuseFailAlloc_2039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2039_, 0, v___x_2035_);
lean_ctor_set(v_reuseFailAlloc_2039_, 1, v___x_2036_);
v___x_2038_ = v_reuseFailAlloc_2039_;
goto v_reusejp_2037_;
}
v_reusejp_2037_:
{
return v___x_2038_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly___lam__0(lean_object* v_mod_2043_, lean_object* v___x_2044_, lean_object* v_vars_2045_, lean_object* v_one_x3f_2046_, lean_object* v_k_2047_, lean_object* v_x_2048_){
_start:
{
lean_object* v_type_2049_; uint8_t v_integers_2050_; lean_object* v_natSMulFn_2051_; lean_object* v_intSMulFn_x3f_2052_; lean_object* v_a_2053_; lean_object* v___y_2055_; lean_object* v___y_2056_; lean_object* v___y_2057_; lean_object* v___y_2061_; lean_object* v___y_2083_; 
v_type_2049_ = lean_ctor_get(v_mod_2043_, 1);
lean_inc_ref(v_type_2049_);
v_integers_2050_ = lean_ctor_get_uint8(v_mod_2043_, sizeof(void*)*11);
v_natSMulFn_2051_ = lean_ctor_get(v_mod_2043_, 5);
lean_inc_ref(v_natSMulFn_2051_);
v_intSMulFn_x3f_2052_ = lean_ctor_get(v_mod_2043_, 10);
lean_inc(v_intSMulFn_x3f_2052_);
lean_dec_ref(v_mod_2043_);
v_a_2053_ = lean_array_get_borrowed(v___x_2044_, v_vars_2045_, v_x_2048_);
if (v_integers_2050_ == 0)
{
lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; 
v___x_2106_ = lean_nat_abs(v_k_2047_);
lean_inc(v_x_2048_);
v___x_2107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2107_, 0, v_x_2048_);
v___x_2108_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2108_, 0, v___x_2106_);
lean_ctor_set(v___x_2108_, 1, v___x_2107_);
v___y_2083_ = v___x_2108_;
goto v___jp_2082_;
}
else
{
lean_object* v___x_2109_; lean_object* v___x_2110_; 
lean_inc(v_x_2048_);
v___x_2109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2109_, 0, v_x_2048_);
lean_inc(v_k_2047_);
v___x_2110_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_2110_, 0, v_k_2047_);
lean_ctor_set(v___x_2110_, 1, v___x_2109_);
v___y_2083_ = v___x_2110_;
goto v___jp_2082_;
}
v___jp_2054_:
{
lean_object* v___x_2058_; lean_object* v___x_2059_; 
lean_inc(v_a_2053_);
v___x_2058_ = l_Lean_mkAppB(v___y_2056_, v___y_2057_, v_a_2053_);
v___x_2059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2059_, 0, v___y_2055_);
lean_ctor_set(v___x_2059_, 1, v___x_2058_);
return v___x_2059_;
}
v___jp_2060_:
{
lean_object* v___x_2062_; uint8_t v___x_2063_; 
v___x_2062_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_2063_ = lean_int_dec_eq(v_k_2047_, v___x_2062_);
if (v___x_2063_ == 0)
{
lean_dec(v_x_2048_);
if (lean_obj_tag(v_intSMulFn_x3f_2052_) == 0)
{
lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; 
v___x_2064_ = lean_nat_abs(v_k_2047_);
lean_dec(v_k_2047_);
v___x_2065_ = l_Lean_mkNatLit(v___x_2064_);
lean_inc(v_a_2053_);
v___x_2066_ = l_Lean_mkAppB(v_natSMulFn_2051_, v___x_2065_, v_a_2053_);
v___x_2067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2067_, 0, v___y_2061_);
lean_ctor_set(v___x_2067_, 1, v___x_2066_);
return v___x_2067_;
}
else
{
lean_object* v_val_2068_; lean_object* v___x_2069_; uint8_t v___x_2070_; 
lean_dec_ref(v_natSMulFn_2051_);
v_val_2068_ = lean_ctor_get(v_intSMulFn_x3f_2052_, 0);
lean_inc(v_val_2068_);
lean_dec_ref_known(v_intSMulFn_x3f_2052_, 1);
v___x_2069_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0);
v___x_2070_ = lean_int_dec_le(v___x_2069_, v_k_2047_);
if (v___x_2070_ == 0)
{
lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; 
v___x_2071_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3);
v___x_2072_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6);
v___x_2073_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9);
v___x_2074_ = lean_int_neg(v_k_2047_);
lean_dec(v_k_2047_);
v___x_2075_ = l_Int_toNat(v___x_2074_);
lean_dec(v___x_2074_);
v___x_2076_ = l_Lean_instToExprInt_mkNat(v___x_2075_);
v___x_2077_ = l_Lean_mkApp3(v___x_2071_, v___x_2072_, v___x_2073_, v___x_2076_);
v___y_2055_ = v___y_2061_;
v___y_2056_ = v_val_2068_;
v___y_2057_ = v___x_2077_;
goto v___jp_2054_;
}
else
{
lean_object* v___x_2078_; lean_object* v___x_2079_; 
v___x_2078_ = l_Int_toNat(v_k_2047_);
lean_dec(v_k_2047_);
v___x_2079_ = l_Lean_instToExprInt_mkNat(v___x_2078_);
v___y_2055_ = v___y_2061_;
v___y_2056_ = v_val_2068_;
v___y_2057_ = v___x_2079_;
goto v___jp_2054_;
}
}
}
else
{
lean_object* v___x_2080_; lean_object* v___x_2081_; 
lean_dec(v___y_2061_);
lean_dec(v_intSMulFn_x3f_2052_);
lean_dec_ref(v_natSMulFn_2051_);
lean_dec(v_k_2047_);
v___x_2080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2080_, 0, v_x_2048_);
lean_inc(v_a_2053_);
v___x_2081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2081_, 0, v___x_2080_);
lean_ctor_set(v___x_2081_, 1, v_a_2053_);
return v___x_2081_;
}
}
v___jp_2082_:
{
if (lean_obj_tag(v_one_x3f_2046_) == 0)
{
lean_dec_ref(v_type_2049_);
v___y_2061_ = v___y_2083_;
goto v___jp_2060_;
}
else
{
lean_object* v_val_2084_; size_t v___x_2085_; size_t v___x_2086_; uint8_t v___x_2087_; 
v_val_2084_ = lean_ctor_get(v_one_x3f_2046_, 0);
v___x_2085_ = lean_ptr_addr(v_val_2084_);
v___x_2086_ = lean_ptr_addr(v_a_2053_);
v___x_2087_ = lean_usize_dec_eq(v___x_2085_, v___x_2086_);
if (v___x_2087_ == 0)
{
lean_dec_ref(v_type_2049_);
v___y_2061_ = v___y_2083_;
goto v___jp_2060_;
}
else
{
lean_object* v___x_2088_; uint8_t v___x_2089_; 
lean_dec(v_intSMulFn_x3f_2052_);
lean_dec_ref(v_natSMulFn_2051_);
lean_dec(v_x_2048_);
v___x_2088_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_2089_ = l_Lean_Expr_isConstOf(v_type_2049_, v___x_2088_);
lean_dec_ref(v_type_2049_);
if (v___x_2089_ == 0)
{
lean_object* v___x_2090_; uint8_t v___x_2091_; 
v___x_2090_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0);
v___x_2091_ = lean_int_dec_le(v___x_2090_, v_k_2047_);
if (v___x_2091_ == 0)
{
lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; 
v___x_2092_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3);
v___x_2093_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6);
v___x_2094_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9);
v___x_2095_ = lean_int_neg(v_k_2047_);
lean_dec(v_k_2047_);
v___x_2096_ = l_Int_toNat(v___x_2095_);
lean_dec(v___x_2095_);
v___x_2097_ = l_Lean_instToExprInt_mkNat(v___x_2096_);
v___x_2098_ = l_Lean_mkApp3(v___x_2092_, v___x_2093_, v___x_2094_, v___x_2097_);
v___x_2099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2099_, 0, v___y_2083_);
lean_ctor_set(v___x_2099_, 1, v___x_2098_);
return v___x_2099_;
}
else
{
lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; 
v___x_2100_ = l_Int_toNat(v_k_2047_);
lean_dec(v_k_2047_);
v___x_2101_ = l_Lean_instToExprInt_mkNat(v___x_2100_);
v___x_2102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2102_, 0, v___y_2083_);
lean_ctor_set(v___x_2102_, 1, v___x_2101_);
return v___x_2102_;
}
}
else
{
lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; 
v___x_2103_ = lean_nat_abs(v_k_2047_);
lean_dec(v_k_2047_);
v___x_2104_ = l_Lean_mkNatLit(v___x_2103_);
v___x_2105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2105_, 0, v___y_2083_);
lean_ctor_set(v___x_2105_, 1, v___x_2104_);
return v___x_2105_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly___lam__0___boxed(lean_object* v_mod_2111_, lean_object* v___x_2112_, lean_object* v_vars_2113_, lean_object* v_one_x3f_2114_, lean_object* v_k_2115_, lean_object* v_x_2116_){
_start:
{
lean_object* v_res_2117_; 
v_res_2117_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly___lam__0(v_mod_2111_, v___x_2112_, v_vars_2113_, v_one_x3f_2114_, v_k_2115_, v_x_2116_);
lean_dec(v_one_x3f_2114_);
lean_dec_ref(v_vars_2113_);
lean_dec_ref(v___x_2112_);
return v_res_2117_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly(lean_object* v_mod_2118_, lean_object* v_vars_2119_, lean_object* v_one_x3f_2120_, lean_object* v_p_2121_){
_start:
{
lean_object* v___x_2122_; lean_object* v_term_2123_; lean_object* v___x_2124_; 
v___x_2122_ = l_Lean_instInhabitedExpr;
lean_inc_ref(v_mod_2118_);
v_term_2123_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly___lam__0___boxed), 6, 4);
lean_closure_set(v_term_2123_, 0, v_mod_2118_);
lean_closure_set(v_term_2123_, 1, v___x_2122_);
lean_closure_set(v_term_2123_, 2, v_vars_2119_);
lean_closure_set(v_term_2123_, 3, v_one_x3f_2120_);
v___x_2124_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly_go(v_mod_2118_, v_term_2123_, v_p_2121_);
return v___x_2124_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__3(void){
_start:
{
lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; 
v___x_2133_ = lean_box(0);
v___x_2134_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__2));
v___x_2135_ = l_Lean_mkConst(v___x_2134_, v___x_2133_);
return v___x_2135_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__6(void){
_start:
{
lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; 
v___x_2143_ = lean_box(0);
v___x_2144_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__5));
v___x_2145_ = l_Lean_mkConst(v___x_2144_, v___x_2143_);
return v___x_2145_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__9(void){
_start:
{
lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; 
v___x_2153_ = lean_box(0);
v___x_2154_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__8));
v___x_2155_ = l_Lean_mkConst(v___x_2154_, v___x_2153_);
return v___x_2155_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__12(void){
_start:
{
lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; 
v___x_2163_ = lean_box(0);
v___x_2164_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__11));
v___x_2165_ = l_Lean_mkConst(v___x_2164_, v___x_2163_);
return v___x_2165_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__14(void){
_start:
{
lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; 
v___x_2172_ = lean_box(0);
v___x_2173_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__13));
v___x_2174_ = l_Lean_mkConst(v___x_2173_, v___x_2172_);
return v___x_2174_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__17(void){
_start:
{
lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; 
v___x_2182_ = lean_box(0);
v___x_2183_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__16));
v___x_2184_ = l_Lean_mkConst(v___x_2183_, v___x_2182_);
return v___x_2184_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__20(void){
_start:
{
lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; 
v___x_2192_ = lean_box(0);
v___x_2193_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__19));
v___x_2194_ = l_Lean_mkConst(v___x_2193_, v___x_2192_);
return v___x_2194_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(lean_object* v_x_2195_){
_start:
{
switch(lean_obj_tag(v_x_2195_))
{
case 0:
{
lean_object* v___x_2196_; 
v___x_2196_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__3);
return v___x_2196_;
}
case 1:
{
lean_object* v_i_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; 
v_i_2197_ = lean_ctor_get(v_x_2195_, 0);
lean_inc(v_i_2197_);
lean_dec_ref_known(v_x_2195_, 1);
v___x_2198_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__6, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__6);
v___x_2199_ = l_Lean_mkRawNatLit(v_i_2197_);
v___x_2200_ = l_Lean_Expr_app___override(v___x_2198_, v___x_2199_);
return v___x_2200_;
}
case 2:
{
lean_object* v_a_2201_; lean_object* v_b_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; 
v_a_2201_ = lean_ctor_get(v_x_2195_, 0);
lean_inc(v_a_2201_);
v_b_2202_ = lean_ctor_get(v_x_2195_, 1);
lean_inc(v_b_2202_);
lean_dec_ref_known(v_x_2195_, 2);
v___x_2203_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__9, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__9_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__9);
v___x_2204_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_2201_);
v___x_2205_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_b_2202_);
v___x_2206_ = l_Lean_mkAppB(v___x_2203_, v___x_2204_, v___x_2205_);
return v___x_2206_;
}
case 3:
{
lean_object* v_a_2207_; lean_object* v_b_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; 
v_a_2207_ = lean_ctor_get(v_x_2195_, 0);
lean_inc(v_a_2207_);
v_b_2208_ = lean_ctor_get(v_x_2195_, 1);
lean_inc(v_b_2208_);
lean_dec_ref_known(v_x_2195_, 2);
v___x_2209_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__12, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__12_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__12);
v___x_2210_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_2207_);
v___x_2211_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_b_2208_);
v___x_2212_ = l_Lean_mkAppB(v___x_2209_, v___x_2210_, v___x_2211_);
return v___x_2212_;
}
case 4:
{
lean_object* v_a_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; 
v_a_2213_ = lean_ctor_get(v_x_2195_, 0);
lean_inc(v_a_2213_);
lean_dec_ref_known(v_x_2195_, 1);
v___x_2214_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__14, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__14_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__14);
v___x_2215_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_2213_);
v___x_2216_ = l_Lean_Expr_app___override(v___x_2214_, v___x_2215_);
return v___x_2216_;
}
case 5:
{
lean_object* v_k_2217_; lean_object* v_a_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; 
v_k_2217_ = lean_ctor_get(v_x_2195_, 0);
lean_inc(v_k_2217_);
v_a_2218_ = lean_ctor_get(v_x_2195_, 1);
lean_inc(v_a_2218_);
lean_dec_ref_known(v_x_2195_, 2);
v___x_2219_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__17, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__17_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__17);
v___x_2220_ = l_Lean_mkRawNatLit(v_k_2217_);
v___x_2221_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_2218_);
v___x_2222_ = l_Lean_mkAppB(v___x_2219_, v___x_2220_, v___x_2221_);
return v___x_2222_;
}
default: 
{
lean_object* v_k_2223_; lean_object* v_a_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; 
v_k_2223_ = lean_ctor_get(v_x_2195_, 0);
lean_inc(v_k_2223_);
v_a_2224_ = lean_ctor_get(v_x_2195_, 1);
lean_inc(v_a_2224_);
lean_dec_ref_known(v_x_2195_, 2);
v___x_2225_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__20, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__20_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__20);
v___x_2226_ = l_Lean_Meta_Sym_Arith_mkIntLitK(v_k_2223_);
lean_dec(v_k_2223_);
v___x_2227_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_2224_);
v___x_2228_ = l_Lean_mkAppB(v___x_2225_, v___x_2226_, v___x_2227_);
return v___x_2228_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__0(lean_object* v___y_2229_){
_start:
{
lean_inc_ref(v___y_2229_);
return v___y_2229_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__0___boxed(lean_object* v___y_2230_){
_start:
{
lean_object* v_res_2231_; 
v_res_2231_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__0(v___y_2230_);
lean_dec_ref(v___y_2230_);
return v_res_2231_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__1(lean_object* v_vars_2232_, lean_object* v_x_2233_){
_start:
{
lean_object* v___x_2234_; 
v___x_2234_ = lean_array_fget_borrowed(v_vars_2232_, v_x_2233_);
lean_inc(v___x_2234_);
return v___x_2234_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__1___boxed(lean_object* v_vars_2235_, lean_object* v_x_2236_){
_start:
{
lean_object* v_res_2237_; 
v_res_2237_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__1(v_vars_2235_, v_x_2236_);
lean_dec(v_x_2236_);
lean_dec_ref(v_vars_2235_);
return v_res_2237_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate(lean_object* v_mod_2254_, lean_object* v_vars_2255_, lean_object* v_lhs_2256_, lean_object* v_rhs_2257_, lean_object* v_lhsRe_2258_, lean_object* v_rhsRe_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_){
_start:
{
lean_object* v___y_2266_; lean_object* v___y_2267_; lean_object* v_ctx_2286_; lean_object* v___x_2290_; lean_object* v___x_2291_; uint8_t v___x_2292_; 
v___x_2290_ = lean_unsigned_to_nat(0u);
v___x_2291_ = lean_array_get_size(v_vars_2255_);
v___x_2292_ = lean_nat_dec_lt(v___x_2290_, v___x_2291_);
if (v___x_2292_ == 0)
{
lean_object* v_type_2293_; lean_object* v_zeroNum_2294_; lean_object* v___f_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; 
lean_dec_ref(v_vars_2255_);
v_type_2293_ = lean_ctor_get(v_mod_2254_, 1);
v_zeroNum_2294_ = lean_ctor_get(v_mod_2254_, 6);
v___f_2295_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__6));
lean_inc_ref(v_zeroNum_2294_);
v___x_2296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2296_, 0, v_zeroNum_2294_);
lean_inc_ref(v_type_2293_);
v___x_2297_ = l_Lean_RArray_toExpr___redArg(v_type_2293_, v___f_2295_, v___x_2296_, v_a_2260_, v_a_2261_, v_a_2262_, v_a_2263_);
if (lean_obj_tag(v___x_2297_) == 0)
{
lean_object* v_a_2298_; 
v_a_2298_ = lean_ctor_get(v___x_2297_, 0);
lean_inc(v_a_2298_);
lean_dec_ref_known(v___x_2297_, 1);
v_ctx_2286_ = v_a_2298_;
goto v___jp_2285_;
}
else
{
lean_dec(v_rhsRe_2259_);
lean_dec(v_lhsRe_2258_);
lean_dec_ref(v_rhs_2257_);
lean_dec_ref(v_lhs_2256_);
lean_dec_ref(v_mod_2254_);
return v___x_2297_;
}
}
else
{
lean_object* v_type_2299_; lean_object* v___f_2300_; lean_object* v___f_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; 
v_type_2299_ = lean_ctor_get(v_mod_2254_, 1);
v___f_2300_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2300_, 0, v_vars_2255_);
v___f_2301_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__6));
v___x_2302_ = l_Lean_RArray_ofFn___redArg(v___x_2291_, v___f_2300_);
lean_inc_ref(v_type_2299_);
v___x_2303_ = l_Lean_RArray_toExpr___redArg(v_type_2299_, v___f_2301_, v___x_2302_, v_a_2260_, v_a_2261_, v_a_2262_, v_a_2263_);
if (lean_obj_tag(v___x_2303_) == 0)
{
lean_object* v_a_2304_; 
v_a_2304_ = lean_ctor_get(v___x_2303_, 0);
lean_inc(v_a_2304_);
lean_dec_ref_known(v___x_2303_, 1);
v_ctx_2286_ = v_a_2304_;
goto v___jp_2285_;
}
else
{
lean_dec(v_rhsRe_2259_);
lean_dec(v_lhsRe_2258_);
lean_dec_ref(v_rhs_2257_);
lean_dec_ref(v_lhs_2256_);
lean_dec_ref(v_mod_2254_);
return v___x_2303_;
}
}
v___jp_2265_:
{
lean_object* v_type_2268_; lean_object* v_u_2269_; lean_object* v_inst_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v_h_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; 
v_type_2268_ = lean_ctor_get(v_mod_2254_, 1);
lean_inc_ref_n(v_type_2268_, 2);
v_u_2269_ = lean_ctor_get(v_mod_2254_, 2);
lean_inc_n(v_u_2269_, 2);
v_inst_2270_ = lean_ctor_get(v_mod_2254_, 3);
lean_inc_ref(v_inst_2270_);
lean_dec_ref(v_mod_2254_);
v___x_2271_ = lean_box(0);
v___x_2272_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2272_, 0, v_u_2269_);
lean_ctor_set(v___x_2272_, 1, v___x_2271_);
lean_inc(v___y_2267_);
v___x_2273_ = l_Lean_mkConst(v___y_2267_, v___x_2272_);
v___x_2274_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_lhsRe_2258_);
v___x_2275_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_rhsRe_2259_);
v___x_2276_ = l_Lean_eagerReflBoolTrue;
v_h_2277_ = l_Lean_mkApp6(v___x_2273_, v_type_2268_, v_inst_2270_, v___y_2266_, v___x_2274_, v___x_2275_, v___x_2276_);
v___x_2278_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__1));
v___x_2279_ = l_Lean_Level_succ___override(v_u_2269_);
v___x_2280_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2280_, 0, v___x_2279_);
lean_ctor_set(v___x_2280_, 1, v___x_2271_);
v___x_2281_ = l_Lean_mkConst(v___x_2278_, v___x_2280_);
v___x_2282_ = l_Lean_mkApp3(v___x_2281_, v_type_2268_, v_lhs_2256_, v_rhs_2257_);
v___x_2283_ = l_Lean_Meta_mkExpectedPropHint(v_h_2277_, v___x_2282_);
v___x_2284_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2284_, 0, v___x_2283_);
return v___x_2284_;
}
v___jp_2285_:
{
uint8_t v_integers_2287_; 
v_integers_2287_ = lean_ctor_get_uint8(v_mod_2254_, sizeof(void*)*11);
if (v_integers_2287_ == 0)
{
lean_object* v___x_2288_; 
v___x_2288_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__3));
v___y_2266_ = v_ctx_2286_;
v___y_2267_ = v___x_2288_;
goto v___jp_2265_;
}
else
{
lean_object* v___x_2289_; 
v___x_2289_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__5));
v___y_2266_ = v_ctx_2286_;
v___y_2267_ = v___x_2289_;
goto v___jp_2265_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___boxed(lean_object* v_mod_2305_, lean_object* v_vars_2306_, lean_object* v_lhs_2307_, lean_object* v_rhs_2308_, lean_object* v_lhsRe_2309_, lean_object* v_rhsRe_2310_, lean_object* v_a_2311_, lean_object* v_a_2312_, lean_object* v_a_2313_, lean_object* v_a_2314_, lean_object* v_a_2315_){
_start:
{
lean_object* v_res_2316_; 
v_res_2316_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate(v_mod_2305_, v_vars_2306_, v_lhs_2307_, v_rhs_2308_, v_lhsRe_2309_, v_rhsRe_2310_, v_a_2311_, v_a_2312_, v_a_2313_, v_a_2314_);
lean_dec(v_a_2314_);
lean_dec_ref(v_a_2313_);
lean_dec(v_a_2312_);
lean_dec_ref(v_a_2311_);
return v_res_2316_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__0(lean_object* v_x1_2317_, lean_object* v_x2_2318_, lean_object* v_x3_2319_){
_start:
{
lean_object* v___x_2320_; 
v___x_2320_ = lean_array_push(v_x1_2317_, v_x2_2318_);
return v___x_2320_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__1(lean_object* v___x_2321_, lean_object* v_vars_2322_, lean_object* v_i_2323_, lean_object* v_j_2324_){
_start:
{
lean_object* v___x_2325_; lean_object* v___x_2326_; uint8_t v___x_2327_; 
v___x_2325_ = lean_array_get_borrowed(v___x_2321_, v_vars_2322_, v_j_2324_);
v___x_2326_ = lean_array_get_borrowed(v___x_2321_, v_vars_2322_, v_i_2323_);
v___x_2327_ = lean_expr_lt(v___x_2325_, v___x_2326_);
return v___x_2327_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__1___boxed(lean_object* v___x_2328_, lean_object* v_vars_2329_, lean_object* v_i_2330_, lean_object* v_j_2331_){
_start:
{
uint8_t v_res_2332_; lean_object* v_r_2333_; 
v_res_2332_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__1(v___x_2328_, v_vars_2329_, v_i_2330_, v_j_2331_);
lean_dec(v_j_2331_);
lean_dec(v_i_2330_);
lean_dec_ref(v_vars_2329_);
lean_dec_ref(v___x_2328_);
v_r_2333_ = lean_box(v_res_2332_);
return v_r_2333_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__2(lean_object* v___x_2334_, lean_object* v_vars_2335_, lean_object* v_x_2336_){
_start:
{
lean_object* v___x_2337_; 
v___x_2337_ = lean_array_get_borrowed(v___x_2334_, v_vars_2335_, v_x_2336_);
lean_inc(v___x_2337_);
return v___x_2337_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__2___boxed(lean_object* v___x_2338_, lean_object* v_vars_2339_, lean_object* v_x_2340_){
_start:
{
lean_object* v_res_2341_; 
v_res_2341_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__2(v___x_2338_, v_vars_2339_, v_x_2340_);
lean_dec(v_x_2340_);
lean_dec_ref(v_vars_2339_);
lean_dec_ref(v___x_2338_);
return v_res_2341_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__3(lean_object* v___x_2342_, lean_object* v___f_2343_, lean_object* v_acc_2344_, lean_object* v_l_2345_){
_start:
{
lean_object* v___x_2346_; 
v___x_2346_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_2342_, v___f_2343_, v_acc_2344_, v_l_2345_);
return v___x_2346_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__0(void){
_start:
{
lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; 
v___x_2347_ = lean_box(0);
v___x_2348_ = lean_unsigned_to_nat(16u);
v___x_2349_ = lean_mk_array(v___x_2348_, v___x_2347_);
return v___x_2349_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__1(void){
_start:
{
lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; 
v___x_2350_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__0);
v___x_2351_ = lean_unsigned_to_nat(0u);
v___x_2352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2352_, 0, v___x_2351_);
lean_ctor_set(v___x_2352_, 1, v___x_2350_);
return v___x_2352_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4(lean_object* v_re_2372_, lean_object* v___x_2373_, lean_object* v_toPure_2374_, lean_object* v___f_2375_, lean_object* v_____x_2376_){
_start:
{
lean_object* v_fst_2377_; lean_object* v_snd_2378_; lean_object* v___x_2380_; uint8_t v_isShared_2381_; uint8_t v_isSharedCheck_2435_; 
v_fst_2377_ = lean_ctor_get(v_____x_2376_, 0);
v_snd_2378_ = lean_ctor_get(v_____x_2376_, 1);
v_isSharedCheck_2435_ = !lean_is_exclusive(v_____x_2376_);
if (v_isSharedCheck_2435_ == 0)
{
v___x_2380_ = v_____x_2376_;
v_isShared_2381_ = v_isSharedCheck_2435_;
goto v_resetjp_2379_;
}
else
{
lean_inc(v_snd_2378_);
lean_inc(v_fst_2377_);
lean_dec(v_____x_2376_);
v___x_2380_ = lean_box(0);
v_isShared_2381_ = v_isSharedCheck_2435_;
goto v_resetjp_2379_;
}
v_resetjp_2379_:
{
lean_object* v_vars_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v_size_2386_; lean_object* v_buckets_2387_; lean_object* v___x_2389_; uint8_t v_isShared_2390_; uint8_t v_isSharedCheck_2434_; 
v_vars_2382_ = lean_ctor_get(v_fst_2377_, 0);
lean_inc_ref(v_vars_2382_);
lean_dec(v_fst_2377_);
v___x_2383_ = lean_unsigned_to_nat(0u);
v___x_2384_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__1, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__1);
v___x_2385_ = l_Lean_Grind_Linarith_Expr_collectVars(v_re_2372_, v___x_2384_);
v_size_2386_ = lean_ctor_get(v___x_2385_, 0);
v_buckets_2387_ = lean_ctor_get(v___x_2385_, 1);
v_isSharedCheck_2434_ = !lean_is_exclusive(v___x_2385_);
if (v_isSharedCheck_2434_ == 0)
{
v___x_2389_ = v___x_2385_;
v_isShared_2390_ = v_isSharedCheck_2434_;
goto v_resetjp_2388_;
}
else
{
lean_inc(v_buckets_2387_);
lean_inc(v_size_2386_);
lean_dec(v___x_2385_);
v___x_2389_ = lean_box(0);
v_isShared_2390_ = v_isSharedCheck_2434_;
goto v_resetjp_2388_;
}
v_resetjp_2388_:
{
lean_object* v___f_2391_; lean_object* v___f_2392_; lean_object* v___y_2394_; lean_object* v___y_2408_; lean_object* v___y_2409_; lean_object* v___y_2410_; lean_object* v___y_2411_; lean_object* v___y_2414_; lean_object* v___y_2415_; lean_object* v___y_2416_; lean_object* v___y_2417_; lean_object* v___y_2420_; lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; uint8_t v___x_2429_; 
lean_inc_ref(v_vars_2382_);
lean_inc_ref(v___x_2373_);
v___f_2391_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2391_, 0, v___x_2373_);
lean_closure_set(v___f_2391_, 1, v_vars_2382_);
v___f_2392_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_2392_, 0, v___x_2373_);
lean_closure_set(v___f_2392_, 1, v_vars_2382_);
v___x_2426_ = lean_mk_empty_array_with_capacity(v_size_2386_);
lean_dec(v_size_2386_);
v___x_2427_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__11));
v___x_2428_ = lean_array_get_size(v_buckets_2387_);
v___x_2429_ = lean_nat_dec_lt(v___x_2383_, v___x_2428_);
if (v___x_2429_ == 0)
{
lean_dec_ref(v_buckets_2387_);
lean_dec_ref(v___f_2375_);
v___y_2420_ = v___x_2426_;
goto v___jp_2419_;
}
else
{
lean_object* v___f_2430_; size_t v___x_2431_; size_t v___x_2432_; lean_object* v___x_2433_; 
v___f_2430_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__3), 4, 2);
lean_closure_set(v___f_2430_, 0, v___x_2427_);
lean_closure_set(v___f_2430_, 1, v___f_2375_);
v___x_2431_ = ((size_t)0ULL);
v___x_2432_ = lean_usize_of_nat(v___x_2428_);
v___x_2433_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2427_, v___f_2430_, v_buckets_2387_, v___x_2431_, v___x_2432_, v___x_2426_);
v___y_2420_ = v___x_2433_;
goto v___jp_2419_;
}
v___jp_2393_:
{
lean_object* v___x_2395_; lean_object* v___x_2396_; size_t v_sz_2397_; size_t v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2401_; 
v___x_2395_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__11));
v___x_2396_ = l_Lean_Meta_Grind_mkVarRename(v___y_2394_);
v_sz_2397_ = lean_array_size(v___y_2394_);
v___x_2398_ = ((size_t)0ULL);
v___x_2399_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2395_, v___f_2392_, v_sz_2397_, v___x_2398_, v___y_2394_);
if (v_isShared_2381_ == 0)
{
lean_ctor_set(v___x_2380_, 1, v___x_2399_);
lean_ctor_set(v___x_2380_, 0, v___x_2396_);
v___x_2401_ = v___x_2380_;
goto v_reusejp_2400_;
}
else
{
lean_object* v_reuseFailAlloc_2406_; 
v_reuseFailAlloc_2406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2406_, 0, v___x_2396_);
lean_ctor_set(v_reuseFailAlloc_2406_, 1, v___x_2399_);
v___x_2401_ = v_reuseFailAlloc_2406_;
goto v_reusejp_2400_;
}
v_reusejp_2400_:
{
lean_object* v___x_2403_; 
if (v_isShared_2390_ == 0)
{
lean_ctor_set(v___x_2389_, 1, v_snd_2378_);
lean_ctor_set(v___x_2389_, 0, v___x_2401_);
v___x_2403_ = v___x_2389_;
goto v_reusejp_2402_;
}
else
{
lean_object* v_reuseFailAlloc_2405_; 
v_reuseFailAlloc_2405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2405_, 0, v___x_2401_);
lean_ctor_set(v_reuseFailAlloc_2405_, 1, v_snd_2378_);
v___x_2403_ = v_reuseFailAlloc_2405_;
goto v_reusejp_2402_;
}
v_reusejp_2402_:
{
lean_object* v___x_2404_; 
v___x_2404_ = lean_apply_2(v_toPure_2374_, lean_box(0), v___x_2403_);
return v___x_2404_;
}
}
}
v___jp_2407_:
{
lean_object* v___x_2412_; 
v___x_2412_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2391_, v___y_2408_, v___y_2410_, v___y_2409_, v___y_2411_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2411_);
lean_dec(v___y_2408_);
v___y_2394_ = v___x_2412_;
goto v___jp_2393_;
}
v___jp_2413_:
{
uint8_t v___x_2418_; 
v___x_2418_ = lean_nat_dec_le(v___y_2417_, v___y_2415_);
if (v___x_2418_ == 0)
{
lean_dec(v___y_2415_);
lean_inc(v___y_2417_);
v___y_2408_ = v___y_2414_;
v___y_2409_ = v___y_2417_;
v___y_2410_ = v___y_2416_;
v___y_2411_ = v___y_2417_;
goto v___jp_2407_;
}
else
{
v___y_2408_ = v___y_2414_;
v___y_2409_ = v___y_2417_;
v___y_2410_ = v___y_2416_;
v___y_2411_ = v___y_2415_;
goto v___jp_2407_;
}
}
v___jp_2419_:
{
lean_object* v___x_2421_; uint8_t v___x_2422_; 
v___x_2421_ = lean_array_get_size(v___y_2420_);
v___x_2422_ = lean_nat_dec_eq(v___x_2421_, v___x_2383_);
if (v___x_2422_ == 0)
{
lean_object* v___x_2423_; lean_object* v___x_2424_; uint8_t v___x_2425_; 
v___x_2423_ = lean_unsigned_to_nat(1u);
v___x_2424_ = lean_nat_sub(v___x_2421_, v___x_2423_);
v___x_2425_ = lean_nat_dec_le(v___x_2383_, v___x_2424_);
if (v___x_2425_ == 0)
{
lean_inc(v___x_2424_);
v___y_2414_ = v___x_2421_;
v___y_2415_ = v___x_2424_;
v___y_2416_ = v___y_2420_;
v___y_2417_ = v___x_2424_;
goto v___jp_2413_;
}
else
{
v___y_2414_ = v___x_2421_;
v___y_2415_ = v___x_2424_;
v___y_2416_ = v___y_2420_;
v___y_2417_ = v___x_2383_;
goto v___jp_2413_;
}
}
else
{
lean_dec_ref(v___f_2391_);
v___y_2394_ = v___y_2420_;
goto v___jp_2393_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg(lean_object* v_inst_2437_, lean_object* v_re_2438_, lean_object* v_a_2439_){
_start:
{
lean_object* v_toApplicative_2440_; lean_object* v_toBind_2441_; lean_object* v___x_2443_; uint8_t v_isShared_2444_; uint8_t v_isSharedCheck_2454_; 
v_toApplicative_2440_ = lean_ctor_get(v_inst_2437_, 0);
v_toBind_2441_ = lean_ctor_get(v_inst_2437_, 1);
v_isSharedCheck_2454_ = !lean_is_exclusive(v_inst_2437_);
if (v_isSharedCheck_2454_ == 0)
{
v___x_2443_ = v_inst_2437_;
v_isShared_2444_ = v_isSharedCheck_2454_;
goto v_resetjp_2442_;
}
else
{
lean_inc(v_toBind_2441_);
lean_inc(v_toApplicative_2440_);
lean_dec(v_inst_2437_);
v___x_2443_ = lean_box(0);
v_isShared_2444_ = v_isSharedCheck_2454_;
goto v_resetjp_2442_;
}
v_resetjp_2442_:
{
lean_object* v_toPure_2445_; lean_object* v___f_2446_; lean_object* v___x_2447_; lean_object* v___f_2448_; lean_object* v___x_2450_; 
v_toPure_2445_ = lean_ctor_get(v_toApplicative_2440_, 1);
lean_inc_n(v_toPure_2445_, 2);
lean_dec_ref(v_toApplicative_2440_);
v___f_2446_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___closed__0));
v___x_2447_ = l_Lean_instInhabitedExpr;
v___f_2448_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4), 5, 4);
lean_closure_set(v___f_2448_, 0, v_re_2438_);
lean_closure_set(v___f_2448_, 1, v___x_2447_);
lean_closure_set(v___f_2448_, 2, v_toPure_2445_);
lean_closure_set(v___f_2448_, 3, v___f_2446_);
lean_inc_ref(v_a_2439_);
if (v_isShared_2444_ == 0)
{
lean_ctor_set(v___x_2443_, 1, v_a_2439_);
lean_ctor_set(v___x_2443_, 0, v_a_2439_);
v___x_2450_ = v___x_2443_;
goto v_reusejp_2449_;
}
else
{
lean_object* v_reuseFailAlloc_2453_; 
v_reuseFailAlloc_2453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2453_, 0, v_a_2439_);
lean_ctor_set(v_reuseFailAlloc_2453_, 1, v_a_2439_);
v___x_2450_ = v_reuseFailAlloc_2453_;
goto v_reusejp_2449_;
}
v_reusejp_2449_:
{
lean_object* v___x_2451_; lean_object* v___x_2452_; 
v___x_2451_ = lean_apply_2(v_toPure_2445_, lean_box(0), v___x_2450_);
v___x_2452_ = lean_apply_4(v_toBind_2441_, lean_box(0), lean_box(0), v___x_2451_, v___f_2448_);
return v___x_2452_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars(lean_object* v_m_2455_, lean_object* v_inst_2456_, lean_object* v_re_2457_, lean_object* v_a_2458_, lean_object* v_a_2459_){
_start:
{
lean_object* v___x_2460_; 
v___x_2460_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg(v_inst_2456_, v_re_2457_, v_a_2459_);
return v___x_2460_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___boxed(lean_object* v_m_2461_, lean_object* v_inst_2462_, lean_object* v_re_2463_, lean_object* v_a_2464_, lean_object* v_a_2465_){
_start:
{
lean_object* v_res_2466_; 
v_res_2466_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars(v_m_2461_, v_inst_2462_, v_re_2463_, v_a_2464_, v_a_2465_);
lean_dec_ref(v_a_2464_);
return v_res_2466_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg(lean_object* v_a_2467_, lean_object* v_x_2468_){
_start:
{
if (lean_obj_tag(v_x_2468_) == 0)
{
lean_object* v___x_2469_; 
v___x_2469_ = lean_box(0);
return v___x_2469_;
}
else
{
lean_object* v_key_2470_; lean_object* v_value_2471_; lean_object* v_tail_2472_; uint8_t v___x_2473_; 
v_key_2470_ = lean_ctor_get(v_x_2468_, 0);
v_value_2471_ = lean_ctor_get(v_x_2468_, 1);
v_tail_2472_ = lean_ctor_get(v_x_2468_, 2);
v___x_2473_ = lean_nat_dec_eq(v_key_2470_, v_a_2467_);
if (v___x_2473_ == 0)
{
v_x_2468_ = v_tail_2472_;
goto _start;
}
else
{
lean_object* v___x_2475_; 
lean_inc(v_value_2471_);
v___x_2475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2475_, 0, v_value_2471_);
return v___x_2475_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg___boxed(lean_object* v_a_2476_, lean_object* v_x_2477_){
_start:
{
lean_object* v_res_2478_; 
v_res_2478_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg(v_a_2476_, v_x_2477_);
lean_dec(v_x_2477_);
lean_dec(v_a_2476_);
return v_res_2478_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg(lean_object* v_m_2479_, lean_object* v_a_2480_){
_start:
{
lean_object* v_buckets_2481_; lean_object* v___x_2482_; uint64_t v___x_2483_; uint64_t v___x_2484_; uint64_t v___x_2485_; uint64_t v_fold_2486_; uint64_t v___x_2487_; uint64_t v___x_2488_; uint64_t v___x_2489_; size_t v___x_2490_; size_t v___x_2491_; size_t v___x_2492_; size_t v___x_2493_; size_t v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; 
v_buckets_2481_ = lean_ctor_get(v_m_2479_, 1);
v___x_2482_ = lean_array_get_size(v_buckets_2481_);
v___x_2483_ = lean_uint64_of_nat(v_a_2480_);
v___x_2484_ = 32ULL;
v___x_2485_ = lean_uint64_shift_right(v___x_2483_, v___x_2484_);
v_fold_2486_ = lean_uint64_xor(v___x_2483_, v___x_2485_);
v___x_2487_ = 16ULL;
v___x_2488_ = lean_uint64_shift_right(v_fold_2486_, v___x_2487_);
v___x_2489_ = lean_uint64_xor(v_fold_2486_, v___x_2488_);
v___x_2490_ = lean_uint64_to_usize(v___x_2489_);
v___x_2491_ = lean_usize_of_nat(v___x_2482_);
v___x_2492_ = ((size_t)1ULL);
v___x_2493_ = lean_usize_sub(v___x_2491_, v___x_2492_);
v___x_2494_ = lean_usize_land(v___x_2490_, v___x_2493_);
v___x_2495_ = lean_array_uget_borrowed(v_buckets_2481_, v___x_2494_);
v___x_2496_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg(v_a_2480_, v___x_2495_);
return v___x_2496_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg___boxed(lean_object* v_m_2497_, lean_object* v_a_2498_){
_start:
{
lean_object* v_res_2499_; 
v_res_2499_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg(v_m_2497_, v_a_2498_);
lean_dec(v_a_2498_);
lean_dec_ref(v_m_2497_);
return v_res_2499_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms(lean_object* v_f_2500_, lean_object* v_a_2501_, lean_object* v_a_2502_){
_start:
{
if (lean_obj_tag(v_a_2501_) == 0)
{
return v_a_2502_;
}
else
{
lean_object* v_k_2503_; lean_object* v_v_2504_; lean_object* v_p_2505_; lean_object* v___y_2507_; lean_object* v___x_2511_; 
v_k_2503_ = lean_ctor_get(v_a_2501_, 0);
v_v_2504_ = lean_ctor_get(v_a_2501_, 1);
v_p_2505_ = lean_ctor_get(v_a_2501_, 2);
v___x_2511_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg(v_f_2500_, v_v_2504_);
if (lean_obj_tag(v___x_2511_) == 0)
{
lean_object* v___x_2512_; 
v___x_2512_ = lean_unsigned_to_nat(0u);
v___y_2507_ = v___x_2512_;
goto v___jp_2506_;
}
else
{
lean_object* v_val_2513_; 
v_val_2513_ = lean_ctor_get(v___x_2511_, 0);
lean_inc(v_val_2513_);
lean_dec_ref_known(v___x_2511_, 1);
v___y_2507_ = v_val_2513_;
goto v___jp_2506_;
}
v___jp_2506_:
{
lean_object* v___x_2508_; lean_object* v___x_2509_; 
lean_inc(v_k_2503_);
v___x_2508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2508_, 0, v_k_2503_);
lean_ctor_set(v___x_2508_, 1, v___y_2507_);
v___x_2509_ = lean_array_push(v_a_2502_, v___x_2508_);
v_a_2501_ = v_p_2505_;
v_a_2502_ = v___x_2509_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms___boxed(lean_object* v_f_2514_, lean_object* v_a_2515_, lean_object* v_a_2516_){
_start:
{
lean_object* v_res_2517_; 
v_res_2517_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms(v_f_2514_, v_a_2515_, v_a_2516_);
lean_dec(v_a_2515_);
lean_dec_ref(v_f_2514_);
return v_res_2517_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0(lean_object* v_00_u03b2_2518_, lean_object* v_m_2519_, lean_object* v_a_2520_){
_start:
{
lean_object* v___x_2521_; 
v___x_2521_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg(v_m_2519_, v_a_2520_);
return v___x_2521_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___boxed(lean_object* v_00_u03b2_2522_, lean_object* v_m_2523_, lean_object* v_a_2524_){
_start:
{
lean_object* v_res_2525_; 
v_res_2525_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0(v_00_u03b2_2522_, v_m_2523_, v_a_2524_);
lean_dec(v_a_2524_);
lean_dec_ref(v_m_2523_);
return v_res_2525_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0(lean_object* v_00_u03b2_2526_, lean_object* v_a_2527_, lean_object* v_x_2528_){
_start:
{
lean_object* v___x_2529_; 
v___x_2529_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg(v_a_2527_, v_x_2528_);
return v___x_2529_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2530_, lean_object* v_a_2531_, lean_object* v_x_2532_){
_start:
{
lean_object* v_res_2533_; 
v_res_2533_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0(v_00_u03b2_2530_, v_a_2531_, v_x_2532_);
lean_dec(v_x_2532_);
lean_dec(v_a_2531_);
return v_res_2533_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0(lean_object* v_as_2534_, size_t v_i_2535_, size_t v_stop_2536_, lean_object* v_b_2537_){
_start:
{
uint8_t v___x_2538_; 
v___x_2538_ = lean_usize_dec_eq(v_i_2535_, v_stop_2536_);
if (v___x_2538_ == 0)
{
lean_object* v___x_2539_; lean_object* v_fst_2540_; lean_object* v_snd_2541_; lean_object* v___x_2542_; size_t v___x_2543_; size_t v___x_2544_; 
v___x_2539_ = lean_array_uget_borrowed(v_as_2534_, v_i_2535_);
v_fst_2540_ = lean_ctor_get(v___x_2539_, 0);
v_snd_2541_ = lean_ctor_get(v___x_2539_, 1);
lean_inc(v_snd_2541_);
lean_inc(v_fst_2540_);
v___x_2542_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2542_, 0, v_fst_2540_);
lean_ctor_set(v___x_2542_, 1, v_snd_2541_);
lean_ctor_set(v___x_2542_, 2, v_b_2537_);
v___x_2543_ = ((size_t)1ULL);
v___x_2544_ = lean_usize_add(v_i_2535_, v___x_2543_);
v_i_2535_ = v___x_2544_;
v_b_2537_ = v___x_2542_;
goto _start;
}
else
{
return v_b_2537_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0___boxed(lean_object* v_as_2546_, lean_object* v_i_2547_, lean_object* v_stop_2548_, lean_object* v_b_2549_){
_start:
{
size_t v_i_boxed_2550_; size_t v_stop_boxed_2551_; lean_object* v_res_2552_; 
v_i_boxed_2550_ = lean_unbox_usize(v_i_2547_);
lean_dec(v_i_2547_);
v_stop_boxed_2551_ = lean_unbox_usize(v_stop_2548_);
lean_dec(v_stop_2548_);
v_res_2552_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0(v_as_2546_, v_i_boxed_2550_, v_stop_boxed_2551_, v_b_2549_);
lean_dec_ref(v_as_2546_);
return v_res_2552_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___lam__0(lean_object* v_a_2553_, lean_object* v_b_2554_){
_start:
{
lean_object* v_snd_2555_; lean_object* v_snd_2556_; uint8_t v___x_2557_; 
v_snd_2555_ = lean_ctor_get(v_a_2553_, 1);
v_snd_2556_ = lean_ctor_get(v_b_2554_, 1);
v___x_2557_ = lean_nat_dec_lt(v_snd_2555_, v_snd_2556_);
return v___x_2557_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___lam__0___boxed(lean_object* v_a_2558_, lean_object* v_b_2559_){
_start:
{
uint8_t v_res_2560_; lean_object* v_r_2561_; 
v_res_2560_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___lam__0(v_a_2558_, v_b_2559_);
lean_dec_ref(v_b_2559_);
lean_dec_ref(v_a_2558_);
v_r_2561_ = lean_box(v_res_2560_);
return v_r_2561_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1___redArg(lean_object* v_hi_2562_, lean_object* v_pivot_2563_, lean_object* v_as_2564_, lean_object* v_i_2565_, lean_object* v_k_2566_){
_start:
{
uint8_t v___x_2567_; 
v___x_2567_ = lean_nat_dec_lt(v_k_2566_, v_hi_2562_);
if (v___x_2567_ == 0)
{
lean_object* v___x_2568_; lean_object* v___x_2569_; 
lean_dec(v_k_2566_);
v___x_2568_ = lean_array_fswap(v_as_2564_, v_i_2565_, v_hi_2562_);
v___x_2569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2569_, 0, v_i_2565_);
lean_ctor_set(v___x_2569_, 1, v___x_2568_);
return v___x_2569_;
}
else
{
lean_object* v___x_2570_; lean_object* v_snd_2571_; lean_object* v_snd_2572_; uint8_t v___x_2573_; 
v___x_2570_ = lean_array_fget_borrowed(v_as_2564_, v_k_2566_);
v_snd_2571_ = lean_ctor_get(v___x_2570_, 1);
v_snd_2572_ = lean_ctor_get(v_pivot_2563_, 1);
v___x_2573_ = lean_nat_dec_lt(v_snd_2571_, v_snd_2572_);
if (v___x_2573_ == 0)
{
lean_object* v___x_2574_; lean_object* v___x_2575_; 
v___x_2574_ = lean_unsigned_to_nat(1u);
v___x_2575_ = lean_nat_add(v_k_2566_, v___x_2574_);
lean_dec(v_k_2566_);
v_k_2566_ = v___x_2575_;
goto _start;
}
else
{
lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; 
v___x_2577_ = lean_array_fswap(v_as_2564_, v_i_2565_, v_k_2566_);
v___x_2578_ = lean_unsigned_to_nat(1u);
v___x_2579_ = lean_nat_add(v_i_2565_, v___x_2578_);
lean_dec(v_i_2565_);
v___x_2580_ = lean_nat_add(v_k_2566_, v___x_2578_);
lean_dec(v_k_2566_);
v_as_2564_ = v___x_2577_;
v_i_2565_ = v___x_2579_;
v_k_2566_ = v___x_2580_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1___redArg___boxed(lean_object* v_hi_2582_, lean_object* v_pivot_2583_, lean_object* v_as_2584_, lean_object* v_i_2585_, lean_object* v_k_2586_){
_start:
{
lean_object* v_res_2587_; 
v_res_2587_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1___redArg(v_hi_2582_, v_pivot_2583_, v_as_2584_, v_i_2585_, v_k_2586_);
lean_dec_ref(v_pivot_2583_);
lean_dec(v_hi_2582_);
return v_res_2587_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(lean_object* v_n_2588_, lean_object* v_as_2589_, lean_object* v_lo_2590_, lean_object* v_hi_2591_){
_start:
{
lean_object* v___y_2593_; uint8_t v___x_2603_; 
v___x_2603_ = lean_nat_dec_lt(v_lo_2590_, v_hi_2591_);
if (v___x_2603_ == 0)
{
lean_dec(v_lo_2590_);
return v_as_2589_;
}
else
{
lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v_mid_2606_; lean_object* v___y_2608_; lean_object* v___y_2614_; lean_object* v___x_2619_; lean_object* v___x_2620_; uint8_t v___x_2621_; 
v___x_2604_ = lean_nat_add(v_lo_2590_, v_hi_2591_);
v___x_2605_ = lean_unsigned_to_nat(1u);
v_mid_2606_ = lean_nat_shiftr(v___x_2604_, v___x_2605_);
lean_dec(v___x_2604_);
v___x_2619_ = lean_array_fget_borrowed(v_as_2589_, v_mid_2606_);
v___x_2620_ = lean_array_fget_borrowed(v_as_2589_, v_lo_2590_);
v___x_2621_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___lam__0(v___x_2619_, v___x_2620_);
if (v___x_2621_ == 0)
{
v___y_2614_ = v_as_2589_;
goto v___jp_2613_;
}
else
{
lean_object* v___x_2622_; 
v___x_2622_ = lean_array_fswap(v_as_2589_, v_lo_2590_, v_mid_2606_);
v___y_2614_ = v___x_2622_;
goto v___jp_2613_;
}
v___jp_2607_:
{
lean_object* v___x_2609_; lean_object* v___x_2610_; uint8_t v___x_2611_; 
v___x_2609_ = lean_array_fget_borrowed(v___y_2608_, v_mid_2606_);
v___x_2610_ = lean_array_fget_borrowed(v___y_2608_, v_hi_2591_);
v___x_2611_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___lam__0(v___x_2609_, v___x_2610_);
if (v___x_2611_ == 0)
{
lean_dec(v_mid_2606_);
v___y_2593_ = v___y_2608_;
goto v___jp_2592_;
}
else
{
lean_object* v___x_2612_; 
v___x_2612_ = lean_array_fswap(v___y_2608_, v_mid_2606_, v_hi_2591_);
lean_dec(v_mid_2606_);
v___y_2593_ = v___x_2612_;
goto v___jp_2592_;
}
}
v___jp_2613_:
{
lean_object* v___x_2615_; lean_object* v___x_2616_; uint8_t v___x_2617_; 
v___x_2615_ = lean_array_fget_borrowed(v___y_2614_, v_hi_2591_);
v___x_2616_ = lean_array_fget_borrowed(v___y_2614_, v_lo_2590_);
v___x_2617_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___lam__0(v___x_2615_, v___x_2616_);
if (v___x_2617_ == 0)
{
v___y_2608_ = v___y_2614_;
goto v___jp_2607_;
}
else
{
lean_object* v___x_2618_; 
v___x_2618_ = lean_array_fswap(v___y_2614_, v_lo_2590_, v_hi_2591_);
v___y_2608_ = v___x_2618_;
goto v___jp_2607_;
}
}
}
v___jp_2592_:
{
lean_object* v_pivot_2594_; lean_object* v___x_2595_; lean_object* v_fst_2596_; lean_object* v_snd_2597_; uint8_t v___x_2598_; 
v_pivot_2594_ = lean_array_fget(v___y_2593_, v_hi_2591_);
lean_inc_n(v_lo_2590_, 2);
v___x_2595_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1___redArg(v_hi_2591_, v_pivot_2594_, v___y_2593_, v_lo_2590_, v_lo_2590_);
lean_dec(v_pivot_2594_);
v_fst_2596_ = lean_ctor_get(v___x_2595_, 0);
lean_inc(v_fst_2596_);
v_snd_2597_ = lean_ctor_get(v___x_2595_, 1);
lean_inc(v_snd_2597_);
lean_dec_ref(v___x_2595_);
v___x_2598_ = lean_nat_dec_le(v_hi_2591_, v_fst_2596_);
if (v___x_2598_ == 0)
{
lean_object* v___x_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; 
v___x_2599_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(v_n_2588_, v_snd_2597_, v_lo_2590_, v_fst_2596_);
v___x_2600_ = lean_unsigned_to_nat(1u);
v___x_2601_ = lean_nat_add(v_fst_2596_, v___x_2600_);
lean_dec(v_fst_2596_);
v_as_2589_ = v___x_2599_;
v_lo_2590_ = v___x_2601_;
goto _start;
}
else
{
lean_dec(v_fst_2596_);
lean_dec(v_lo_2590_);
return v_snd_2597_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___boxed(lean_object* v_n_2623_, lean_object* v_as_2624_, lean_object* v_lo_2625_, lean_object* v_hi_2626_){
_start:
{
lean_object* v_res_2627_; 
v_res_2627_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(v_n_2623_, v_as_2624_, v_lo_2625_, v_hi_2626_);
lean_dec(v_hi_2626_);
lean_dec(v_n_2623_);
return v_res_2627_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(lean_object* v_p_2630_, lean_object* v_f_2631_){
_start:
{
lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___y_2635_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___y_2645_; lean_object* v___y_2646_; uint8_t v___x_2648_; 
v___x_2632_ = lean_box(0);
v___x_2633_ = lean_unsigned_to_nat(0u);
v___x_2641_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___closed__0));
v___x_2642_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms(v_f_2631_, v_p_2630_, v___x_2641_);
v___x_2643_ = lean_array_get_size(v___x_2642_);
v___x_2648_ = lean_nat_dec_eq(v___x_2643_, v___x_2633_);
if (v___x_2648_ == 0)
{
lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___y_2652_; uint8_t v___x_2654_; 
v___x_2649_ = lean_unsigned_to_nat(1u);
v___x_2650_ = lean_nat_sub(v___x_2643_, v___x_2649_);
v___x_2654_ = lean_nat_dec_le(v___x_2633_, v___x_2650_);
if (v___x_2654_ == 0)
{
lean_inc(v___x_2650_);
v___y_2652_ = v___x_2650_;
goto v___jp_2651_;
}
else
{
v___y_2652_ = v___x_2633_;
goto v___jp_2651_;
}
v___jp_2651_:
{
uint8_t v___x_2653_; 
v___x_2653_ = lean_nat_dec_le(v___y_2652_, v___x_2650_);
if (v___x_2653_ == 0)
{
lean_dec(v___x_2650_);
lean_inc(v___y_2652_);
v___y_2645_ = v___y_2652_;
v___y_2646_ = v___y_2652_;
goto v___jp_2644_;
}
else
{
v___y_2645_ = v___y_2652_;
v___y_2646_ = v___x_2650_;
goto v___jp_2644_;
}
}
}
else
{
v___y_2635_ = v___x_2642_;
goto v___jp_2634_;
}
v___jp_2634_:
{
lean_object* v___x_2636_; uint8_t v___x_2637_; 
v___x_2636_ = lean_array_get_size(v___y_2635_);
v___x_2637_ = lean_nat_dec_lt(v___x_2633_, v___x_2636_);
if (v___x_2637_ == 0)
{
lean_dec_ref(v___y_2635_);
return v___x_2632_;
}
else
{
size_t v___x_2638_; size_t v___x_2639_; lean_object* v___x_2640_; 
v___x_2638_ = ((size_t)0ULL);
v___x_2639_ = lean_usize_of_nat(v___x_2636_);
v___x_2640_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0(v___y_2635_, v___x_2638_, v___x_2639_, v___x_2632_);
lean_dec_ref(v___y_2635_);
return v___x_2640_;
}
}
v___jp_2644_:
{
lean_object* v___x_2647_; 
v___x_2647_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(v___x_2643_, v___x_2642_, v___y_2645_, v___y_2646_);
lean_dec(v___y_2646_);
v___y_2635_ = v___x_2647_;
goto v___jp_2634_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___boxed(lean_object* v_p_2655_, lean_object* v_f_2656_){
_start:
{
lean_object* v_res_2657_; 
v_res_2657_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(v_p_2655_, v_f_2656_);
lean_dec_ref(v_f_2656_);
lean_dec(v_p_2655_);
return v_res_2657_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1(lean_object* v_n_2658_, lean_object* v_as_2659_, lean_object* v_lo_2660_, lean_object* v_hi_2661_, lean_object* v_w_2662_, lean_object* v_hlo_2663_, lean_object* v_hhi_2664_){
_start:
{
lean_object* v___x_2665_; 
v___x_2665_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(v_n_2658_, v_as_2659_, v_lo_2660_, v_hi_2661_);
return v___x_2665_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___boxed(lean_object* v_n_2666_, lean_object* v_as_2667_, lean_object* v_lo_2668_, lean_object* v_hi_2669_, lean_object* v_w_2670_, lean_object* v_hlo_2671_, lean_object* v_hhi_2672_){
_start:
{
lean_object* v_res_2673_; 
v_res_2673_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1(v_n_2666_, v_as_2667_, v_lo_2668_, v_hi_2669_, v_w_2670_, v_hlo_2671_, v_hhi_2672_);
lean_dec(v_hi_2669_);
lean_dec(v_n_2666_);
return v_res_2673_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1(lean_object* v_n_2674_, lean_object* v_lo_2675_, lean_object* v_hi_2676_, lean_object* v_hhi_2677_, lean_object* v_pivot_2678_, lean_object* v_as_2679_, lean_object* v_i_2680_, lean_object* v_k_2681_, lean_object* v_ilo_2682_, lean_object* v_ik_2683_, lean_object* v_w_2684_){
_start:
{
lean_object* v___x_2685_; 
v___x_2685_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1___redArg(v_hi_2676_, v_pivot_2678_, v_as_2679_, v_i_2680_, v_k_2681_);
return v___x_2685_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1___boxed(lean_object* v_n_2686_, lean_object* v_lo_2687_, lean_object* v_hi_2688_, lean_object* v_hhi_2689_, lean_object* v_pivot_2690_, lean_object* v_as_2691_, lean_object* v_i_2692_, lean_object* v_k_2693_, lean_object* v_ilo_2694_, lean_object* v_ik_2695_, lean_object* v_w_2696_){
_start:
{
lean_object* v_res_2697_; 
v_res_2697_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1_spec__1(v_n_2686_, v_lo_2687_, v_hi_2688_, v_hhi_2689_, v_pivot_2690_, v_as_2691_, v_i_2692_, v_k_2693_, v_ilo_2694_, v_ik_2695_, v_w_2696_);
lean_dec_ref(v_pivot_2690_);
lean_dec(v_hi_2688_);
lean_dec(v_lo_2687_);
lean_dec(v_n_2686_);
return v_res_2697_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__0(lean_object* v_fst_2698_, uint8_t v___x_2699_, uint8_t v___x_2700_, lean_object* v_toPure_2701_, lean_object* v_____x_2702_){
_start:
{
lean_object* v_fst_2703_; lean_object* v_snd_2704_; lean_object* v___x_2706_; uint8_t v_isShared_2707_; uint8_t v_isSharedCheck_2713_; 
v_fst_2703_ = lean_ctor_get(v_____x_2702_, 0);
v_snd_2704_ = lean_ctor_get(v_____x_2702_, 1);
v_isSharedCheck_2713_ = !lean_is_exclusive(v_____x_2702_);
if (v_isSharedCheck_2713_ == 0)
{
v___x_2706_ = v_____x_2702_;
v_isShared_2707_ = v_isSharedCheck_2713_;
goto v_resetjp_2705_;
}
else
{
lean_inc(v_snd_2704_);
lean_inc(v_fst_2703_);
lean_dec(v_____x_2702_);
v___x_2706_ = lean_box(0);
v_isShared_2707_ = v_isSharedCheck_2713_;
goto v_resetjp_2705_;
}
v_resetjp_2705_:
{
lean_object* v___x_2708_; lean_object* v___x_2710_; 
v___x_2708_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2708_, 0, v_fst_2698_);
lean_ctor_set(v___x_2708_, 1, v_fst_2703_);
lean_ctor_set_uint8(v___x_2708_, sizeof(void*)*2, v___x_2699_);
lean_ctor_set_uint8(v___x_2708_, sizeof(void*)*2 + 1, v___x_2700_);
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 0, v___x_2708_);
v___x_2710_ = v___x_2706_;
goto v_reusejp_2709_;
}
else
{
lean_object* v_reuseFailAlloc_2712_; 
v_reuseFailAlloc_2712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2712_, 0, v___x_2708_);
lean_ctor_set(v_reuseFailAlloc_2712_, 1, v_snd_2704_);
v___x_2710_ = v_reuseFailAlloc_2712_;
goto v_reusejp_2709_;
}
v_reusejp_2709_:
{
lean_object* v___x_2711_; 
v___x_2711_ = lean_apply_2(v_toPure_2701_, lean_box(0), v___x_2710_);
return v___x_2711_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__0___boxed(lean_object* v_fst_2714_, lean_object* v___x_2715_, lean_object* v___x_2716_, lean_object* v_toPure_2717_, lean_object* v_____x_2718_){
_start:
{
uint8_t v___x_3519__boxed_2719_; uint8_t v___x_3520__boxed_2720_; lean_object* v_res_2721_; 
v___x_3519__boxed_2719_ = lean_unbox(v___x_2715_);
v___x_3520__boxed_2720_ = lean_unbox(v___x_2716_);
v_res_2721_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__0(v_fst_2714_, v___x_3519__boxed_2719_, v___x_3520__boxed_2720_, v_toPure_2717_, v_____x_2718_);
return v_res_2721_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__2(lean_object* v_e_u2081_2722_, uint8_t v___x_2723_, lean_object* v_toPure_2724_, lean_object* v_re_2725_, lean_object* v_fst_2726_, lean_object* v_fst_2727_, lean_object* v_snd_2728_, lean_object* v_fst_2729_, lean_object* v_inst_2730_, lean_object* v_toBind_2731_, uint8_t v___x_2732_, lean_object* v_____x_2733_){
_start:
{
lean_object* v_fst_2734_; lean_object* v_snd_2735_; lean_object* v___x_2737_; uint8_t v_isShared_2738_; uint8_t v_isSharedCheck_2756_; 
v_fst_2734_ = lean_ctor_get(v_____x_2733_, 0);
v_snd_2735_ = lean_ctor_get(v_____x_2733_, 1);
v_isSharedCheck_2756_ = !lean_is_exclusive(v_____x_2733_);
if (v_isSharedCheck_2756_ == 0)
{
v___x_2737_ = v_____x_2733_;
v_isShared_2738_ = v_isSharedCheck_2756_;
goto v_resetjp_2736_;
}
else
{
lean_inc(v_snd_2735_);
lean_inc(v_fst_2734_);
lean_dec(v_____x_2733_);
v___x_2737_ = lean_box(0);
v_isShared_2738_ = v_isSharedCheck_2756_;
goto v_resetjp_2736_;
}
v_resetjp_2736_:
{
size_t v___x_2739_; size_t v___x_2740_; uint8_t v___x_2741_; 
v___x_2739_ = lean_ptr_addr(v_e_u2081_2722_);
v___x_2740_ = lean_ptr_addr(v_fst_2734_);
v___x_2741_ = lean_usize_dec_eq(v___x_2739_, v___x_2740_);
if (v___x_2741_ == 0)
{
lean_object* v___x_2742_; lean_object* v___x_2743_; lean_object* v___f_2744_; lean_object* v___x_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; lean_object* v___f_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; 
lean_del_object(v___x_2737_);
v___x_2742_ = lean_box(v___x_2723_);
v___x_2743_ = lean_box(v___x_2741_);
lean_inc(v_toPure_2724_);
lean_inc(v_fst_2734_);
v___f_2744_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2744_, 0, v_fst_2734_);
lean_closure_set(v___f_2744_, 1, v___x_2742_);
lean_closure_set(v___f_2744_, 2, v___x_2743_);
lean_closure_set(v___f_2744_, 3, v_toPure_2724_);
v___x_2745_ = l_Lean_Grind_Linarith_Expr_renameVars(v_re_2725_, v_fst_2726_);
v___x_2746_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___boxed), 11, 6);
lean_closure_set(v___x_2746_, 0, v_fst_2727_);
lean_closure_set(v___x_2746_, 1, v_snd_2728_);
lean_closure_set(v___x_2746_, 2, v_e_u2081_2722_);
lean_closure_set(v___x_2746_, 3, v_fst_2734_);
lean_closure_set(v___x_2746_, 4, v___x_2745_);
lean_closure_set(v___x_2746_, 5, v_fst_2729_);
v___x_2747_ = lean_apply_2(v_inst_2730_, lean_box(0), v___x_2746_);
v___f_2748_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2748_, 0, v_snd_2735_);
lean_closure_set(v___f_2748_, 1, v_toPure_2724_);
lean_inc(v_toBind_2731_);
v___x_2749_ = lean_apply_4(v_toBind_2731_, lean_box(0), lean_box(0), v___x_2747_, v___f_2748_);
v___x_2750_ = lean_apply_4(v_toBind_2731_, lean_box(0), lean_box(0), v___x_2749_, v___f_2744_);
return v___x_2750_;
}
else
{
lean_object* v___x_2751_; lean_object* v___x_2753_; 
lean_dec(v_fst_2734_);
lean_dec(v_toBind_2731_);
lean_dec(v_inst_2730_);
lean_dec(v_fst_2729_);
lean_dec_ref(v_snd_2728_);
lean_dec_ref(v_fst_2727_);
lean_dec(v_re_2725_);
lean_dec_ref(v_e_u2081_2722_);
v___x_2751_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2751_, 0, v___x_2723_);
lean_ctor_set_uint8(v___x_2751_, 1, v___x_2732_);
if (v_isShared_2738_ == 0)
{
lean_ctor_set(v___x_2737_, 0, v___x_2751_);
v___x_2753_ = v___x_2737_;
goto v_reusejp_2752_;
}
else
{
lean_object* v_reuseFailAlloc_2755_; 
v_reuseFailAlloc_2755_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2755_, 0, v___x_2751_);
lean_ctor_set(v_reuseFailAlloc_2755_, 1, v_snd_2735_);
v___x_2753_ = v_reuseFailAlloc_2755_;
goto v_reusejp_2752_;
}
v_reusejp_2752_:
{
lean_object* v___x_2754_; 
v___x_2754_ = lean_apply_2(v_toPure_2724_, lean_box(0), v___x_2753_);
return v___x_2754_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__2___boxed(lean_object* v_e_u2081_2757_, lean_object* v___x_2758_, lean_object* v_toPure_2759_, lean_object* v_re_2760_, lean_object* v_fst_2761_, lean_object* v_fst_2762_, lean_object* v_snd_2763_, lean_object* v_fst_2764_, lean_object* v_inst_2765_, lean_object* v_toBind_2766_, lean_object* v___x_2767_, lean_object* v_____x_2768_){
_start:
{
uint8_t v___x_3552__boxed_2769_; uint8_t v___x_3558__boxed_2770_; lean_object* v_res_2771_; 
v___x_3552__boxed_2769_ = lean_unbox(v___x_2758_);
v___x_3558__boxed_2770_ = lean_unbox(v___x_2767_);
v_res_2771_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__2(v_e_u2081_2757_, v___x_3552__boxed_2769_, v_toPure_2759_, v_re_2760_, v_fst_2761_, v_fst_2762_, v_snd_2763_, v_fst_2764_, v_inst_2765_, v_toBind_2766_, v___x_3558__boxed_2770_, v_____x_2768_);
lean_dec_ref(v_fst_2761_);
return v_res_2771_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__3(lean_object* v_p_2772_, lean_object* v_fst_2773_, lean_object* v_fst_2774_, lean_object* v_snd_2775_, lean_object* v_e_u2081_2776_, uint8_t v___x_2777_, lean_object* v_toPure_2778_, lean_object* v_re_2779_, lean_object* v_inst_2780_, lean_object* v_toBind_2781_, uint8_t v___x_2782_, lean_object* v_inst_2783_, lean_object* v_____x_2784_){
_start:
{
lean_object* v_fst_2785_; lean_object* v_snd_2786_; lean_object* v_one_x3f_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v_fst_2790_; lean_object* v_snd_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___f_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; lean_object* v___f_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; 
v_fst_2785_ = lean_ctor_get(v_____x_2784_, 0);
lean_inc(v_fst_2785_);
v_snd_2786_ = lean_ctor_get(v_____x_2784_, 1);
lean_inc(v_snd_2786_);
lean_dec_ref(v_____x_2784_);
v_one_x3f_2787_ = lean_ctor_get(v_fst_2785_, 2);
lean_inc(v_one_x3f_2787_);
lean_dec(v_fst_2785_);
v___x_2788_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(v_p_2772_, v_fst_2773_);
lean_inc_ref(v_snd_2775_);
lean_inc_ref(v_fst_2774_);
v___x_2789_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly(v_fst_2774_, v_snd_2775_, v_one_x3f_2787_, v___x_2788_);
v_fst_2790_ = lean_ctor_get(v___x_2789_, 0);
lean_inc(v_fst_2790_);
v_snd_2791_ = lean_ctor_get(v___x_2789_, 1);
lean_inc(v_snd_2791_);
lean_dec_ref(v___x_2789_);
v___x_2792_ = lean_box(v___x_2777_);
v___x_2793_ = lean_box(v___x_2782_);
lean_inc_n(v_toBind_2781_, 2);
lean_inc(v_toPure_2778_);
v___f_2794_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__2___boxed), 12, 11);
lean_closure_set(v___f_2794_, 0, v_e_u2081_2776_);
lean_closure_set(v___f_2794_, 1, v___x_2792_);
lean_closure_set(v___f_2794_, 2, v_toPure_2778_);
lean_closure_set(v___f_2794_, 3, v_re_2779_);
lean_closure_set(v___f_2794_, 4, v_fst_2773_);
lean_closure_set(v___f_2794_, 5, v_fst_2774_);
lean_closure_set(v___f_2794_, 6, v_snd_2775_);
lean_closure_set(v___f_2794_, 7, v_fst_2790_);
lean_closure_set(v___f_2794_, 8, v_inst_2780_);
lean_closure_set(v___f_2794_, 9, v_toBind_2781_);
lean_closure_set(v___f_2794_, 10, v___x_2793_);
v___x_2795_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_shareCommon___boxed), 8, 1);
lean_closure_set(v___x_2795_, 0, v_snd_2791_);
v___x_2796_ = lean_apply_2(v_inst_2783_, lean_box(0), v___x_2795_);
v___f_2797_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2797_, 0, v_snd_2786_);
lean_closure_set(v___f_2797_, 1, v_toPure_2778_);
v___x_2798_ = lean_apply_4(v_toBind_2781_, lean_box(0), lean_box(0), v___x_2796_, v___f_2797_);
v___x_2799_ = lean_apply_4(v_toBind_2781_, lean_box(0), lean_box(0), v___x_2798_, v___f_2794_);
return v___x_2799_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__3___boxed(lean_object* v_p_2800_, lean_object* v_fst_2801_, lean_object* v_fst_2802_, lean_object* v_snd_2803_, lean_object* v_e_u2081_2804_, lean_object* v___x_2805_, lean_object* v_toPure_2806_, lean_object* v_re_2807_, lean_object* v_inst_2808_, lean_object* v_toBind_2809_, lean_object* v___x_2810_, lean_object* v_inst_2811_, lean_object* v_____x_2812_){
_start:
{
uint8_t v___x_3625__boxed_2813_; uint8_t v___x_3627__boxed_2814_; lean_object* v_res_2815_; 
v___x_3625__boxed_2813_ = lean_unbox(v___x_2805_);
v___x_3627__boxed_2814_ = lean_unbox(v___x_2810_);
v_res_2815_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__3(v_p_2800_, v_fst_2801_, v_fst_2802_, v_snd_2803_, v_e_u2081_2804_, v___x_3625__boxed_2813_, v_toPure_2806_, v_re_2807_, v_inst_2808_, v_toBind_2809_, v___x_3627__boxed_2814_, v_inst_2811_, v_____x_2812_);
lean_dec(v_p_2800_);
return v_res_2815_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__1(lean_object* v_p_2816_, lean_object* v_fst_2817_, lean_object* v_e_u2081_2818_, uint8_t v___x_2819_, lean_object* v_toPure_2820_, lean_object* v_re_2821_, lean_object* v_inst_2822_, lean_object* v_toBind_2823_, uint8_t v___x_2824_, lean_object* v_inst_2825_, lean_object* v_____x_2826_){
_start:
{
lean_object* v_fst_2827_; lean_object* v_snd_2828_; lean_object* v_fst_2829_; lean_object* v_snd_2830_; lean_object* v___x_2832_; uint8_t v_isShared_2833_; uint8_t v_isSharedCheck_2842_; 
v_fst_2827_ = lean_ctor_get(v_____x_2826_, 0);
lean_inc(v_fst_2827_);
v_snd_2828_ = lean_ctor_get(v_____x_2826_, 1);
lean_inc(v_snd_2828_);
lean_dec_ref(v_____x_2826_);
v_fst_2829_ = lean_ctor_get(v_fst_2827_, 0);
v_snd_2830_ = lean_ctor_get(v_fst_2827_, 1);
v_isSharedCheck_2842_ = !lean_is_exclusive(v_fst_2827_);
if (v_isSharedCheck_2842_ == 0)
{
v___x_2832_ = v_fst_2827_;
v_isShared_2833_ = v_isSharedCheck_2842_;
goto v_resetjp_2831_;
}
else
{
lean_inc(v_snd_2830_);
lean_inc(v_fst_2829_);
lean_dec(v_fst_2827_);
v___x_2832_ = lean_box(0);
v_isShared_2833_ = v_isSharedCheck_2842_;
goto v_resetjp_2831_;
}
v_resetjp_2831_:
{
lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___f_2836_; lean_object* v___x_2838_; 
v___x_2834_ = lean_box(v___x_2819_);
v___x_2835_ = lean_box(v___x_2824_);
lean_inc(v_toBind_2823_);
lean_inc(v_toPure_2820_);
v___f_2836_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__3___boxed), 13, 12);
lean_closure_set(v___f_2836_, 0, v_p_2816_);
lean_closure_set(v___f_2836_, 1, v_fst_2829_);
lean_closure_set(v___f_2836_, 2, v_fst_2817_);
lean_closure_set(v___f_2836_, 3, v_snd_2830_);
lean_closure_set(v___f_2836_, 4, v_e_u2081_2818_);
lean_closure_set(v___f_2836_, 5, v___x_2834_);
lean_closure_set(v___f_2836_, 6, v_toPure_2820_);
lean_closure_set(v___f_2836_, 7, v_re_2821_);
lean_closure_set(v___f_2836_, 8, v_inst_2822_);
lean_closure_set(v___f_2836_, 9, v_toBind_2823_);
lean_closure_set(v___f_2836_, 10, v___x_2835_);
lean_closure_set(v___f_2836_, 11, v_inst_2825_);
lean_inc(v_snd_2828_);
if (v_isShared_2833_ == 0)
{
lean_ctor_set(v___x_2832_, 1, v_snd_2828_);
lean_ctor_set(v___x_2832_, 0, v_snd_2828_);
v___x_2838_ = v___x_2832_;
goto v_reusejp_2837_;
}
else
{
lean_object* v_reuseFailAlloc_2841_; 
v_reuseFailAlloc_2841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2841_, 0, v_snd_2828_);
lean_ctor_set(v_reuseFailAlloc_2841_, 1, v_snd_2828_);
v___x_2838_ = v_reuseFailAlloc_2841_;
goto v_reusejp_2837_;
}
v_reusejp_2837_:
{
lean_object* v___x_2839_; lean_object* v___x_2840_; 
v___x_2839_ = lean_apply_2(v_toPure_2820_, lean_box(0), v___x_2838_);
v___x_2840_ = lean_apply_4(v_toBind_2823_, lean_box(0), lean_box(0), v___x_2839_, v___f_2836_);
return v___x_2840_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__1___boxed(lean_object* v_p_2843_, lean_object* v_fst_2844_, lean_object* v_e_u2081_2845_, lean_object* v___x_2846_, lean_object* v_toPure_2847_, lean_object* v_re_2848_, lean_object* v_inst_2849_, lean_object* v_toBind_2850_, lean_object* v___x_2851_, lean_object* v_inst_2852_, lean_object* v_____x_2853_){
_start:
{
uint8_t v___x_3675__boxed_2854_; uint8_t v___x_3677__boxed_2855_; lean_object* v_res_2856_; 
v___x_3675__boxed_2854_ = lean_unbox(v___x_2846_);
v___x_3677__boxed_2855_ = lean_unbox(v___x_2851_);
v_res_2856_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__1(v_p_2843_, v_fst_2844_, v_e_u2081_2845_, v___x_3675__boxed_2854_, v_toPure_2847_, v_re_2848_, v_inst_2849_, v_toBind_2850_, v___x_3677__boxed_2855_, v_inst_2852_, v_____x_2853_);
return v_res_2856_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__4(lean_object* v_p_2857_, lean_object* v_e_u2081_2858_, uint8_t v___x_2859_, lean_object* v_toPure_2860_, lean_object* v_re_2861_, lean_object* v_inst_2862_, lean_object* v_toBind_2863_, uint8_t v___x_2864_, lean_object* v_inst_2865_, lean_object* v_inst_2866_, lean_object* v_____x_2867_){
_start:
{
lean_object* v_fst_2868_; lean_object* v_snd_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___f_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; 
v_fst_2868_ = lean_ctor_get(v_____x_2867_, 0);
lean_inc(v_fst_2868_);
v_snd_2869_ = lean_ctor_get(v_____x_2867_, 1);
lean_inc(v_snd_2869_);
lean_dec_ref(v_____x_2867_);
v___x_2870_ = lean_box(v___x_2859_);
v___x_2871_ = lean_box(v___x_2864_);
lean_inc(v_toBind_2863_);
lean_inc(v_re_2861_);
v___f_2872_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__1___boxed), 11, 10);
lean_closure_set(v___f_2872_, 0, v_p_2857_);
lean_closure_set(v___f_2872_, 1, v_fst_2868_);
lean_closure_set(v___f_2872_, 2, v_e_u2081_2858_);
lean_closure_set(v___f_2872_, 3, v___x_2870_);
lean_closure_set(v___f_2872_, 4, v_toPure_2860_);
lean_closure_set(v___f_2872_, 5, v_re_2861_);
lean_closure_set(v___f_2872_, 6, v_inst_2862_);
lean_closure_set(v___f_2872_, 7, v_toBind_2863_);
lean_closure_set(v___f_2872_, 8, v___x_2871_);
lean_closure_set(v___f_2872_, 9, v_inst_2865_);
v___x_2873_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg(v_inst_2866_, v_re_2861_, v_snd_2869_);
v___x_2874_ = lean_apply_4(v_toBind_2863_, lean_box(0), lean_box(0), v___x_2873_, v___f_2872_);
return v___x_2874_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__4___boxed(lean_object* v_p_2875_, lean_object* v_e_u2081_2876_, lean_object* v___x_2877_, lean_object* v_toPure_2878_, lean_object* v_re_2879_, lean_object* v_inst_2880_, lean_object* v_toBind_2881_, lean_object* v___x_2882_, lean_object* v_inst_2883_, lean_object* v_inst_2884_, lean_object* v_____x_2885_){
_start:
{
uint8_t v___x_3724__boxed_2886_; uint8_t v___x_3726__boxed_2887_; lean_object* v_res_2888_; 
v___x_3724__boxed_2886_ = lean_unbox(v___x_2877_);
v___x_3726__boxed_2887_ = lean_unbox(v___x_2882_);
v_res_2888_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__4(v_p_2875_, v_e_u2081_2876_, v___x_3724__boxed_2886_, v_toPure_2878_, v_re_2879_, v_inst_2880_, v_toBind_2881_, v___x_3726__boxed_2887_, v_inst_2883_, v_inst_2884_, v_____x_2885_);
return v_res_2888_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg(lean_object* v_inst_2889_, lean_object* v_inst_2890_, lean_object* v_inst_2891_, lean_object* v_e_u2081_2892_, lean_object* v_n_2893_, lean_object* v_a_2894_, lean_object* v_a_2895_){
_start:
{
lean_object* v_re_2896_; 
v_re_2896_ = lean_ctor_get(v_n_2893_, 1);
if (lean_obj_tag(v_re_2896_) == 1)
{
lean_object* v_toApplicative_2897_; lean_object* v___x_2899_; uint8_t v_isShared_2900_; uint8_t v_isSharedCheck_2909_; 
lean_dec_ref(v_e_u2081_2892_);
lean_dec(v_inst_2891_);
lean_dec(v_inst_2890_);
v_toApplicative_2897_ = lean_ctor_get(v_inst_2889_, 0);
v_isSharedCheck_2909_ = !lean_is_exclusive(v_inst_2889_);
if (v_isSharedCheck_2909_ == 0)
{
lean_object* v_unused_2910_; 
v_unused_2910_ = lean_ctor_get(v_inst_2889_, 1);
lean_dec(v_unused_2910_);
v___x_2899_ = v_inst_2889_;
v_isShared_2900_ = v_isSharedCheck_2909_;
goto v_resetjp_2898_;
}
else
{
lean_inc(v_toApplicative_2897_);
lean_dec(v_inst_2889_);
v___x_2899_ = lean_box(0);
v_isShared_2900_ = v_isSharedCheck_2909_;
goto v_resetjp_2898_;
}
v_resetjp_2898_:
{
uint8_t v_kept_2901_; lean_object* v_toPure_2902_; uint8_t v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2906_; 
v_kept_2901_ = lean_ctor_get_uint8(v_n_2893_, sizeof(void*)*3);
lean_dec_ref(v_n_2893_);
v_toPure_2902_ = lean_ctor_get(v_toApplicative_2897_, 1);
lean_inc(v_toPure_2902_);
lean_dec_ref(v_toApplicative_2897_);
v___x_2903_ = 0;
v___x_2904_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2904_, 0, v_kept_2901_);
lean_ctor_set_uint8(v___x_2904_, 1, v___x_2903_);
if (v_isShared_2900_ == 0)
{
lean_ctor_set(v___x_2899_, 1, v_a_2895_);
lean_ctor_set(v___x_2899_, 0, v___x_2904_);
v___x_2906_ = v___x_2899_;
goto v_reusejp_2905_;
}
else
{
lean_object* v_reuseFailAlloc_2908_; 
v_reuseFailAlloc_2908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2908_, 0, v___x_2904_);
lean_ctor_set(v_reuseFailAlloc_2908_, 1, v_a_2895_);
v___x_2906_ = v_reuseFailAlloc_2908_;
goto v_reusejp_2905_;
}
v_reusejp_2905_:
{
lean_object* v___x_2907_; 
v___x_2907_ = lean_apply_2(v_toPure_2902_, lean_box(0), v___x_2906_);
return v___x_2907_;
}
}
}
else
{
lean_object* v_toApplicative_2911_; lean_object* v_p_2912_; lean_object* v_toBind_2913_; lean_object* v_toPure_2914_; uint8_t v___x_2915_; uint8_t v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___f_2919_; lean_object* v___x_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; 
lean_inc(v_re_2896_);
v_toApplicative_2911_ = lean_ctor_get(v_inst_2889_, 0);
v_p_2912_ = lean_ctor_get(v_n_2893_, 2);
lean_inc(v_p_2912_);
lean_dec_ref(v_n_2893_);
v_toBind_2913_ = lean_ctor_get(v_inst_2889_, 1);
lean_inc_n(v_toBind_2913_, 2);
v_toPure_2914_ = lean_ctor_get(v_toApplicative_2911_, 1);
lean_inc_n(v_toPure_2914_, 2);
v___x_2915_ = 0;
v___x_2916_ = 1;
v___x_2917_ = lean_box(v___x_2916_);
v___x_2918_ = lean_box(v___x_2915_);
v___f_2919_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__4___boxed), 11, 10);
lean_closure_set(v___f_2919_, 0, v_p_2912_);
lean_closure_set(v___f_2919_, 1, v_e_u2081_2892_);
lean_closure_set(v___f_2919_, 2, v___x_2917_);
lean_closure_set(v___f_2919_, 3, v_toPure_2914_);
lean_closure_set(v___f_2919_, 4, v_re_2896_);
lean_closure_set(v___f_2919_, 5, v_inst_2891_);
lean_closure_set(v___f_2919_, 6, v_toBind_2913_);
lean_closure_set(v___f_2919_, 7, v___x_2918_);
lean_closure_set(v___f_2919_, 8, v_inst_2890_);
lean_closure_set(v___f_2919_, 9, v_inst_2889_);
lean_inc_ref(v_a_2894_);
v___x_2920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2920_, 0, v_a_2894_);
lean_ctor_set(v___x_2920_, 1, v_a_2895_);
v___x_2921_ = lean_apply_2(v_toPure_2914_, lean_box(0), v___x_2920_);
v___x_2922_ = lean_apply_4(v_toBind_2913_, lean_box(0), lean_box(0), v___x_2921_, v___f_2919_);
return v___x_2922_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___boxed(lean_object* v_inst_2923_, lean_object* v_inst_2924_, lean_object* v_inst_2925_, lean_object* v_e_u2081_2926_, lean_object* v_n_2927_, lean_object* v_a_2928_, lean_object* v_a_2929_){
_start:
{
lean_object* v_res_2930_; 
v_res_2930_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg(v_inst_2923_, v_inst_2924_, v_inst_2925_, v_e_u2081_2926_, v_n_2927_, v_a_2928_, v_a_2929_);
lean_dec_ref(v_a_2928_);
return v_res_2930_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify(lean_object* v_m_2931_, lean_object* v_inst_2932_, lean_object* v_inst_2933_, lean_object* v_inst_2934_, lean_object* v_e_u2081_2935_, lean_object* v_n_2936_, lean_object* v_a_2937_, lean_object* v_a_2938_){
_start:
{
lean_object* v___x_2939_; 
v___x_2939_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg(v_inst_2932_, v_inst_2933_, v_inst_2934_, v_e_u2081_2935_, v_n_2936_, v_a_2937_, v_a_2938_);
return v___x_2939_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___boxed(lean_object* v_m_2940_, lean_object* v_inst_2941_, lean_object* v_inst_2942_, lean_object* v_inst_2943_, lean_object* v_e_u2081_2944_, lean_object* v_n_2945_, lean_object* v_a_2946_, lean_object* v_a_2947_){
_start:
{
lean_object* v_res_2948_; 
v_res_2948_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify(v_m_2940_, v_inst_2941_, v_inst_2942_, v_inst_2943_, v_e_u2081_2944_, v_n_2945_, v_a_2946_, v_a_2947_);
lean_dec_ref(v_a_2946_);
return v_res_2948_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___lam__0(lean_object* v_snd_2949_, lean_object* v_toPure_2950_, lean_object* v_a_2951_){
_start:
{
lean_object* v___x_2952_; lean_object* v___x_2953_; 
v___x_2952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2952_, 0, v_a_2951_);
lean_ctor_set(v___x_2952_, 1, v_snd_2949_);
v___x_2953_ = lean_apply_2(v_toPure_2950_, lean_box(0), v___x_2952_);
return v___x_2953_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___lam__1(lean_object* v_toApplicative_2954_, lean_object* v_e_2955_, lean_object* v_e_u2081_2956_, lean_object* v_r_2957_, lean_object* v_inst_2958_, lean_object* v_toBind_2959_, lean_object* v_____x_2960_){
_start:
{
lean_object* v_fst_2961_; lean_object* v_snd_2962_; lean_object* v_toPure_2963_; lean_object* v___x_2964_; lean_object* v___x_2965_; lean_object* v___f_2966_; lean_object* v___x_2967_; 
v_fst_2961_ = lean_ctor_get(v_____x_2960_, 0);
lean_inc(v_fst_2961_);
v_snd_2962_ = lean_ctor_get(v_____x_2960_, 1);
lean_inc(v_snd_2962_);
lean_dec_ref(v_____x_2960_);
v_toPure_2963_ = lean_ctor_get(v_toApplicative_2954_, 1);
lean_inc(v_toPure_2963_);
lean_dec_ref(v_toApplicative_2954_);
v___x_2964_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults___boxed), 11, 4);
lean_closure_set(v___x_2964_, 0, v_e_2955_);
lean_closure_set(v___x_2964_, 1, v_e_u2081_2956_);
lean_closure_set(v___x_2964_, 2, v_r_2957_);
lean_closure_set(v___x_2964_, 3, v_fst_2961_);
v___x_2965_ = lean_apply_2(v_inst_2958_, lean_box(0), v___x_2964_);
v___f_2966_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2966_, 0, v_snd_2962_);
lean_closure_set(v___f_2966_, 1, v_toPure_2963_);
v___x_2967_ = lean_apply_4(v_toBind_2959_, lean_box(0), lean_box(0), v___x_2965_, v___f_2966_);
return v___x_2967_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(lean_object* v_inst_2968_, lean_object* v_inst_2969_, lean_object* v_inst_2970_, lean_object* v_e_2971_, lean_object* v_n_2972_, lean_object* v_a_2973_, lean_object* v_a_2974_){
_start:
{
lean_object* v_r_2975_; lean_object* v_toApplicative_2976_; lean_object* v_toBind_2977_; lean_object* v_e_u2081_2978_; lean_object* v___f_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; 
v_r_2975_ = lean_ctor_get(v_n_2972_, 0);
v_toApplicative_2976_ = lean_ctor_get(v_inst_2968_, 0);
v_toBind_2977_ = lean_ctor_get(v_inst_2968_, 1);
lean_inc_n(v_toBind_2977_, 2);
v_e_u2081_2978_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_e_2971_, v_r_2975_);
lean_inc(v_inst_2969_);
lean_inc_ref(v_r_2975_);
lean_inc_ref(v_e_u2081_2978_);
lean_inc_ref(v_toApplicative_2976_);
v___f_2979_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___lam__1), 7, 6);
lean_closure_set(v___f_2979_, 0, v_toApplicative_2976_);
lean_closure_set(v___f_2979_, 1, v_e_2971_);
lean_closure_set(v___f_2979_, 2, v_e_u2081_2978_);
lean_closure_set(v___f_2979_, 3, v_r_2975_);
lean_closure_set(v___f_2979_, 4, v_inst_2969_);
lean_closure_set(v___f_2979_, 5, v_toBind_2977_);
v___x_2980_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg(v_inst_2968_, v_inst_2969_, v_inst_2970_, v_e_u2081_2978_, v_n_2972_, v_a_2973_, v_a_2974_);
v___x_2981_ = lean_apply_4(v_toBind_2977_, lean_box(0), lean_box(0), v___x_2980_, v___f_2979_);
return v___x_2981_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___boxed(lean_object* v_inst_2982_, lean_object* v_inst_2983_, lean_object* v_inst_2984_, lean_object* v_e_2985_, lean_object* v_n_2986_, lean_object* v_a_2987_, lean_object* v_a_2988_){
_start:
{
lean_object* v_res_2989_; 
v_res_2989_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_2982_, v_inst_2983_, v_inst_2984_, v_e_2985_, v_n_2986_, v_a_2987_, v_a_2988_);
lean_dec_ref(v_a_2987_);
return v_res_2989_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode(lean_object* v_m_2990_, lean_object* v_inst_2991_, lean_object* v_inst_2992_, lean_object* v_inst_2993_, lean_object* v_e_2994_, lean_object* v_n_2995_, lean_object* v_a_2996_, lean_object* v_a_2997_){
_start:
{
lean_object* v___x_2998_; 
v___x_2998_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_2991_, v_inst_2992_, v_inst_2993_, v_e_2994_, v_n_2995_, v_a_2996_, v_a_2997_);
return v___x_2998_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___boxed(lean_object* v_m_2999_, lean_object* v_inst_3000_, lean_object* v_inst_3001_, lean_object* v_inst_3002_, lean_object* v_e_3003_, lean_object* v_n_3004_, lean_object* v_a_3005_, lean_object* v_a_3006_){
_start:
{
lean_object* v_res_3007_; 
v_res_3007_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode(v_m_2999_, v_inst_3000_, v_inst_3001_, v_inst_3002_, v_e_3003_, v_n_3004_, v_a_3005_, v_a_3006_);
lean_dec_ref(v_a_3005_);
return v_res_3007_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__0(lean_object* v_re_3008_, lean_object* v_p_3009_, uint8_t v_kept_3010_, lean_object* v_toPure_3011_, lean_object* v_____x_3012_){
_start:
{
lean_object* v_fst_3013_; lean_object* v_snd_3014_; lean_object* v___x_3016_; uint8_t v_isShared_3017_; uint8_t v_isSharedCheck_3023_; 
v_fst_3013_ = lean_ctor_get(v_____x_3012_, 0);
v_snd_3014_ = lean_ctor_get(v_____x_3012_, 1);
v_isSharedCheck_3023_ = !lean_is_exclusive(v_____x_3012_);
if (v_isSharedCheck_3023_ == 0)
{
v___x_3016_ = v_____x_3012_;
v_isShared_3017_ = v_isSharedCheck_3023_;
goto v_resetjp_3015_;
}
else
{
lean_inc(v_snd_3014_);
lean_inc(v_fst_3013_);
lean_dec(v_____x_3012_);
v___x_3016_ = lean_box(0);
v_isShared_3017_ = v_isSharedCheck_3023_;
goto v_resetjp_3015_;
}
v_resetjp_3015_:
{
lean_object* v___x_3018_; lean_object* v___x_3020_; 
v___x_3018_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3018_, 0, v_fst_3013_);
lean_ctor_set(v___x_3018_, 1, v_re_3008_);
lean_ctor_set(v___x_3018_, 2, v_p_3009_);
lean_ctor_set_uint8(v___x_3018_, sizeof(void*)*3, v_kept_3010_);
if (v_isShared_3017_ == 0)
{
lean_ctor_set(v___x_3016_, 0, v___x_3018_);
v___x_3020_ = v___x_3016_;
goto v_reusejp_3019_;
}
else
{
lean_object* v_reuseFailAlloc_3022_; 
v_reuseFailAlloc_3022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3022_, 0, v___x_3018_);
lean_ctor_set(v_reuseFailAlloc_3022_, 1, v_snd_3014_);
v___x_3020_ = v_reuseFailAlloc_3022_;
goto v_reusejp_3019_;
}
v_reusejp_3019_:
{
lean_object* v___x_3021_; 
v___x_3021_ = lean_apply_2(v_toPure_3011_, lean_box(0), v___x_3020_);
return v___x_3021_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__0___boxed(lean_object* v_re_3024_, lean_object* v_p_3025_, lean_object* v_kept_3026_, lean_object* v_toPure_3027_, lean_object* v_____x_3028_){
_start:
{
uint8_t v_kept_boxed_3029_; lean_object* v_res_3030_; 
v_kept_boxed_3029_ = lean_unbox(v_kept_3026_);
v_res_3030_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__0(v_re_3024_, v_p_3025_, v_kept_boxed_3029_, v_toPure_3027_, v_____x_3028_);
return v_res_3030_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__1(lean_object* v_a_3031_, lean_object* v_toPure_3032_, lean_object* v_a_3033_){
_start:
{
lean_object* v___x_3034_; lean_object* v___x_3035_; 
v___x_3034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3034_, 0, v_a_3033_);
lean_ctor_set(v___x_3034_, 1, v_a_3031_);
v___x_3035_ = lean_apply_2(v_toPure_3032_, lean_box(0), v___x_3034_);
return v___x_3035_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(lean_object* v_inst_3036_, lean_object* v_inst_3037_, lean_object* v_e_3038_, lean_object* v_e_u2082_3039_, lean_object* v_r_u2081_3040_, lean_object* v_n_3041_, lean_object* v_a_3042_){
_start:
{
lean_object* v_toApplicative_3043_; lean_object* v_r_3044_; lean_object* v_re_3045_; lean_object* v_p_3046_; uint8_t v_kept_3047_; lean_object* v_toBind_3048_; lean_object* v_toPure_3049_; lean_object* v___x_3050_; lean_object* v___f_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___f_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; 
v_toApplicative_3043_ = lean_ctor_get(v_inst_3036_, 0);
lean_inc_ref(v_toApplicative_3043_);
v_r_3044_ = lean_ctor_get(v_n_3041_, 0);
lean_inc_ref(v_r_3044_);
v_re_3045_ = lean_ctor_get(v_n_3041_, 1);
lean_inc(v_re_3045_);
v_p_3046_ = lean_ctor_get(v_n_3041_, 2);
lean_inc(v_p_3046_);
v_kept_3047_ = lean_ctor_get_uint8(v_n_3041_, sizeof(void*)*3);
lean_dec_ref(v_n_3041_);
v_toBind_3048_ = lean_ctor_get(v_inst_3036_, 1);
lean_inc_n(v_toBind_3048_, 2);
lean_dec_ref(v_inst_3036_);
v_toPure_3049_ = lean_ctor_get(v_toApplicative_3043_, 1);
lean_inc_n(v_toPure_3049_, 2);
lean_dec_ref(v_toApplicative_3043_);
v___x_3050_ = lean_box(v_kept_3047_);
v___f_3051_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_3051_, 0, v_re_3045_);
lean_closure_set(v___f_3051_, 1, v_p_3046_);
lean_closure_set(v___f_3051_, 2, v___x_3050_);
lean_closure_set(v___f_3051_, 3, v_toPure_3049_);
v___x_3052_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults___boxed), 11, 4);
lean_closure_set(v___x_3052_, 0, v_e_3038_);
lean_closure_set(v___x_3052_, 1, v_e_u2082_3039_);
lean_closure_set(v___x_3052_, 2, v_r_u2081_3040_);
lean_closure_set(v___x_3052_, 3, v_r_3044_);
v___x_3053_ = lean_apply_2(v_inst_3037_, lean_box(0), v___x_3052_);
v___f_3054_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3054_, 0, v_a_3042_);
lean_closure_set(v___f_3054_, 1, v_toPure_3049_);
v___x_3055_ = lean_apply_4(v_toBind_3048_, lean_box(0), lean_box(0), v___x_3053_, v___f_3054_);
v___x_3056_ = lean_apply_4(v_toBind_3048_, lean_box(0), lean_box(0), v___x_3055_, v___f_3051_);
return v___x_3056_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode(lean_object* v_m_3057_, lean_object* v_inst_3058_, lean_object* v_inst_3059_, lean_object* v_e_3060_, lean_object* v_e_u2082_3061_, lean_object* v_r_u2081_3062_, lean_object* v_n_3063_, lean_object* v_a_3064_, lean_object* v_a_3065_){
_start:
{
lean_object* v___x_3066_; 
v___x_3066_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(v_inst_3058_, v_inst_3059_, v_e_3060_, v_e_u2082_3061_, v_r_u2081_3062_, v_n_3063_, v_a_3065_);
return v___x_3066_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___boxed(lean_object* v_m_3067_, lean_object* v_inst_3068_, lean_object* v_inst_3069_, lean_object* v_e_3070_, lean_object* v_e_u2082_3071_, lean_object* v_r_u2081_3072_, lean_object* v_n_3073_, lean_object* v_a_3074_, lean_object* v_a_3075_){
_start:
{
lean_object* v_res_3076_; 
v_res_3076_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode(v_m_3067_, v_inst_3068_, v_inst_3069_, v_e_3070_, v_e_u2082_3071_, v_r_u2081_3072_, v_n_3073_, v_a_3074_, v_a_3075_);
lean_dec_ref(v_a_3074_);
return v_res_3076_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__0(lean_object* v_k_3077_, lean_object* v_toPure_3078_, uint8_t v_integers_3079_, lean_object* v_____x_3080_){
_start:
{
lean_object* v_fst_3081_; lean_object* v_snd_3082_; lean_object* v___x_3084_; uint8_t v_isShared_3085_; uint8_t v_isSharedCheck_3103_; 
v_fst_3081_ = lean_ctor_get(v_____x_3080_, 0);
v_snd_3082_ = lean_ctor_get(v_____x_3080_, 1);
v_isSharedCheck_3103_ = !lean_is_exclusive(v_____x_3080_);
if (v_isSharedCheck_3103_ == 0)
{
v___x_3084_ = v_____x_3080_;
v_isShared_3085_ = v_isSharedCheck_3103_;
goto v_resetjp_3083_;
}
else
{
lean_inc(v_snd_3082_);
lean_inc(v_fst_3081_);
lean_dec(v_____x_3080_);
v___x_3084_ = lean_box(0);
v_isShared_3085_ = v_isSharedCheck_3103_;
goto v_resetjp_3083_;
}
v_resetjp_3083_:
{
lean_object* v___y_3087_; 
if (v_integers_3079_ == 0)
{
lean_object* v___x_3098_; lean_object* v___x_3099_; 
lean_inc(v_fst_3081_);
v___x_3098_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3098_, 0, v_fst_3081_);
lean_inc(v_k_3077_);
v___x_3099_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3099_, 0, v_k_3077_);
lean_ctor_set(v___x_3099_, 1, v___x_3098_);
v___y_3087_ = v___x_3099_;
goto v___jp_3086_;
}
else
{
lean_object* v___x_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; 
lean_inc(v_k_3077_);
v___x_3100_ = lean_nat_to_int(v_k_3077_);
lean_inc(v_fst_3081_);
v___x_3101_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3101_, 0, v_fst_3081_);
v___x_3102_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_3102_, 0, v___x_3100_);
lean_ctor_set(v___x_3102_, 1, v___x_3101_);
v___y_3087_ = v___x_3102_;
goto v___jp_3086_;
}
v___jp_3086_:
{
uint8_t v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3095_; 
v___x_3088_ = 0;
v___x_3089_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__0));
v___x_3090_ = lean_nat_to_int(v_k_3077_);
v___x_3091_ = lean_box(0);
v___x_3092_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3092_, 0, v___x_3090_);
lean_ctor_set(v___x_3092_, 1, v_fst_3081_);
lean_ctor_set(v___x_3092_, 2, v___x_3091_);
v___x_3093_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3093_, 0, v___x_3089_);
lean_ctor_set(v___x_3093_, 1, v___y_3087_);
lean_ctor_set(v___x_3093_, 2, v___x_3092_);
lean_ctor_set_uint8(v___x_3093_, sizeof(void*)*3, v___x_3088_);
if (v_isShared_3085_ == 0)
{
lean_ctor_set(v___x_3084_, 0, v___x_3093_);
v___x_3095_ = v___x_3084_;
goto v_reusejp_3094_;
}
else
{
lean_object* v_reuseFailAlloc_3097_; 
v_reuseFailAlloc_3097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3097_, 0, v___x_3093_);
lean_ctor_set(v_reuseFailAlloc_3097_, 1, v_snd_3082_);
v___x_3095_ = v_reuseFailAlloc_3097_;
goto v_reusejp_3094_;
}
v_reusejp_3094_:
{
lean_object* v___x_3096_; 
v___x_3096_ = lean_apply_2(v_toPure_3078_, lean_box(0), v___x_3095_);
return v___x_3096_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__0___boxed(lean_object* v_k_3104_, lean_object* v_toPure_3105_, lean_object* v_integers_3106_, lean_object* v_____x_3107_){
_start:
{
uint8_t v_integers_boxed_3108_; lean_object* v_res_3109_; 
v_integers_boxed_3108_ = lean_unbox(v_integers_3106_);
v_res_3109_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__0(v_k_3104_, v_toPure_3105_, v_integers_boxed_3108_, v_____x_3107_);
return v_res_3109_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__1(lean_object* v_inst_3110_, lean_object* v_toBind_3111_, lean_object* v___f_3112_, lean_object* v_____x_3113_){
_start:
{
lean_object* v_fst_3114_; lean_object* v_snd_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; 
v_fst_3114_ = lean_ctor_get(v_____x_3113_, 0);
lean_inc(v_fst_3114_);
v_snd_3115_ = lean_ctor_get(v_____x_3113_, 1);
lean_inc(v_snd_3115_);
lean_dec_ref(v_____x_3113_);
v___x_3116_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg(v_inst_3110_, v_fst_3114_, v_snd_3115_);
v___x_3117_ = lean_apply_4(v_toBind_3111_, lean_box(0), lean_box(0), v___x_3116_, v___f_3112_);
return v___x_3117_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__2(lean_object* v_k_3118_, lean_object* v_toPure_3119_, lean_object* v_inst_3120_, lean_object* v_toBind_3121_, lean_object* v_inst_3122_, lean_object* v_____x_3123_){
_start:
{
lean_object* v_fst_3124_; lean_object* v_snd_3125_; lean_object* v_type_3126_; uint8_t v_integers_3127_; lean_object* v___x_3128_; lean_object* v___f_3129_; lean_object* v___f_3130_; lean_object* v___x_3131_; uint8_t v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; 
v_fst_3124_ = lean_ctor_get(v_____x_3123_, 0);
lean_inc(v_fst_3124_);
v_snd_3125_ = lean_ctor_get(v_____x_3123_, 1);
lean_inc(v_snd_3125_);
lean_dec_ref(v_____x_3123_);
v_type_3126_ = lean_ctor_get(v_fst_3124_, 1);
lean_inc_ref(v_type_3126_);
v_integers_3127_ = lean_ctor_get_uint8(v_fst_3124_, sizeof(void*)*11);
lean_dec(v_fst_3124_);
v___x_3128_ = lean_box(v_integers_3127_);
v___f_3129_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3129_, 0, v_k_3118_);
lean_closure_set(v___f_3129_, 1, v_toPure_3119_);
lean_closure_set(v___f_3129_, 2, v___x_3128_);
lean_inc(v_toBind_3121_);
lean_inc_ref(v_inst_3120_);
v___f_3130_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__1), 4, 3);
lean_closure_set(v___f_3130_, 0, v_inst_3120_);
lean_closure_set(v___f_3130_, 1, v_toBind_3121_);
lean_closure_set(v___f_3130_, 2, v___f_3129_);
v___x_3131_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_3132_ = l_Lean_Expr_isConstOf(v_type_3126_, v___x_3131_);
lean_dec_ref(v_type_3126_);
v___x_3133_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg(v_inst_3120_, v_inst_3122_, v___x_3132_, v_snd_3125_);
v___x_3134_ = lean_apply_4(v_toBind_3121_, lean_box(0), lean_box(0), v___x_3133_, v___f_3130_);
return v___x_3134_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg(lean_object* v_inst_3135_, lean_object* v_inst_3136_, lean_object* v_k_3137_, lean_object* v_a_3138_, lean_object* v_a_3139_){
_start:
{
lean_object* v_toApplicative_3140_; lean_object* v_toBind_3141_; lean_object* v_toPure_3142_; lean_object* v___f_3143_; lean_object* v___x_3144_; lean_object* v___x_3145_; lean_object* v___x_3146_; 
v_toApplicative_3140_ = lean_ctor_get(v_inst_3135_, 0);
v_toBind_3141_ = lean_ctor_get(v_inst_3135_, 1);
lean_inc_n(v_toBind_3141_, 2);
v_toPure_3142_ = lean_ctor_get(v_toApplicative_3140_, 1);
lean_inc_n(v_toPure_3142_, 2);
v___f_3143_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__2), 6, 5);
lean_closure_set(v___f_3143_, 0, v_k_3137_);
lean_closure_set(v___f_3143_, 1, v_toPure_3142_);
lean_closure_set(v___f_3143_, 2, v_inst_3135_);
lean_closure_set(v___f_3143_, 3, v_toBind_3141_);
lean_closure_set(v___f_3143_, 4, v_inst_3136_);
lean_inc_ref(v_a_3138_);
v___x_3144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3144_, 0, v_a_3138_);
lean_ctor_set(v___x_3144_, 1, v_a_3139_);
v___x_3145_ = lean_apply_2(v_toPure_3142_, lean_box(0), v___x_3144_);
v___x_3146_ = lean_apply_4(v_toBind_3141_, lean_box(0), lean_box(0), v___x_3145_, v___f_3143_);
return v___x_3146_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___boxed(lean_object* v_inst_3147_, lean_object* v_inst_3148_, lean_object* v_k_3149_, lean_object* v_a_3150_, lean_object* v_a_3151_){
_start:
{
lean_object* v_res_3152_; 
v_res_3152_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg(v_inst_3147_, v_inst_3148_, v_k_3149_, v_a_3150_, v_a_3151_);
lean_dec_ref(v_a_3150_);
return v_res_3152_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode(lean_object* v_m_3153_, lean_object* v_inst_3154_, lean_object* v_inst_3155_, lean_object* v_k_3156_, lean_object* v_a_3157_, lean_object* v_a_3158_){
_start:
{
lean_object* v___x_3159_; 
v___x_3159_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg(v_inst_3154_, v_inst_3155_, v_k_3156_, v_a_3157_, v_a_3158_);
return v___x_3159_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___boxed(lean_object* v_m_3160_, lean_object* v_inst_3161_, lean_object* v_inst_3162_, lean_object* v_k_3163_, lean_object* v_a_3164_, lean_object* v_a_3165_){
_start:
{
lean_object* v_res_3166_; 
v_res_3166_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode(v_m_3160_, v_inst_3161_, v_inst_3162_, v_k_3163_, v_a_3164_, v_a_3165_);
lean_dec_ref(v_a_3164_);
return v_res_3166_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__0(lean_object* v_inst_3167_, lean_object* v_inst_3168_, lean_object* v_e_3169_, lean_object* v___x_3170_, lean_object* v_r_3171_, lean_object* v_____x_3172_){
_start:
{
lean_object* v_fst_3173_; lean_object* v_snd_3174_; lean_object* v___x_3175_; 
v_fst_3173_ = lean_ctor_get(v_____x_3172_, 0);
lean_inc(v_fst_3173_);
v_snd_3174_ = lean_ctor_get(v_____x_3172_, 1);
lean_inc(v_snd_3174_);
lean_dec_ref(v_____x_3172_);
v___x_3175_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(v_inst_3167_, v_inst_3168_, v_e_3169_, v___x_3170_, v_r_3171_, v_fst_3173_, v_snd_3174_);
return v___x_3175_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__11(lean_object* v_a_3176_, lean_object* v_b_3177_){
_start:
{
lean_object* v___x_3178_; 
v___x_3178_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3178_, 0, v_a_3176_);
lean_ctor_set(v___x_3178_, 1, v_b_3177_);
return v___x_3178_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__8(lean_object* v_pa_3179_, lean_object* v_pb_3180_){
_start:
{
lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3183_; 
v___x_3181_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10);
v___x_3182_ = l_Lean_Grind_Linarith_Poly_mul(v_pb_3180_, v___x_3181_);
v___x_3183_ = l_Lean_Grind_Linarith_Poly_combine(v_pa_3179_, v___x_3182_);
return v___x_3183_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__5(lean_object* v_k_3184_, lean_object* v_re_3185_){
_start:
{
lean_object* v___x_3186_; lean_object* v___x_3187_; 
v___x_3186_ = l_Int_toNat(v_k_3184_);
v___x_3187_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3187_, 0, v___x_3186_);
lean_ctor_set(v___x_3187_, 1, v_re_3185_);
return v___x_3187_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__5___boxed(lean_object* v_k_3188_, lean_object* v_re_3189_){
_start:
{
lean_object* v_res_3190_; 
v_res_3190_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__5(v_k_3188_, v_re_3189_);
lean_dec(v_k_3188_);
return v_res_3190_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__10(lean_object* v_e_3191_, lean_object* v_inst_3192_, lean_object* v_____x_3193_){
_start:
{
lean_object* v_fst_3194_; lean_object* v_snd_3195_; lean_object* v___x_3196_; uint8_t v___x_3197_; lean_object* v___x_3198_; 
v_fst_3194_ = lean_ctor_get(v_____x_3193_, 0);
lean_inc(v_fst_3194_);
v_snd_3195_ = lean_ctor_get(v_____x_3193_, 1);
lean_inc(v_snd_3195_);
lean_dec_ref(v_____x_3193_);
v___x_3196_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_e_3191_, v_fst_3194_);
v___x_3197_ = 1;
v___x_3198_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_3192_, v___x_3196_, v_fst_3194_, v___x_3197_, v_snd_3195_);
return v___x_3198_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__10___boxed(lean_object* v_e_3199_, lean_object* v_inst_3200_, lean_object* v_____x_3201_){
_start:
{
lean_object* v_res_3202_; 
v_res_3202_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__10(v_e_3199_, v_inst_3200_, v_____x_3201_);
lean_dec_ref(v_e_3199_);
return v_res_3202_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__3(lean_object* v___y_3203_, lean_object* v_toPure_3204_, lean_object* v_a_3205_){
_start:
{
lean_object* v___x_3206_; lean_object* v___x_3207_; 
v___x_3206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3206_, 0, v_a_3205_);
lean_ctor_set(v___x_3206_, 1, v___y_3203_);
v___x_3207_ = lean_apply_2(v_toPure_3204_, lean_box(0), v___x_3206_);
return v___x_3207_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__4(lean_object* v_e_3208_, lean_object* v_inst_3209_, lean_object* v_toPure_3210_, lean_object* v_toBind_3211_, lean_object* v___f_3212_, lean_object* v_fa_3213_, lean_object* v_f_3214_, lean_object* v_a_3215_, lean_object* v_b_3216_, lean_object* v_ra_3217_, lean_object* v_rb_3218_, lean_object* v_h_u2081_3219_, lean_object* v_h_u2082_3220_, lean_object* v___y_3221_, lean_object* v___y_3222_){
_start:
{
lean_object* v___x_3223_; lean_object* v___x_3224_; lean_object* v___f_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; 
v___x_3223_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___boxed), 16, 9);
lean_closure_set(v___x_3223_, 0, v_e_3208_);
lean_closure_set(v___x_3223_, 1, v_fa_3213_);
lean_closure_set(v___x_3223_, 2, v_f_3214_);
lean_closure_set(v___x_3223_, 3, v_a_3215_);
lean_closure_set(v___x_3223_, 4, v_b_3216_);
lean_closure_set(v___x_3223_, 5, v_ra_3217_);
lean_closure_set(v___x_3223_, 6, v_rb_3218_);
lean_closure_set(v___x_3223_, 7, lean_box(0));
lean_closure_set(v___x_3223_, 8, lean_box(0));
v___x_3224_ = lean_apply_2(v_inst_3209_, lean_box(0), v___x_3223_);
v___f_3225_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__3), 3, 2);
lean_closure_set(v___f_3225_, 0, v___y_3222_);
lean_closure_set(v___f_3225_, 1, v_toPure_3210_);
lean_inc(v_toBind_3211_);
v___x_3226_ = lean_apply_4(v_toBind_3211_, lean_box(0), lean_box(0), v___x_3224_, v___f_3225_);
v___x_3227_ = lean_apply_4(v_toBind_3211_, lean_box(0), lean_box(0), v___x_3226_, v___f_3212_);
return v___x_3227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__4___boxed(lean_object* v_e_3228_, lean_object* v_inst_3229_, lean_object* v_toPure_3230_, lean_object* v_toBind_3231_, lean_object* v___f_3232_, lean_object* v_fa_3233_, lean_object* v_f_3234_, lean_object* v_a_3235_, lean_object* v_b_3236_, lean_object* v_ra_3237_, lean_object* v_rb_3238_, lean_object* v_h_u2081_3239_, lean_object* v_h_u2082_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_){
_start:
{
lean_object* v_res_3243_; 
v_res_3243_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__4(v_e_3228_, v_inst_3229_, v_toPure_3230_, v_toBind_3231_, v___f_3232_, v_fa_3233_, v_f_3234_, v_a_3235_, v_b_3236_, v_ra_3237_, v_rb_3238_, v_h_u2081_3239_, v_h_u2082_3240_, v___y_3241_, v___y_3242_);
lean_dec_ref(v___y_3241_);
return v_res_3243_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__9(lean_object* v_a_3244_, lean_object* v_b_3245_){
_start:
{
lean_object* v___x_3246_; 
v___x_3246_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_3246_, 0, v_a_3244_);
lean_ctor_set(v___x_3246_, 1, v_b_3245_);
return v___x_3246_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__25(lean_object* v_toPure_3247_, lean_object* v_toBind_3248_, lean_object* v___x_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_){
_start:
{
lean_object* v___f_3252_; lean_object* v___x_3253_; 
v___f_3252_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__3), 3, 2);
lean_closure_set(v___f_3252_, 0, v___y_3251_);
lean_closure_set(v___f_3252_, 1, v_toPure_3247_);
v___x_3253_ = lean_apply_4(v_toBind_3248_, lean_box(0), lean_box(0), v___x_3249_, v___f_3252_);
return v___x_3253_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__25___boxed(lean_object* v_toPure_3254_, lean_object* v_toBind_3255_, lean_object* v___x_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_){
_start:
{
lean_object* v_res_3259_; 
v_res_3259_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__25(v_toPure_3254_, v_toBind_3255_, v___x_3256_, v___y_3257_, v___y_3258_);
lean_dec_ref(v___y_3257_);
return v_res_3259_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17(lean_object* v_snd_3260_, lean_object* v_toPure_3261_, lean_object* v_a_3262_){
_start:
{
lean_object* v___x_3263_; lean_object* v___x_3264_; 
v___x_3263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3263_, 0, v_a_3262_);
lean_ctor_set(v___x_3263_, 1, v_snd_3260_);
v___x_3264_ = lean_apply_2(v_toPure_3261_, lean_box(0), v___x_3263_);
return v___x_3264_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__38(lean_object* v_e_3265_, lean_object* v_fn_3266_, lean_object* v_arg_3267_, lean_object* v_inst_3268_, lean_object* v_toPure_3269_, lean_object* v_toBind_3270_, lean_object* v___f_3271_, lean_object* v_____x_3272_){
_start:
{
lean_object* v_fst_3273_; lean_object* v_snd_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___f_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; 
v_fst_3273_ = lean_ctor_get(v_____x_3272_, 0);
lean_inc(v_fst_3273_);
v_snd_3274_ = lean_ctor_get(v_____x_3272_, 1);
lean_inc(v_snd_3274_);
lean_dec_ref(v_____x_3272_);
v___x_3275_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkCongrArg___boxed), 12, 5);
lean_closure_set(v___x_3275_, 0, v_e_3265_);
lean_closure_set(v___x_3275_, 1, v_fn_3266_);
lean_closure_set(v___x_3275_, 2, v_arg_3267_);
lean_closure_set(v___x_3275_, 3, v_fst_3273_);
lean_closure_set(v___x_3275_, 4, lean_box(0));
v___x_3276_ = lean_apply_2(v_inst_3268_, lean_box(0), v___x_3275_);
v___f_3277_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_3277_, 0, v_snd_3274_);
lean_closure_set(v___f_3277_, 1, v_toPure_3269_);
lean_inc(v_toBind_3270_);
v___x_3278_ = lean_apply_4(v_toBind_3270_, lean_box(0), lean_box(0), v___x_3276_, v___f_3277_);
v___x_3279_ = lean_apply_4(v_toBind_3270_, lean_box(0), lean_box(0), v___x_3278_, v___f_3271_);
return v___x_3279_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13(lean_object* v_snd_3280_, lean_object* v_toPure_3281_, lean_object* v_a_3282_){
_start:
{
lean_object* v___x_3283_; lean_object* v___x_3284_; 
v___x_3283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3283_, 0, v_a_3282_);
lean_ctor_set(v___x_3283_, 1, v_snd_3280_);
v___x_3284_ = lean_apply_2(v_toPure_3281_, lean_box(0), v___x_3283_);
return v___x_3284_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__44(lean_object* v_inst_3285_, lean_object* v_inst_3286_, lean_object* v_a_3287_, uint8_t v___x_3288_, lean_object* v_toPure_3289_, lean_object* v_e_3290_, lean_object* v_toBind_3291_, lean_object* v___f_3292_, lean_object* v_____x_3293_){
_start:
{
lean_object* v_fst_3294_; 
v_fst_3294_ = lean_ctor_get(v_____x_3293_, 0);
if (lean_obj_tag(v_fst_3294_) == 1)
{
lean_object* v_snd_3295_; lean_object* v___x_3297_; uint8_t v_isShared_3298_; uint8_t v_isSharedCheck_3311_; 
lean_inc_ref(v_fst_3294_);
lean_dec(v___f_3292_);
lean_dec(v_toBind_3291_);
lean_dec_ref(v_e_3290_);
v_snd_3295_ = lean_ctor_get(v_____x_3293_, 1);
v_isSharedCheck_3311_ = !lean_is_exclusive(v_____x_3293_);
if (v_isSharedCheck_3311_ == 0)
{
lean_object* v_unused_3312_; 
v_unused_3312_ = lean_ctor_get(v_____x_3293_, 0);
lean_dec(v_unused_3312_);
v___x_3297_ = v_____x_3293_;
v_isShared_3298_ = v_isSharedCheck_3311_;
goto v_resetjp_3296_;
}
else
{
lean_inc(v_snd_3295_);
lean_dec(v_____x_3293_);
v___x_3297_ = lean_box(0);
v_isShared_3298_ = v_isSharedCheck_3311_;
goto v_resetjp_3296_;
}
v_resetjp_3296_:
{
lean_object* v_val_3299_; lean_object* v___x_3300_; uint8_t v___x_3301_; 
v_val_3299_ = lean_ctor_get(v_fst_3294_, 0);
lean_inc(v_val_3299_);
lean_dec_ref_known(v_fst_3294_, 1);
v___x_3300_ = lean_unsigned_to_nat(0u);
v___x_3301_ = lean_nat_dec_eq(v_val_3299_, v___x_3300_);
if (v___x_3301_ == 0)
{
lean_object* v___x_3302_; 
lean_del_object(v___x_3297_);
lean_dec(v_toPure_3289_);
v___x_3302_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg(v_inst_3285_, v_inst_3286_, v_val_3299_, v_a_3287_, v_snd_3295_);
return v___x_3302_;
}
else
{
lean_object* v___x_3303_; lean_object* v___x_3304_; lean_object* v___x_3305_; lean_object* v___x_3306_; lean_object* v___x_3308_; 
lean_dec(v_val_3299_);
lean_dec(v_inst_3286_);
lean_dec_ref(v_inst_3285_);
v___x_3303_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3303_, 0, v___x_3288_);
lean_ctor_set_uint8(v___x_3303_, 1, v___x_3288_);
v___x_3304_ = lean_box(0);
v___x_3305_ = lean_box(0);
v___x_3306_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3306_, 0, v___x_3303_);
lean_ctor_set(v___x_3306_, 1, v___x_3304_);
lean_ctor_set(v___x_3306_, 2, v___x_3305_);
lean_ctor_set_uint8(v___x_3306_, sizeof(void*)*3, v___x_3288_);
if (v_isShared_3298_ == 0)
{
lean_ctor_set(v___x_3297_, 0, v___x_3306_);
v___x_3308_ = v___x_3297_;
goto v_reusejp_3307_;
}
else
{
lean_object* v_reuseFailAlloc_3310_; 
v_reuseFailAlloc_3310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3310_, 0, v___x_3306_);
lean_ctor_set(v_reuseFailAlloc_3310_, 1, v_snd_3295_);
v___x_3308_ = v_reuseFailAlloc_3310_;
goto v_reusejp_3307_;
}
v_reusejp_3307_:
{
lean_object* v___x_3309_; 
v___x_3309_ = lean_apply_2(v_toPure_3289_, lean_box(0), v___x_3308_);
return v___x_3309_;
}
}
}
}
else
{
lean_object* v_snd_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___f_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; 
lean_dec_ref(v_inst_3285_);
v_snd_3313_ = lean_ctor_get(v_____x_3293_, 1);
lean_inc(v_snd_3313_);
lean_dec_ref(v_____x_3293_);
v___x_3314_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed), 8, 1);
lean_closure_set(v___x_3314_, 0, v_e_3290_);
v___x_3315_ = lean_apply_2(v_inst_3286_, lean_box(0), v___x_3314_);
v___f_3316_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13), 3, 2);
lean_closure_set(v___f_3316_, 0, v_snd_3313_);
lean_closure_set(v___f_3316_, 1, v_toPure_3289_);
lean_inc(v_toBind_3291_);
v___x_3317_ = lean_apply_4(v_toBind_3291_, lean_box(0), lean_box(0), v___x_3315_, v___f_3316_);
v___x_3318_ = lean_apply_4(v_toBind_3291_, lean_box(0), lean_box(0), v___x_3317_, v___f_3292_);
return v___x_3318_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__44___boxed(lean_object* v_inst_3319_, lean_object* v_inst_3320_, lean_object* v_a_3321_, lean_object* v___x_3322_, lean_object* v_toPure_3323_, lean_object* v_e_3324_, lean_object* v_toBind_3325_, lean_object* v___f_3326_, lean_object* v_____x_3327_){
_start:
{
uint8_t v___x_23719__boxed_3328_; lean_object* v_res_3329_; 
v___x_23719__boxed_3328_ = lean_unbox(v___x_3322_);
v_res_3329_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__44(v_inst_3319_, v_inst_3320_, v_a_3321_, v___x_23719__boxed_3328_, v_toPure_3323_, v_e_3324_, v_toBind_3325_, v___f_3326_, v_____x_3327_);
lean_dec_ref(v_a_3321_);
return v_res_3329_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__0(void){
_start:
{
lean_object* v___x_3330_; lean_object* v___f_3331_; 
v___x_3330_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___f_3331_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3331_, 0, v___x_3330_);
return v___f_3331_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41(lean_object* v___f_3334_, lean_object* v_a_3335_, lean_object* v_toBind_3336_, lean_object* v___f_3337_, lean_object* v_arg_3338_, lean_object* v_fst_3339_, uint8_t v___x_3340_, lean_object* v_toPure_3341_, lean_object* v_____x_3342_){
_start:
{
lean_object* v_fst_3343_; lean_object* v_snd_3344_; lean_object* v___x_3346_; uint8_t v_isShared_3347_; uint8_t v_isSharedCheck_3367_; 
v_fst_3343_ = lean_ctor_get(v_____x_3342_, 0);
v_snd_3344_ = lean_ctor_get(v_____x_3342_, 1);
v_isSharedCheck_3367_ = !lean_is_exclusive(v_____x_3342_);
if (v_isSharedCheck_3367_ == 0)
{
v___x_3346_ = v_____x_3342_;
v_isShared_3347_ = v_isSharedCheck_3367_;
goto v_resetjp_3345_;
}
else
{
lean_inc(v_snd_3344_);
lean_inc(v_fst_3343_);
lean_dec(v_____x_3342_);
v___x_3346_ = lean_box(0);
v_isShared_3347_ = v_isSharedCheck_3367_;
goto v_resetjp_3345_;
}
v_resetjp_3345_:
{
lean_object* v___f_3351_; lean_object* v___x_3352_; lean_object* v___x_3353_; uint8_t v___x_3354_; 
v___f_3351_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__0);
v___x_3352_ = l_Lean_Expr_rawNatLit_x3f(v_arg_3338_);
v___x_3353_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__1));
v___x_3354_ = l_instBEqOption_beq___redArg(v___f_3351_, v___x_3352_, v___x_3353_);
if (v___x_3354_ == 0)
{
lean_del_object(v___x_3346_);
lean_dec(v_fst_3343_);
lean_dec(v_toPure_3341_);
goto v___jp_3348_;
}
else
{
lean_object* v_zeroNum_3355_; size_t v___x_3356_; size_t v___x_3357_; uint8_t v___x_3358_; 
v_zeroNum_3355_ = lean_ctor_get(v_fst_3339_, 6);
v___x_3356_ = lean_ptr_addr(v_zeroNum_3355_);
v___x_3357_ = lean_ptr_addr(v_fst_3343_);
lean_dec(v_fst_3343_);
v___x_3358_ = lean_usize_dec_eq(v___x_3356_, v___x_3357_);
if (v___x_3358_ == 0)
{
lean_del_object(v___x_3346_);
lean_dec(v_toPure_3341_);
goto v___jp_3348_;
}
else
{
lean_object* v___x_3359_; lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; lean_object* v___x_3364_; 
lean_dec(v___f_3337_);
lean_dec(v_toBind_3336_);
lean_dec(v___f_3334_);
v___x_3359_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3359_, 0, v___x_3340_);
lean_ctor_set_uint8(v___x_3359_, 1, v___x_3340_);
v___x_3360_ = lean_box(0);
v___x_3361_ = lean_box(0);
v___x_3362_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3362_, 0, v___x_3359_);
lean_ctor_set(v___x_3362_, 1, v___x_3360_);
lean_ctor_set(v___x_3362_, 2, v___x_3361_);
lean_ctor_set_uint8(v___x_3362_, sizeof(void*)*3, v___x_3340_);
if (v_isShared_3347_ == 0)
{
lean_ctor_set(v___x_3346_, 0, v___x_3362_);
v___x_3364_ = v___x_3346_;
goto v_reusejp_3363_;
}
else
{
lean_object* v_reuseFailAlloc_3366_; 
v_reuseFailAlloc_3366_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3366_, 0, v___x_3362_);
lean_ctor_set(v_reuseFailAlloc_3366_, 1, v_snd_3344_);
v___x_3364_ = v_reuseFailAlloc_3366_;
goto v_reusejp_3363_;
}
v_reusejp_3363_:
{
lean_object* v___x_3365_; 
v___x_3365_ = lean_apply_2(v_toPure_3341_, lean_box(0), v___x_3364_);
return v___x_3365_;
}
}
}
v___jp_3348_:
{
lean_object* v___x_3349_; lean_object* v___x_3350_; 
lean_inc_ref(v_a_3335_);
v___x_3349_ = lean_apply_2(v___f_3334_, v_a_3335_, v_snd_3344_);
v___x_3350_ = lean_apply_4(v_toBind_3336_, lean_box(0), lean_box(0), v___x_3349_, v___f_3337_);
return v___x_3350_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___boxed(lean_object* v___f_3368_, lean_object* v_a_3369_, lean_object* v_toBind_3370_, lean_object* v___f_3371_, lean_object* v_arg_3372_, lean_object* v_fst_3373_, lean_object* v___x_3374_, lean_object* v_toPure_3375_, lean_object* v_____x_3376_){
_start:
{
uint8_t v___x_23794__boxed_3377_; lean_object* v_res_3378_; 
v___x_23794__boxed_3377_ = lean_unbox(v___x_3374_);
v_res_3378_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41(v___f_3368_, v_a_3369_, v_toBind_3370_, v___f_3371_, v_arg_3372_, v_fst_3373_, v___x_23794__boxed_3377_, v_toPure_3375_, v_____x_3376_);
lean_dec_ref(v_fst_3373_);
lean_dec_ref(v_a_3369_);
return v_res_3378_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__36(lean_object* v_inst_3379_, lean_object* v_e_3380_, uint8_t v___x_3381_, lean_object* v_____x_3382_){
_start:
{
lean_object* v_fst_3383_; lean_object* v_snd_3384_; lean_object* v___x_3385_; 
v_fst_3383_ = lean_ctor_get(v_____x_3382_, 0);
lean_inc(v_fst_3383_);
v_snd_3384_ = lean_ctor_get(v_____x_3382_, 1);
lean_inc(v_snd_3384_);
lean_dec_ref(v_____x_3382_);
v___x_3385_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_3379_, v_e_3380_, v_fst_3383_, v___x_3381_, v_snd_3384_);
return v___x_3385_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__36___boxed(lean_object* v_inst_3386_, lean_object* v_e_3387_, lean_object* v___x_3388_, lean_object* v_____x_3389_){
_start:
{
uint8_t v___x_23861__boxed_3390_; lean_object* v_res_3391_; 
v___x_23861__boxed_3390_ = lean_unbox(v___x_3388_);
v_res_3391_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__36(v_inst_3386_, v_e_3387_, v___x_23861__boxed_3390_, v_____x_3389_);
return v_res_3391_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__35(lean_object* v___f_3392_, lean_object* v___y_3393_, lean_object* v_____x_3394_){
_start:
{
lean_object* v_fst_3395_; lean_object* v_snd_3396_; lean_object* v___x_3397_; 
v_fst_3395_ = lean_ctor_get(v_____x_3394_, 0);
lean_inc(v_fst_3395_);
v_snd_3396_ = lean_ctor_get(v_____x_3394_, 1);
lean_inc(v_snd_3396_);
lean_dec_ref(v_____x_3394_);
lean_inc_ref(v___y_3393_);
v___x_3397_ = lean_apply_3(v___f_3392_, v_fst_3395_, v___y_3393_, v_snd_3396_);
return v___x_3397_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__35___boxed(lean_object* v___f_3398_, lean_object* v___y_3399_, lean_object* v_____x_3400_){
_start:
{
lean_object* v_res_3401_; 
v_res_3401_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__35(v___f_3398_, v___y_3399_, v_____x_3400_);
lean_dec_ref(v___y_3399_);
return v_res_3401_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__37(lean_object* v_fst_3402_, uint8_t v___x_3403_, lean_object* v_toPure_3404_, lean_object* v_____x_3405_){
_start:
{
lean_object* v_fst_3406_; lean_object* v_snd_3407_; lean_object* v___x_3409_; uint8_t v_isShared_3410_; uint8_t v_isSharedCheck_3428_; 
v_fst_3406_ = lean_ctor_get(v_____x_3405_, 0);
v_snd_3407_ = lean_ctor_get(v_____x_3405_, 1);
v_isSharedCheck_3428_ = !lean_is_exclusive(v_____x_3405_);
if (v_isSharedCheck_3428_ == 0)
{
v___x_3409_ = v_____x_3405_;
v_isShared_3410_ = v_isSharedCheck_3428_;
goto v_resetjp_3408_;
}
else
{
lean_inc(v_snd_3407_);
lean_inc(v_fst_3406_);
lean_dec(v_____x_3405_);
v___x_3409_ = lean_box(0);
v_isShared_3410_ = v_isSharedCheck_3428_;
goto v_resetjp_3408_;
}
v_resetjp_3408_:
{
lean_object* v_re_3411_; lean_object* v_p_3412_; lean_object* v___x_3414_; uint8_t v_isShared_3415_; uint8_t v_isSharedCheck_3426_; 
v_re_3411_ = lean_ctor_get(v_fst_3402_, 1);
v_p_3412_ = lean_ctor_get(v_fst_3402_, 2);
v_isSharedCheck_3426_ = !lean_is_exclusive(v_fst_3402_);
if (v_isSharedCheck_3426_ == 0)
{
lean_object* v_unused_3427_; 
v_unused_3427_ = lean_ctor_get(v_fst_3402_, 0);
lean_dec(v_unused_3427_);
v___x_3414_ = v_fst_3402_;
v_isShared_3415_ = v_isSharedCheck_3426_;
goto v_resetjp_3413_;
}
else
{
lean_inc(v_p_3412_);
lean_inc(v_re_3411_);
lean_dec(v_fst_3402_);
v___x_3414_ = lean_box(0);
v_isShared_3415_ = v_isSharedCheck_3426_;
goto v_resetjp_3413_;
}
v_resetjp_3413_:
{
lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3420_; 
v___x_3416_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3416_, 0, v_re_3411_);
v___x_3417_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10);
v___x_3418_ = l_Lean_Grind_Linarith_Poly_mul(v_p_3412_, v___x_3417_);
if (v_isShared_3415_ == 0)
{
lean_ctor_set(v___x_3414_, 2, v___x_3418_);
lean_ctor_set(v___x_3414_, 1, v___x_3416_);
lean_ctor_set(v___x_3414_, 0, v_fst_3406_);
v___x_3420_ = v___x_3414_;
goto v_reusejp_3419_;
}
else
{
lean_object* v_reuseFailAlloc_3425_; 
v_reuseFailAlloc_3425_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3425_, 0, v_fst_3406_);
lean_ctor_set(v_reuseFailAlloc_3425_, 1, v___x_3416_);
lean_ctor_set(v_reuseFailAlloc_3425_, 2, v___x_3418_);
v___x_3420_ = v_reuseFailAlloc_3425_;
goto v_reusejp_3419_;
}
v_reusejp_3419_:
{
lean_object* v___x_3422_; 
lean_ctor_set_uint8(v___x_3420_, sizeof(void*)*3, v___x_3403_);
if (v_isShared_3410_ == 0)
{
lean_ctor_set(v___x_3409_, 0, v___x_3420_);
v___x_3422_ = v___x_3409_;
goto v_reusejp_3421_;
}
else
{
lean_object* v_reuseFailAlloc_3424_; 
v_reuseFailAlloc_3424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3424_, 0, v___x_3420_);
lean_ctor_set(v_reuseFailAlloc_3424_, 1, v_snd_3407_);
v___x_3422_ = v_reuseFailAlloc_3424_;
goto v_reusejp_3421_;
}
v_reusejp_3421_:
{
lean_object* v___x_3423_; 
v___x_3423_ = lean_apply_2(v_toPure_3404_, lean_box(0), v___x_3422_);
return v___x_3423_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__37___boxed(lean_object* v_fst_3429_, lean_object* v___x_3430_, lean_object* v_toPure_3431_, lean_object* v_____x_3432_){
_start:
{
uint8_t v___x_23895__boxed_3433_; lean_object* v_res_3434_; 
v___x_23895__boxed_3433_ = lean_unbox(v___x_3430_);
v_res_3434_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__37(v_fst_3429_, v___x_23895__boxed_3433_, v_toPure_3431_, v_____x_3432_);
return v_res_3434_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__26(lean_object* v_snd_3435_, lean_object* v_toPure_3436_, lean_object* v_a_3437_){
_start:
{
lean_object* v___x_3438_; lean_object* v___x_3439_; 
v___x_3438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3438_, 0, v_a_3437_);
lean_ctor_set(v___x_3438_, 1, v_snd_3435_);
v___x_3439_ = lean_apply_2(v_toPure_3436_, lean_box(0), v___x_3438_);
return v___x_3439_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__42(lean_object* v_toPure_3440_, lean_object* v_toBind_3441_, lean_object* v___x_3442_, lean_object* v___f_3443_, lean_object* v_fst_3444_, lean_object* v_e_3445_, lean_object* v_fn_3446_, lean_object* v_arg_3447_, lean_object* v_inst_3448_, lean_object* v___f_3449_, lean_object* v_____x_3450_){
_start:
{
lean_object* v_fst_3451_; uint8_t v___x_3452_; 
v_fst_3451_ = lean_ctor_get(v_____x_3450_, 0);
v___x_3452_ = lean_unbox(v_fst_3451_);
if (v___x_3452_ == 0)
{
lean_object* v_snd_3453_; lean_object* v___f_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; 
lean_dec(v___f_3449_);
lean_dec(v_inst_3448_);
lean_dec_ref(v_arg_3447_);
lean_dec_ref(v_fn_3446_);
lean_dec_ref(v_e_3445_);
lean_dec_ref(v_fst_3444_);
v_snd_3453_ = lean_ctor_get(v_____x_3450_, 1);
lean_inc(v_snd_3453_);
lean_dec_ref(v_____x_3450_);
v___f_3454_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__26), 3, 2);
lean_closure_set(v___f_3454_, 0, v_snd_3453_);
lean_closure_set(v___f_3454_, 1, v_toPure_3440_);
lean_inc(v_toBind_3441_);
v___x_3455_ = lean_apply_4(v_toBind_3441_, lean_box(0), lean_box(0), v___x_3442_, v___f_3454_);
v___x_3456_ = lean_apply_4(v_toBind_3441_, lean_box(0), lean_box(0), v___x_3455_, v___f_3443_);
return v___x_3456_;
}
else
{
lean_object* v_snd_3457_; lean_object* v_r_3458_; lean_object* v___x_3459_; lean_object* v___x_3460_; lean_object* v___f_3461_; lean_object* v___x_3462_; lean_object* v___x_3463_; 
lean_dec(v___f_3443_);
lean_dec(v___x_3442_);
v_snd_3457_ = lean_ctor_get(v_____x_3450_, 1);
lean_inc(v_snd_3457_);
lean_dec_ref(v_____x_3450_);
v_r_3458_ = lean_ctor_get(v_fst_3444_, 0);
lean_inc_ref(v_r_3458_);
lean_dec_ref(v_fst_3444_);
v___x_3459_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkCongrArg___boxed), 12, 5);
lean_closure_set(v___x_3459_, 0, v_e_3445_);
lean_closure_set(v___x_3459_, 1, v_fn_3446_);
lean_closure_set(v___x_3459_, 2, v_arg_3447_);
lean_closure_set(v___x_3459_, 3, v_r_3458_);
lean_closure_set(v___x_3459_, 4, lean_box(0));
v___x_3460_ = lean_apply_2(v_inst_3448_, lean_box(0), v___x_3459_);
v___f_3461_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_3461_, 0, v_snd_3457_);
lean_closure_set(v___f_3461_, 1, v_toPure_3440_);
lean_inc(v_toBind_3441_);
v___x_3462_ = lean_apply_4(v_toBind_3441_, lean_box(0), lean_box(0), v___x_3460_, v___f_3461_);
v___x_3463_ = lean_apply_4(v_toBind_3441_, lean_box(0), lean_box(0), v___x_3462_, v___f_3449_);
return v___x_3463_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__39(lean_object* v_inst_3464_, lean_object* v_inst_3465_, lean_object* v_inst_3466_, lean_object* v_arg_3467_, lean_object* v_fst_3468_, lean_object* v_a_3469_, lean_object* v_toBind_3470_, lean_object* v___f_3471_, lean_object* v_____x_3472_){
_start:
{
lean_object* v_snd_3473_; lean_object* v___x_3474_; lean_object* v___x_3475_; 
v_snd_3473_ = lean_ctor_get(v_____x_3472_, 1);
lean_inc(v_snd_3473_);
lean_dec_ref(v_____x_3472_);
v___x_3474_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3464_, v_inst_3465_, v_inst_3466_, v_arg_3467_, v_fst_3468_, v_a_3469_, v_snd_3473_);
v___x_3475_ = lean_apply_4(v_toBind_3470_, lean_box(0), lean_box(0), v___x_3474_, v___f_3471_);
return v___x_3475_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__39___boxed(lean_object* v_inst_3476_, lean_object* v_inst_3477_, lean_object* v_inst_3478_, lean_object* v_arg_3479_, lean_object* v_fst_3480_, lean_object* v_a_3481_, lean_object* v_toBind_3482_, lean_object* v___f_3483_, lean_object* v_____x_3484_){
_start:
{
lean_object* v_res_3485_; 
v_res_3485_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__39(v_inst_3476_, v_inst_3477_, v_inst_3478_, v_arg_3479_, v_fst_3480_, v_a_3481_, v_toBind_3482_, v___f_3483_, v_____x_3484_);
lean_dec_ref(v_a_3481_);
return v_res_3485_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__40(uint8_t v___x_3486_, lean_object* v_toPure_3487_, lean_object* v_inst_3488_, lean_object* v_inst_3489_, lean_object* v_inst_3490_, lean_object* v_arg_3491_, lean_object* v_a_3492_, lean_object* v_toBind_3493_, lean_object* v___f_3494_, lean_object* v___x_3495_, lean_object* v_e_3496_, lean_object* v_fn_3497_, lean_object* v_val_3498_, lean_object* v_____x_3499_){
_start:
{
lean_object* v_fst_3500_; lean_object* v_snd_3501_; lean_object* v___x_3502_; lean_object* v___f_3503_; lean_object* v___f_3504_; lean_object* v___f_3505_; lean_object* v___x_3506_; lean_object* v___x_3507_; 
v_fst_3500_ = lean_ctor_get(v_____x_3499_, 0);
lean_inc_n(v_fst_3500_, 3);
v_snd_3501_ = lean_ctor_get(v_____x_3499_, 1);
lean_inc(v_snd_3501_);
lean_dec_ref(v_____x_3499_);
v___x_3502_ = lean_box(v___x_3486_);
lean_inc(v_toPure_3487_);
v___f_3503_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__37___boxed), 4, 3);
lean_closure_set(v___f_3503_, 0, v_fst_3500_);
lean_closure_set(v___f_3503_, 1, v___x_3502_);
lean_closure_set(v___f_3503_, 2, v_toPure_3487_);
lean_inc_n(v_toBind_3493_, 2);
lean_inc_ref(v_a_3492_);
lean_inc_ref(v_arg_3491_);
lean_inc_n(v_inst_3489_, 2);
lean_inc_ref(v_inst_3488_);
v___f_3504_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__39___boxed), 9, 8);
lean_closure_set(v___f_3504_, 0, v_inst_3488_);
lean_closure_set(v___f_3504_, 1, v_inst_3489_);
lean_closure_set(v___f_3504_, 2, v_inst_3490_);
lean_closure_set(v___f_3504_, 3, v_arg_3491_);
lean_closure_set(v___f_3504_, 4, v_fst_3500_);
lean_closure_set(v___f_3504_, 5, v_a_3492_);
lean_closure_set(v___f_3504_, 6, v_toBind_3493_);
lean_closure_set(v___f_3504_, 7, v___f_3494_);
lean_inc_ref(v_fn_3497_);
v___f_3505_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__42), 11, 10);
lean_closure_set(v___f_3505_, 0, v_toPure_3487_);
lean_closure_set(v___f_3505_, 1, v_toBind_3493_);
lean_closure_set(v___f_3505_, 2, v___x_3495_);
lean_closure_set(v___f_3505_, 3, v___f_3504_);
lean_closure_set(v___f_3505_, 4, v_fst_3500_);
lean_closure_set(v___f_3505_, 5, v_e_3496_);
lean_closure_set(v___f_3505_, 6, v_fn_3497_);
lean_closure_set(v___f_3505_, 7, v_arg_3491_);
lean_closure_set(v___f_3505_, 8, v_inst_3489_);
lean_closure_set(v___f_3505_, 9, v___f_3503_);
v___x_3506_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(v_inst_3488_, v_inst_3489_, v_val_3498_, v_fn_3497_, v_snd_3501_);
v___x_3507_ = lean_apply_4(v_toBind_3493_, lean_box(0), lean_box(0), v___x_3506_, v___f_3505_);
return v___x_3507_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__40___boxed(lean_object* v___x_3508_, lean_object* v_toPure_3509_, lean_object* v_inst_3510_, lean_object* v_inst_3511_, lean_object* v_inst_3512_, lean_object* v_arg_3513_, lean_object* v_a_3514_, lean_object* v_toBind_3515_, lean_object* v___f_3516_, lean_object* v___x_3517_, lean_object* v_e_3518_, lean_object* v_fn_3519_, lean_object* v_val_3520_, lean_object* v_____x_3521_){
_start:
{
uint8_t v___x_24021__boxed_3522_; lean_object* v_res_3523_; 
v___x_24021__boxed_3522_ = lean_unbox(v___x_3508_);
v_res_3523_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__40(v___x_24021__boxed_3522_, v_toPure_3509_, v_inst_3510_, v_inst_3511_, v_inst_3512_, v_arg_3513_, v_a_3514_, v_toBind_3515_, v___f_3516_, v___x_3517_, v_e_3518_, v_fn_3519_, v_val_3520_, v_____x_3521_);
lean_dec_ref(v_a_3514_);
return v_res_3523_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__12(lean_object* v_expr_3524_, lean_object* v_inst_3525_, lean_object* v_inst_3526_, lean_object* v_e_3527_, lean_object* v_fst_3528_, lean_object* v_____x_3529_){
_start:
{
lean_object* v_fst_3530_; lean_object* v_snd_3531_; uint8_t v___x_3532_; lean_object* v___x_3533_; lean_object* v___x_3534_; 
v_fst_3530_ = lean_ctor_get(v_____x_3529_, 0);
lean_inc(v_fst_3530_);
v_snd_3531_ = lean_ctor_get(v_____x_3529_, 1);
lean_inc(v_snd_3531_);
lean_dec_ref(v_____x_3529_);
v___x_3532_ = 0;
lean_inc_ref(v_expr_3524_);
v___x_3533_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3533_, 0, v_expr_3524_);
lean_ctor_set(v___x_3533_, 1, v_fst_3530_);
lean_ctor_set_uint8(v___x_3533_, sizeof(void*)*2, v___x_3532_);
lean_ctor_set_uint8(v___x_3533_, sizeof(void*)*2 + 1, v___x_3532_);
v___x_3534_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(v_inst_3525_, v_inst_3526_, v_e_3527_, v_expr_3524_, v___x_3533_, v_fst_3528_, v_snd_3531_);
return v___x_3534_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__14(lean_object* v_expr_3535_, lean_object* v_inst_3536_, lean_object* v_inst_3537_, lean_object* v_e_3538_, lean_object* v_toPure_3539_, lean_object* v_toBind_3540_, lean_object* v_____x_3541_){
_start:
{
lean_object* v_fst_3542_; lean_object* v_snd_3543_; lean_object* v___f_3544_; lean_object* v___x_3545_; lean_object* v___x_3546_; lean_object* v___f_3547_; lean_object* v___x_3548_; lean_object* v___x_3549_; 
v_fst_3542_ = lean_ctor_get(v_____x_3541_, 0);
lean_inc(v_fst_3542_);
v_snd_3543_ = lean_ctor_get(v_____x_3541_, 1);
lean_inc(v_snd_3543_);
lean_dec_ref(v_____x_3541_);
lean_inc(v_inst_3537_);
lean_inc_ref(v_expr_3535_);
v___f_3544_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__12), 6, 5);
lean_closure_set(v___f_3544_, 0, v_expr_3535_);
lean_closure_set(v___f_3544_, 1, v_inst_3536_);
lean_closure_set(v___f_3544_, 2, v_inst_3537_);
lean_closure_set(v___f_3544_, 3, v_e_3538_);
lean_closure_set(v___f_3544_, 4, v_fst_3542_);
v___x_3545_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_mkEqRefl___boxed), 8, 1);
lean_closure_set(v___x_3545_, 0, v_expr_3535_);
v___x_3546_ = lean_apply_2(v_inst_3537_, lean_box(0), v___x_3545_);
v___f_3547_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13), 3, 2);
lean_closure_set(v___f_3547_, 0, v_snd_3543_);
lean_closure_set(v___f_3547_, 1, v_toPure_3539_);
lean_inc(v_toBind_3540_);
v___x_3548_ = lean_apply_4(v_toBind_3540_, lean_box(0), lean_box(0), v___x_3546_, v___f_3547_);
v___x_3549_ = lean_apply_4(v_toBind_3540_, lean_box(0), lean_box(0), v___x_3548_, v___f_3544_);
return v___x_3549_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15(lean_object* v___f_3550_, lean_object* v_fn_3551_, lean_object* v_fn_3552_, lean_object* v_arg_3553_, lean_object* v_arg_3554_, lean_object* v_fst_3555_, lean_object* v___y_3556_, lean_object* v_____x_3557_){
_start:
{
lean_object* v_fst_3558_; lean_object* v_snd_3559_; lean_object* v___x_3560_; 
v_fst_3558_ = lean_ctor_get(v_____x_3557_, 0);
lean_inc(v_fst_3558_);
v_snd_3559_ = lean_ctor_get(v_____x_3557_, 1);
lean_inc(v_snd_3559_);
lean_dec_ref(v_____x_3557_);
lean_inc_ref(v___y_3556_);
v___x_3560_ = lean_apply_10(v___f_3550_, v_fn_3551_, v_fn_3552_, v_arg_3553_, v_arg_3554_, v_fst_3555_, v_fst_3558_, lean_box(0), lean_box(0), v___y_3556_, v_snd_3559_);
return v___x_3560_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15___boxed(lean_object* v___f_3561_, lean_object* v_fn_3562_, lean_object* v_fn_3563_, lean_object* v_arg_3564_, lean_object* v_arg_3565_, lean_object* v_fst_3566_, lean_object* v___y_3567_, lean_object* v_____x_3568_){
_start:
{
lean_object* v_res_3569_; 
v_res_3569_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15(v___f_3561_, v_fn_3562_, v_fn_3563_, v_arg_3564_, v_arg_3565_, v_fst_3566_, v___y_3567_, v_____x_3568_);
lean_dec_ref(v___y_3567_);
return v_res_3569_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__27(lean_object* v___f_3570_, lean_object* v_fn_3571_, lean_object* v_fn_3572_, lean_object* v_arg_3573_, lean_object* v_arg_3574_, lean_object* v___y_3575_, lean_object* v_inst_3576_, lean_object* v_inst_3577_, lean_object* v_inst_3578_, lean_object* v_fst_3579_, lean_object* v_toBind_3580_, lean_object* v_____x_3581_){
_start:
{
lean_object* v_fst_3582_; lean_object* v_snd_3583_; lean_object* v___f_3584_; lean_object* v___x_3585_; lean_object* v___x_3586_; 
v_fst_3582_ = lean_ctor_get(v_____x_3581_, 0);
lean_inc(v_fst_3582_);
v_snd_3583_ = lean_ctor_get(v_____x_3581_, 1);
lean_inc(v_snd_3583_);
lean_dec_ref(v_____x_3581_);
lean_inc_ref(v___y_3575_);
lean_inc_ref(v_arg_3574_);
v___f_3584_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15___boxed), 8, 7);
lean_closure_set(v___f_3584_, 0, v___f_3570_);
lean_closure_set(v___f_3584_, 1, v_fn_3571_);
lean_closure_set(v___f_3584_, 2, v_fn_3572_);
lean_closure_set(v___f_3584_, 3, v_arg_3573_);
lean_closure_set(v___f_3584_, 4, v_arg_3574_);
lean_closure_set(v___f_3584_, 5, v_fst_3582_);
lean_closure_set(v___f_3584_, 6, v___y_3575_);
v___x_3585_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3576_, v_inst_3577_, v_inst_3578_, v_arg_3574_, v_fst_3579_, v___y_3575_, v_snd_3583_);
v___x_3586_ = lean_apply_4(v_toBind_3580_, lean_box(0), lean_box(0), v___x_3585_, v___f_3584_);
return v___x_3586_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__27___boxed(lean_object* v___f_3587_, lean_object* v_fn_3588_, lean_object* v_fn_3589_, lean_object* v_arg_3590_, lean_object* v_arg_3591_, lean_object* v___y_3592_, lean_object* v_inst_3593_, lean_object* v_inst_3594_, lean_object* v_inst_3595_, lean_object* v_fst_3596_, lean_object* v_toBind_3597_, lean_object* v_____x_3598_){
_start:
{
lean_object* v_res_3599_; 
v_res_3599_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__27(v___f_3587_, v_fn_3588_, v_fn_3589_, v_arg_3590_, v_arg_3591_, v___y_3592_, v_inst_3593_, v_inst_3594_, v_inst_3595_, v_fst_3596_, v_toBind_3597_, v_____x_3598_);
lean_dec_ref(v___y_3592_);
return v_res_3599_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__28(lean_object* v___x_3600_, lean_object* v___x_3601_, lean_object* v_toPure_3602_, lean_object* v_____x_3603_){
_start:
{
lean_object* v_fst_3604_; lean_object* v_snd_3605_; lean_object* v___x_3607_; uint8_t v_isShared_3608_; uint8_t v_isSharedCheck_3615_; 
v_fst_3604_ = lean_ctor_get(v_____x_3603_, 0);
v_snd_3605_ = lean_ctor_get(v_____x_3603_, 1);
v_isSharedCheck_3615_ = !lean_is_exclusive(v_____x_3603_);
if (v_isSharedCheck_3615_ == 0)
{
v___x_3607_ = v_____x_3603_;
v_isShared_3608_ = v_isSharedCheck_3615_;
goto v_resetjp_3606_;
}
else
{
lean_inc(v_snd_3605_);
lean_inc(v_fst_3604_);
lean_dec(v_____x_3603_);
v___x_3607_ = lean_box(0);
v_isShared_3608_ = v_isSharedCheck_3615_;
goto v_resetjp_3606_;
}
v_resetjp_3606_:
{
uint8_t v___x_3609_; lean_object* v___x_3610_; lean_object* v___x_3612_; 
v___x_3609_ = 0;
v___x_3610_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3610_, 0, v_fst_3604_);
lean_ctor_set(v___x_3610_, 1, v___x_3600_);
lean_ctor_set(v___x_3610_, 2, v___x_3601_);
lean_ctor_set_uint8(v___x_3610_, sizeof(void*)*3, v___x_3609_);
if (v_isShared_3608_ == 0)
{
lean_ctor_set(v___x_3607_, 0, v___x_3610_);
v___x_3612_ = v___x_3607_;
goto v_reusejp_3611_;
}
else
{
lean_object* v_reuseFailAlloc_3614_; 
v_reuseFailAlloc_3614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3614_, 0, v___x_3610_);
lean_ctor_set(v_reuseFailAlloc_3614_, 1, v_snd_3605_);
v___x_3612_ = v_reuseFailAlloc_3614_;
goto v_reusejp_3611_;
}
v_reusejp_3611_:
{
lean_object* v___x_3613_; 
v___x_3613_ = lean_apply_2(v_toPure_3602_, lean_box(0), v___x_3612_);
return v___x_3613_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__31(lean_object* v___x_3616_, lean_object* v_inst_3617_, lean_object* v_inst_3618_, lean_object* v_inst_3619_, lean_object* v_arg_3620_, lean_object* v_fst_3621_, lean_object* v___y_3622_, lean_object* v_toBind_3623_, lean_object* v___f_3624_, lean_object* v_e_3625_, lean_object* v_fn_3626_, lean_object* v_fn_3627_, lean_object* v_arg_3628_, lean_object* v_r_3629_, lean_object* v_r_3630_, lean_object* v_toPure_3631_, lean_object* v___f_3632_, lean_object* v_____x_3633_){
_start:
{
lean_object* v_fst_3634_; lean_object* v_snd_3635_; lean_object* v_maxTerms_3636_; lean_object* v___x_3637_; uint8_t v___x_3638_; 
v_fst_3634_ = lean_ctor_get(v_____x_3633_, 0);
lean_inc(v_fst_3634_);
v_snd_3635_ = lean_ctor_get(v_____x_3633_, 1);
lean_inc(v_snd_3635_);
lean_dec_ref(v_____x_3633_);
v_maxTerms_3636_ = lean_ctor_get(v_fst_3634_, 3);
lean_inc(v_maxTerms_3636_);
lean_dec(v_fst_3634_);
v___x_3637_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength(v___x_3616_);
v___x_3638_ = lean_nat_dec_le(v___x_3637_, v_maxTerms_3636_);
lean_dec(v_maxTerms_3636_);
lean_dec(v___x_3637_);
if (v___x_3638_ == 0)
{
lean_object* v___x_3639_; lean_object* v___x_3640_; 
lean_dec(v___f_3632_);
lean_dec(v_toPure_3631_);
lean_dec_ref(v_r_3630_);
lean_dec_ref(v_r_3629_);
lean_dec_ref(v_arg_3628_);
lean_dec_ref(v_fn_3627_);
lean_dec_ref(v_fn_3626_);
lean_dec_ref(v_e_3625_);
v___x_3639_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3617_, v_inst_3618_, v_inst_3619_, v_arg_3620_, v_fst_3621_, v___y_3622_, v_snd_3635_);
v___x_3640_ = lean_apply_4(v_toBind_3623_, lean_box(0), lean_box(0), v___x_3639_, v___f_3624_);
return v___x_3640_;
}
else
{
lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___f_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; 
lean_dec(v___f_3624_);
lean_dec_ref(v_fst_3621_);
lean_dec(v_inst_3619_);
lean_dec_ref(v_inst_3617_);
v___x_3641_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___boxed), 16, 9);
lean_closure_set(v___x_3641_, 0, v_e_3625_);
lean_closure_set(v___x_3641_, 1, v_fn_3626_);
lean_closure_set(v___x_3641_, 2, v_fn_3627_);
lean_closure_set(v___x_3641_, 3, v_arg_3620_);
lean_closure_set(v___x_3641_, 4, v_arg_3628_);
lean_closure_set(v___x_3641_, 5, v_r_3629_);
lean_closure_set(v___x_3641_, 6, v_r_3630_);
lean_closure_set(v___x_3641_, 7, lean_box(0));
lean_closure_set(v___x_3641_, 8, lean_box(0));
v___x_3642_ = lean_apply_2(v_inst_3618_, lean_box(0), v___x_3641_);
v___f_3643_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_3643_, 0, v_snd_3635_);
lean_closure_set(v___f_3643_, 1, v_toPure_3631_);
lean_inc(v_toBind_3623_);
v___x_3644_ = lean_apply_4(v_toBind_3623_, lean_box(0), lean_box(0), v___x_3642_, v___f_3643_);
v___x_3645_ = lean_apply_4(v_toBind_3623_, lean_box(0), lean_box(0), v___x_3644_, v___f_3632_);
return v___x_3645_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__31___boxed(lean_object** _args){
lean_object* v___x_3646_ = _args[0];
lean_object* v_inst_3647_ = _args[1];
lean_object* v_inst_3648_ = _args[2];
lean_object* v_inst_3649_ = _args[3];
lean_object* v_arg_3650_ = _args[4];
lean_object* v_fst_3651_ = _args[5];
lean_object* v___y_3652_ = _args[6];
lean_object* v_toBind_3653_ = _args[7];
lean_object* v___f_3654_ = _args[8];
lean_object* v_e_3655_ = _args[9];
lean_object* v_fn_3656_ = _args[10];
lean_object* v_fn_3657_ = _args[11];
lean_object* v_arg_3658_ = _args[12];
lean_object* v_r_3659_ = _args[13];
lean_object* v_r_3660_ = _args[14];
lean_object* v_toPure_3661_ = _args[15];
lean_object* v___f_3662_ = _args[16];
lean_object* v_____x_3663_ = _args[17];
_start:
{
lean_object* v_res_3664_; 
v_res_3664_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__31(v___x_3646_, v_inst_3647_, v_inst_3648_, v_inst_3649_, v_arg_3650_, v_fst_3651_, v___y_3652_, v_toBind_3653_, v___f_3654_, v_e_3655_, v_fn_3656_, v_fn_3657_, v_arg_3658_, v_r_3659_, v_r_3660_, v_toPure_3661_, v___f_3662_, v_____x_3663_);
lean_dec_ref(v___y_3652_);
lean_dec(v___x_3646_);
return v_res_3664_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__30(lean_object* v_toPure_3665_, lean_object* v_toBind_3666_, lean_object* v___x_3667_, lean_object* v___f_3668_, lean_object* v_fst_3669_, lean_object* v_fst_3670_, lean_object* v_mk_3671_, lean_object* v_op_3672_, lean_object* v_inst_3673_, lean_object* v_inst_3674_, lean_object* v_inst_3675_, lean_object* v_arg_3676_, lean_object* v___y_3677_, lean_object* v___f_3678_, lean_object* v_e_3679_, lean_object* v_fn_3680_, lean_object* v_fn_3681_, lean_object* v_arg_3682_, lean_object* v_____x_3683_){
_start:
{
lean_object* v_fst_3684_; uint8_t v___x_3685_; 
v_fst_3684_ = lean_ctor_get(v_____x_3683_, 0);
v___x_3685_ = lean_unbox(v_fst_3684_);
if (v___x_3685_ == 0)
{
lean_object* v_snd_3686_; lean_object* v___f_3687_; lean_object* v___x_3688_; lean_object* v___x_3689_; 
lean_dec_ref(v_arg_3682_);
lean_dec_ref(v_fn_3681_);
lean_dec_ref(v_fn_3680_);
lean_dec_ref(v_e_3679_);
lean_dec(v___f_3678_);
lean_dec_ref(v_arg_3676_);
lean_dec(v_inst_3675_);
lean_dec(v_inst_3674_);
lean_dec_ref(v_inst_3673_);
lean_dec_ref(v_op_3672_);
lean_dec_ref(v_mk_3671_);
lean_dec_ref(v_fst_3670_);
lean_dec_ref(v_fst_3669_);
v_snd_3686_ = lean_ctor_get(v_____x_3683_, 1);
lean_inc(v_snd_3686_);
lean_dec_ref(v_____x_3683_);
v___f_3687_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__26), 3, 2);
lean_closure_set(v___f_3687_, 0, v_snd_3686_);
lean_closure_set(v___f_3687_, 1, v_toPure_3665_);
lean_inc(v_toBind_3666_);
v___x_3688_ = lean_apply_4(v_toBind_3666_, lean_box(0), lean_box(0), v___x_3667_, v___f_3687_);
v___x_3689_ = lean_apply_4(v_toBind_3666_, lean_box(0), lean_box(0), v___x_3688_, v___f_3668_);
return v___x_3689_;
}
else
{
lean_object* v_snd_3690_; lean_object* v___x_3692_; uint8_t v_isShared_3693_; uint8_t v_isSharedCheck_3709_; 
lean_dec(v___f_3668_);
lean_dec(v___x_3667_);
v_snd_3690_ = lean_ctor_get(v_____x_3683_, 1);
v_isSharedCheck_3709_ = !lean_is_exclusive(v_____x_3683_);
if (v_isSharedCheck_3709_ == 0)
{
lean_object* v_unused_3710_; 
v_unused_3710_ = lean_ctor_get(v_____x_3683_, 0);
lean_dec(v_unused_3710_);
v___x_3692_ = v_____x_3683_;
v_isShared_3693_ = v_isSharedCheck_3709_;
goto v_resetjp_3691_;
}
else
{
lean_inc(v_snd_3690_);
lean_dec(v_____x_3683_);
v___x_3692_ = lean_box(0);
v_isShared_3693_ = v_isSharedCheck_3709_;
goto v_resetjp_3691_;
}
v_resetjp_3691_:
{
lean_object* v_r_3694_; lean_object* v_re_3695_; lean_object* v_p_3696_; lean_object* v_r_3697_; lean_object* v_re_3698_; lean_object* v_p_3699_; lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___f_3702_; lean_object* v___f_3703_; lean_object* v___x_3705_; 
v_r_3694_ = lean_ctor_get(v_fst_3669_, 0);
lean_inc_ref(v_r_3694_);
v_re_3695_ = lean_ctor_get(v_fst_3669_, 1);
v_p_3696_ = lean_ctor_get(v_fst_3669_, 2);
v_r_3697_ = lean_ctor_get(v_fst_3670_, 0);
lean_inc_ref(v_r_3697_);
v_re_3698_ = lean_ctor_get(v_fst_3670_, 1);
lean_inc(v_re_3698_);
v_p_3699_ = lean_ctor_get(v_fst_3670_, 2);
lean_inc(v_p_3699_);
lean_dec_ref(v_fst_3670_);
lean_inc(v_re_3695_);
v___x_3700_ = lean_apply_2(v_mk_3671_, v_re_3695_, v_re_3698_);
lean_inc(v_p_3696_);
v___x_3701_ = lean_apply_2(v_op_3672_, v_p_3696_, v_p_3699_);
lean_inc_n(v_toPure_3665_, 2);
lean_inc(v___x_3701_);
v___f_3702_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__28), 4, 3);
lean_closure_set(v___f_3702_, 0, v___x_3700_);
lean_closure_set(v___f_3702_, 1, v___x_3701_);
lean_closure_set(v___f_3702_, 2, v_toPure_3665_);
lean_inc(v_toBind_3666_);
lean_inc_ref(v___y_3677_);
v___f_3703_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__31___boxed), 18, 17);
lean_closure_set(v___f_3703_, 0, v___x_3701_);
lean_closure_set(v___f_3703_, 1, v_inst_3673_);
lean_closure_set(v___f_3703_, 2, v_inst_3674_);
lean_closure_set(v___f_3703_, 3, v_inst_3675_);
lean_closure_set(v___f_3703_, 4, v_arg_3676_);
lean_closure_set(v___f_3703_, 5, v_fst_3669_);
lean_closure_set(v___f_3703_, 6, v___y_3677_);
lean_closure_set(v___f_3703_, 7, v_toBind_3666_);
lean_closure_set(v___f_3703_, 8, v___f_3678_);
lean_closure_set(v___f_3703_, 9, v_e_3679_);
lean_closure_set(v___f_3703_, 10, v_fn_3680_);
lean_closure_set(v___f_3703_, 11, v_fn_3681_);
lean_closure_set(v___f_3703_, 12, v_arg_3682_);
lean_closure_set(v___f_3703_, 13, v_r_3694_);
lean_closure_set(v___f_3703_, 14, v_r_3697_);
lean_closure_set(v___f_3703_, 15, v_toPure_3665_);
lean_closure_set(v___f_3703_, 16, v___f_3702_);
lean_inc(v_snd_3690_);
if (v_isShared_3693_ == 0)
{
lean_ctor_set(v___x_3692_, 0, v_snd_3690_);
v___x_3705_ = v___x_3692_;
goto v_reusejp_3704_;
}
else
{
lean_object* v_reuseFailAlloc_3708_; 
v_reuseFailAlloc_3708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3708_, 0, v_snd_3690_);
lean_ctor_set(v_reuseFailAlloc_3708_, 1, v_snd_3690_);
v___x_3705_ = v_reuseFailAlloc_3708_;
goto v_reusejp_3704_;
}
v_reusejp_3704_:
{
lean_object* v___x_3706_; lean_object* v___x_3707_; 
v___x_3706_ = lean_apply_2(v_toPure_3665_, lean_box(0), v___x_3705_);
v___x_3707_ = lean_apply_4(v_toBind_3666_, lean_box(0), lean_box(0), v___x_3706_, v___f_3703_);
return v___x_3707_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__30___boxed(lean_object** _args){
lean_object* v_toPure_3711_ = _args[0];
lean_object* v_toBind_3712_ = _args[1];
lean_object* v___x_3713_ = _args[2];
lean_object* v___f_3714_ = _args[3];
lean_object* v_fst_3715_ = _args[4];
lean_object* v_fst_3716_ = _args[5];
lean_object* v_mk_3717_ = _args[6];
lean_object* v_op_3718_ = _args[7];
lean_object* v_inst_3719_ = _args[8];
lean_object* v_inst_3720_ = _args[9];
lean_object* v_inst_3721_ = _args[10];
lean_object* v_arg_3722_ = _args[11];
lean_object* v___y_3723_ = _args[12];
lean_object* v___f_3724_ = _args[13];
lean_object* v_e_3725_ = _args[14];
lean_object* v_fn_3726_ = _args[15];
lean_object* v_fn_3727_ = _args[16];
lean_object* v_arg_3728_ = _args[17];
lean_object* v_____x_3729_ = _args[18];
_start:
{
lean_object* v_res_3730_; 
v_res_3730_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__30(v_toPure_3711_, v_toBind_3712_, v___x_3713_, v___f_3714_, v_fst_3715_, v_fst_3716_, v_mk_3717_, v_op_3718_, v_inst_3719_, v_inst_3720_, v_inst_3721_, v_arg_3722_, v___y_3723_, v___f_3724_, v_e_3725_, v_fn_3726_, v_fn_3727_, v_arg_3728_, v_____x_3729_);
lean_dec_ref(v___y_3723_);
return v_res_3730_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__29(lean_object* v_inst_3731_, lean_object* v_inst_3732_, lean_object* v_inst_3733_, lean_object* v_arg_3734_, lean_object* v_fst_3735_, lean_object* v___y_3736_, lean_object* v_toBind_3737_, lean_object* v___f_3738_, lean_object* v_____x_3739_){
_start:
{
lean_object* v_snd_3740_; lean_object* v___x_3741_; lean_object* v___x_3742_; 
v_snd_3740_ = lean_ctor_get(v_____x_3739_, 1);
lean_inc(v_snd_3740_);
lean_dec_ref(v_____x_3739_);
v___x_3741_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3731_, v_inst_3732_, v_inst_3733_, v_arg_3734_, v_fst_3735_, v___y_3736_, v_snd_3740_);
v___x_3742_ = lean_apply_4(v_toBind_3737_, lean_box(0), lean_box(0), v___x_3741_, v___f_3738_);
return v___x_3742_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__29___boxed(lean_object* v_inst_3743_, lean_object* v_inst_3744_, lean_object* v_inst_3745_, lean_object* v_arg_3746_, lean_object* v_fst_3747_, lean_object* v___y_3748_, lean_object* v_toBind_3749_, lean_object* v___f_3750_, lean_object* v_____x_3751_){
_start:
{
lean_object* v_res_3752_; 
v_res_3752_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__29(v_inst_3743_, v_inst_3744_, v_inst_3745_, v_arg_3746_, v_fst_3747_, v___y_3748_, v_toBind_3749_, v___f_3750_, v_____x_3751_);
lean_dec_ref(v___y_3748_);
return v_res_3752_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__32(lean_object* v___f_3753_, lean_object* v_fn_3754_, lean_object* v_fn_3755_, lean_object* v_arg_3756_, lean_object* v_arg_3757_, lean_object* v___y_3758_, lean_object* v_inst_3759_, lean_object* v_inst_3760_, lean_object* v_inst_3761_, lean_object* v_toBind_3762_, lean_object* v_fst_3763_, lean_object* v_toPure_3764_, lean_object* v___x_3765_, lean_object* v_mk_3766_, lean_object* v_op_3767_, lean_object* v_e_3768_, lean_object* v_fn_3769_, lean_object* v_____x_3770_){
_start:
{
lean_object* v_fst_3771_; lean_object* v_snd_3772_; lean_object* v___f_3773_; lean_object* v___f_3774_; lean_object* v___f_3775_; lean_object* v___x_3776_; lean_object* v___x_3777_; 
v_fst_3771_ = lean_ctor_get(v_____x_3770_, 0);
lean_inc_n(v_fst_3771_, 2);
v_snd_3772_ = lean_ctor_get(v_____x_3770_, 1);
lean_inc(v_snd_3772_);
lean_dec_ref(v_____x_3770_);
lean_inc_n(v_toBind_3762_, 3);
lean_inc_n(v_inst_3761_, 2);
lean_inc_n(v_inst_3760_, 3);
lean_inc_ref_n(v_inst_3759_, 3);
lean_inc_ref_n(v___y_3758_, 3);
lean_inc_ref(v_arg_3757_);
lean_inc_ref_n(v_arg_3756_, 2);
lean_inc_ref_n(v_fn_3755_, 2);
lean_inc_ref(v_fn_3754_);
v___f_3773_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__27___boxed), 12, 11);
lean_closure_set(v___f_3773_, 0, v___f_3753_);
lean_closure_set(v___f_3773_, 1, v_fn_3754_);
lean_closure_set(v___f_3773_, 2, v_fn_3755_);
lean_closure_set(v___f_3773_, 3, v_arg_3756_);
lean_closure_set(v___f_3773_, 4, v_arg_3757_);
lean_closure_set(v___f_3773_, 5, v___y_3758_);
lean_closure_set(v___f_3773_, 6, v_inst_3759_);
lean_closure_set(v___f_3773_, 7, v_inst_3760_);
lean_closure_set(v___f_3773_, 8, v_inst_3761_);
lean_closure_set(v___f_3773_, 9, v_fst_3771_);
lean_closure_set(v___f_3773_, 10, v_toBind_3762_);
lean_inc_ref(v___f_3773_);
lean_inc_ref(v_fst_3763_);
v___f_3774_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__29___boxed), 9, 8);
lean_closure_set(v___f_3774_, 0, v_inst_3759_);
lean_closure_set(v___f_3774_, 1, v_inst_3760_);
lean_closure_set(v___f_3774_, 2, v_inst_3761_);
lean_closure_set(v___f_3774_, 3, v_arg_3756_);
lean_closure_set(v___f_3774_, 4, v_fst_3763_);
lean_closure_set(v___f_3774_, 5, v___y_3758_);
lean_closure_set(v___f_3774_, 6, v_toBind_3762_);
lean_closure_set(v___f_3774_, 7, v___f_3773_);
v___f_3775_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__30___boxed), 19, 18);
lean_closure_set(v___f_3775_, 0, v_toPure_3764_);
lean_closure_set(v___f_3775_, 1, v_toBind_3762_);
lean_closure_set(v___f_3775_, 2, v___x_3765_);
lean_closure_set(v___f_3775_, 3, v___f_3774_);
lean_closure_set(v___f_3775_, 4, v_fst_3763_);
lean_closure_set(v___f_3775_, 5, v_fst_3771_);
lean_closure_set(v___f_3775_, 6, v_mk_3766_);
lean_closure_set(v___f_3775_, 7, v_op_3767_);
lean_closure_set(v___f_3775_, 8, v_inst_3759_);
lean_closure_set(v___f_3775_, 9, v_inst_3760_);
lean_closure_set(v___f_3775_, 10, v_inst_3761_);
lean_closure_set(v___f_3775_, 11, v_arg_3756_);
lean_closure_set(v___f_3775_, 12, v___y_3758_);
lean_closure_set(v___f_3775_, 13, v___f_3773_);
lean_closure_set(v___f_3775_, 14, v_e_3768_);
lean_closure_set(v___f_3775_, 15, v_fn_3754_);
lean_closure_set(v___f_3775_, 16, v_fn_3755_);
lean_closure_set(v___f_3775_, 17, v_arg_3757_);
v___x_3776_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(v_inst_3759_, v_inst_3760_, v_fn_3769_, v_fn_3755_, v_snd_3772_);
v___x_3777_ = lean_apply_4(v_toBind_3762_, lean_box(0), lean_box(0), v___x_3776_, v___f_3775_);
return v___x_3777_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__32___boxed(lean_object** _args){
lean_object* v___f_3778_ = _args[0];
lean_object* v_fn_3779_ = _args[1];
lean_object* v_fn_3780_ = _args[2];
lean_object* v_arg_3781_ = _args[3];
lean_object* v_arg_3782_ = _args[4];
lean_object* v___y_3783_ = _args[5];
lean_object* v_inst_3784_ = _args[6];
lean_object* v_inst_3785_ = _args[7];
lean_object* v_inst_3786_ = _args[8];
lean_object* v_toBind_3787_ = _args[9];
lean_object* v_fst_3788_ = _args[10];
lean_object* v_toPure_3789_ = _args[11];
lean_object* v___x_3790_ = _args[12];
lean_object* v_mk_3791_ = _args[13];
lean_object* v_op_3792_ = _args[14];
lean_object* v_e_3793_ = _args[15];
lean_object* v_fn_3794_ = _args[16];
lean_object* v_____x_3795_ = _args[17];
_start:
{
lean_object* v_res_3796_; 
v_res_3796_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__32(v___f_3778_, v_fn_3779_, v_fn_3780_, v_arg_3781_, v_arg_3782_, v___y_3783_, v_inst_3784_, v_inst_3785_, v_inst_3786_, v_toBind_3787_, v_fst_3788_, v_toPure_3789_, v___x_3790_, v_mk_3791_, v_op_3792_, v_e_3793_, v_fn_3794_, v_____x_3795_);
lean_dec_ref(v___y_3783_);
return v_res_3796_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__20(lean_object* v_inst_3797_, lean_object* v_inst_3798_, lean_object* v_e_3799_, lean_object* v___x_3800_, lean_object* v_fst_3801_, lean_object* v_____x_3802_){
_start:
{
lean_object* v_fst_3803_; lean_object* v_snd_3804_; lean_object* v___x_3805_; 
v_fst_3803_ = lean_ctor_get(v_____x_3802_, 0);
lean_inc(v_fst_3803_);
v_snd_3804_ = lean_ctor_get(v_____x_3802_, 1);
lean_inc(v_snd_3804_);
lean_dec_ref(v_____x_3802_);
v___x_3805_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(v_inst_3797_, v_inst_3798_, v_e_3799_, v___x_3800_, v_fst_3801_, v_fst_3803_, v_snd_3804_);
return v___x_3805_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__16(lean_object* v_mk_3806_, lean_object* v_val_3807_, lean_object* v_re_3808_, lean_object* v_p_3809_, lean_object* v_toPure_3810_, lean_object* v_____x_3811_){
_start:
{
lean_object* v_fst_3812_; lean_object* v_snd_3813_; lean_object* v___x_3815_; uint8_t v_isShared_3816_; uint8_t v_isSharedCheck_3825_; 
v_fst_3812_ = lean_ctor_get(v_____x_3811_, 0);
v_snd_3813_ = lean_ctor_get(v_____x_3811_, 1);
v_isSharedCheck_3825_ = !lean_is_exclusive(v_____x_3811_);
if (v_isSharedCheck_3825_ == 0)
{
v___x_3815_ = v_____x_3811_;
v_isShared_3816_ = v_isSharedCheck_3825_;
goto v_resetjp_3814_;
}
else
{
lean_inc(v_snd_3813_);
lean_inc(v_fst_3812_);
lean_dec(v_____x_3811_);
v___x_3815_ = lean_box(0);
v_isShared_3816_ = v_isSharedCheck_3825_;
goto v_resetjp_3814_;
}
v_resetjp_3814_:
{
lean_object* v___x_3817_; lean_object* v___x_3818_; uint8_t v___x_3819_; lean_object* v___x_3820_; lean_object* v___x_3822_; 
lean_inc(v_val_3807_);
v___x_3817_ = lean_apply_2(v_mk_3806_, v_val_3807_, v_re_3808_);
v___x_3818_ = l_Lean_Grind_Linarith_Poly_mul(v_p_3809_, v_val_3807_);
lean_dec(v_val_3807_);
v___x_3819_ = 0;
v___x_3820_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3820_, 0, v_fst_3812_);
lean_ctor_set(v___x_3820_, 1, v___x_3817_);
lean_ctor_set(v___x_3820_, 2, v___x_3818_);
lean_ctor_set_uint8(v___x_3820_, sizeof(void*)*3, v___x_3819_);
if (v_isShared_3816_ == 0)
{
lean_ctor_set(v___x_3815_, 0, v___x_3820_);
v___x_3822_ = v___x_3815_;
goto v_reusejp_3821_;
}
else
{
lean_object* v_reuseFailAlloc_3824_; 
v_reuseFailAlloc_3824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3824_, 0, v___x_3820_);
lean_ctor_set(v_reuseFailAlloc_3824_, 1, v_snd_3813_);
v___x_3822_ = v_reuseFailAlloc_3824_;
goto v_reusejp_3821_;
}
v_reusejp_3821_:
{
lean_object* v___x_3823_; 
v___x_3823_ = lean_apply_2(v_toPure_3810_, lean_box(0), v___x_3822_);
return v___x_3823_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__18(lean_object* v_arg_3826_, lean_object* v_fst_3827_, lean_object* v_lit_x3f_3828_, lean_object* v_mk_3829_, lean_object* v_toPure_3830_, lean_object* v_e_3831_, lean_object* v_fn_3832_, lean_object* v_fn_3833_, lean_object* v_arg_3834_, lean_object* v_inst_3835_, lean_object* v_toBind_3836_, lean_object* v_inst_3837_, lean_object* v_inst_3838_, lean_object* v___y_3839_, lean_object* v___f_3840_, lean_object* v_____x_3841_){
_start:
{
lean_object* v_fst_3842_; lean_object* v_snd_3843_; lean_object* v___x_3844_; lean_object* v___x_3845_; 
v_fst_3842_ = lean_ctor_get(v_____x_3841_, 0);
lean_inc(v_fst_3842_);
v_snd_3843_ = lean_ctor_get(v_____x_3841_, 1);
lean_inc(v_snd_3843_);
lean_dec_ref(v_____x_3841_);
v___x_3844_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_arg_3826_, v_fst_3827_);
v___x_3845_ = lean_apply_1(v_lit_x3f_3828_, v___x_3844_);
if (lean_obj_tag(v___x_3845_) == 1)
{
lean_object* v_val_3846_; lean_object* v_r_3847_; lean_object* v_re_3848_; lean_object* v_p_3849_; lean_object* v___f_3850_; lean_object* v___x_3851_; lean_object* v___x_3852_; lean_object* v___f_3853_; lean_object* v___x_3854_; lean_object* v___x_3855_; 
lean_dec(v___f_3840_);
lean_dec(v_inst_3838_);
lean_dec_ref(v_inst_3837_);
v_val_3846_ = lean_ctor_get(v___x_3845_, 0);
lean_inc(v_val_3846_);
lean_dec_ref_known(v___x_3845_, 1);
v_r_3847_ = lean_ctor_get(v_fst_3842_, 0);
lean_inc_ref(v_r_3847_);
v_re_3848_ = lean_ctor_get(v_fst_3842_, 1);
lean_inc(v_re_3848_);
v_p_3849_ = lean_ctor_get(v_fst_3842_, 2);
lean_inc(v_p_3849_);
lean_dec(v_fst_3842_);
lean_inc(v_toPure_3830_);
v___f_3850_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__16), 6, 5);
lean_closure_set(v___f_3850_, 0, v_mk_3829_);
lean_closure_set(v___f_3850_, 1, v_val_3846_);
lean_closure_set(v___f_3850_, 2, v_re_3848_);
lean_closure_set(v___f_3850_, 3, v_p_3849_);
lean_closure_set(v___f_3850_, 4, v_toPure_3830_);
v___x_3851_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___boxed), 16, 9);
lean_closure_set(v___x_3851_, 0, v_e_3831_);
lean_closure_set(v___x_3851_, 1, v_fn_3832_);
lean_closure_set(v___x_3851_, 2, v_fn_3833_);
lean_closure_set(v___x_3851_, 3, v_arg_3826_);
lean_closure_set(v___x_3851_, 4, v_arg_3834_);
lean_closure_set(v___x_3851_, 5, v_fst_3827_);
lean_closure_set(v___x_3851_, 6, v_r_3847_);
lean_closure_set(v___x_3851_, 7, lean_box(0));
lean_closure_set(v___x_3851_, 8, lean_box(0));
v___x_3852_ = lean_apply_2(v_inst_3835_, lean_box(0), v___x_3851_);
v___f_3853_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_3853_, 0, v_snd_3843_);
lean_closure_set(v___f_3853_, 1, v_toPure_3830_);
lean_inc(v_toBind_3836_);
v___x_3854_ = lean_apply_4(v_toBind_3836_, lean_box(0), lean_box(0), v___x_3852_, v___f_3853_);
v___x_3855_ = lean_apply_4(v_toBind_3836_, lean_box(0), lean_box(0), v___x_3854_, v___f_3850_);
return v___x_3855_;
}
else
{
lean_object* v___x_3856_; lean_object* v___x_3857_; 
lean_dec(v___x_3845_);
lean_dec_ref(v_fn_3833_);
lean_dec_ref(v_fn_3832_);
lean_dec_ref(v_e_3831_);
lean_dec(v_toPure_3830_);
lean_dec_ref(v_mk_3829_);
lean_dec_ref(v_fst_3827_);
lean_dec_ref(v_arg_3826_);
v___x_3856_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3837_, v_inst_3835_, v_inst_3838_, v_arg_3834_, v_fst_3842_, v___y_3839_, v_snd_3843_);
v___x_3857_ = lean_apply_4(v_toBind_3836_, lean_box(0), lean_box(0), v___x_3856_, v___f_3840_);
return v___x_3857_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__18___boxed(lean_object* v_arg_3858_, lean_object* v_fst_3859_, lean_object* v_lit_x3f_3860_, lean_object* v_mk_3861_, lean_object* v_toPure_3862_, lean_object* v_e_3863_, lean_object* v_fn_3864_, lean_object* v_fn_3865_, lean_object* v_arg_3866_, lean_object* v_inst_3867_, lean_object* v_toBind_3868_, lean_object* v_inst_3869_, lean_object* v_inst_3870_, lean_object* v___y_3871_, lean_object* v___f_3872_, lean_object* v_____x_3873_){
_start:
{
lean_object* v_res_3874_; 
v_res_3874_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__18(v_arg_3858_, v_fst_3859_, v_lit_x3f_3860_, v_mk_3861_, v_toPure_3862_, v_e_3863_, v_fn_3864_, v_fn_3865_, v_arg_3866_, v_inst_3867_, v_toBind_3868_, v_inst_3869_, v_inst_3870_, v___y_3871_, v___f_3872_, v_____x_3873_);
lean_dec_ref(v___y_3871_);
return v_res_3874_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__23(lean_object* v_fst_3875_, lean_object* v___f_3876_, lean_object* v_a_3877_, lean_object* v_toBind_3878_, lean_object* v___f_3879_, lean_object* v_toPure_3880_, lean_object* v_____x_3881_){
_start:
{
lean_object* v_fst_3882_; lean_object* v_snd_3883_; lean_object* v___x_3885_; uint8_t v_isShared_3886_; uint8_t v_isSharedCheck_3898_; 
v_fst_3882_ = lean_ctor_get(v_____x_3881_, 0);
v_snd_3883_ = lean_ctor_get(v_____x_3881_, 1);
v_isSharedCheck_3898_ = !lean_is_exclusive(v_____x_3881_);
if (v_isSharedCheck_3898_ == 0)
{
v___x_3885_ = v_____x_3881_;
v_isShared_3886_ = v_isSharedCheck_3898_;
goto v_resetjp_3884_;
}
else
{
lean_inc(v_snd_3883_);
lean_inc(v_fst_3882_);
lean_dec(v_____x_3881_);
v___x_3885_ = lean_box(0);
v_isShared_3886_ = v_isSharedCheck_3898_;
goto v_resetjp_3884_;
}
v_resetjp_3884_:
{
lean_object* v_zeroFn_3887_; size_t v___x_3888_; size_t v___x_3889_; uint8_t v___x_3890_; 
v_zeroFn_3887_ = lean_ctor_get(v_fst_3875_, 7);
v___x_3888_ = lean_ptr_addr(v_zeroFn_3887_);
v___x_3889_ = lean_ptr_addr(v_fst_3882_);
lean_dec(v_fst_3882_);
v___x_3890_ = lean_usize_dec_eq(v___x_3888_, v___x_3889_);
if (v___x_3890_ == 0)
{
lean_object* v___x_3891_; lean_object* v___x_3892_; 
lean_del_object(v___x_3885_);
lean_dec(v_toPure_3880_);
lean_inc_ref(v_a_3877_);
v___x_3891_ = lean_apply_2(v___f_3876_, v_a_3877_, v_snd_3883_);
v___x_3892_ = lean_apply_4(v_toBind_3878_, lean_box(0), lean_box(0), v___x_3891_, v___f_3879_);
return v___x_3892_;
}
else
{
lean_object* v___x_3893_; lean_object* v___x_3895_; 
lean_dec(v___f_3879_);
lean_dec(v_toBind_3878_);
lean_dec(v___f_3876_);
v___x_3893_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__1));
if (v_isShared_3886_ == 0)
{
lean_ctor_set(v___x_3885_, 0, v___x_3893_);
v___x_3895_ = v___x_3885_;
goto v_reusejp_3894_;
}
else
{
lean_object* v_reuseFailAlloc_3897_; 
v_reuseFailAlloc_3897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3897_, 0, v___x_3893_);
lean_ctor_set(v_reuseFailAlloc_3897_, 1, v_snd_3883_);
v___x_3895_ = v_reuseFailAlloc_3897_;
goto v_reusejp_3894_;
}
v_reusejp_3894_:
{
lean_object* v___x_3896_; 
v___x_3896_ = lean_apply_2(v_toPure_3880_, lean_box(0), v___x_3895_);
return v___x_3896_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__23___boxed(lean_object* v_fst_3899_, lean_object* v___f_3900_, lean_object* v_a_3901_, lean_object* v_toBind_3902_, lean_object* v___f_3903_, lean_object* v_toPure_3904_, lean_object* v_____x_3905_){
_start:
{
lean_object* v_res_3906_; 
v_res_3906_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__23(v_fst_3899_, v___f_3900_, v_a_3901_, v_toBind_3902_, v___f_3903_, v_toPure_3904_, v_____x_3905_);
lean_dec_ref(v_a_3901_);
lean_dec_ref(v_fst_3899_);
return v_res_3906_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__7(lean_object* v_k_3907_, lean_object* v_a_3908_){
_start:
{
lean_object* v___x_3909_; 
v___x_3909_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_3909_, 0, v_k_3907_);
lean_ctor_set(v___x_3909_, 1, v_a_3908_);
return v___x_3909_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__2(lean_object* v___f_3910_, lean_object* v_a_3911_, lean_object* v_____x_3912_){
_start:
{
lean_object* v_fst_3913_; lean_object* v_snd_3914_; lean_object* v___x_3915_; 
v_fst_3913_ = lean_ctor_get(v_____x_3912_, 0);
lean_inc(v_fst_3913_);
v_snd_3914_ = lean_ctor_get(v_____x_3912_, 1);
lean_inc(v_snd_3914_);
lean_dec_ref(v_____x_3912_);
lean_inc_ref(v_a_3911_);
v___x_3915_ = lean_apply_3(v___f_3910_, v_fst_3913_, v_a_3911_, v_snd_3914_);
return v___x_3915_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__2___boxed(lean_object* v___f_3916_, lean_object* v_a_3917_, lean_object* v_____x_3918_){
_start:
{
lean_object* v_res_3919_; 
v_res_3919_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__2(v___f_3916_, v_a_3917_, v_____x_3918_);
lean_dec_ref(v_a_3917_);
return v_res_3919_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__6(lean_object* v_k_3920_){
_start:
{
lean_object* v___x_3921_; 
v___x_3921_ = l_Lean_Meta_Sym_getNatValue_x3f(v_k_3920_);
if (lean_obj_tag(v___x_3921_) == 0)
{
lean_object* v___x_3922_; 
v___x_3922_ = lean_box(0);
return v___x_3922_;
}
else
{
lean_object* v_val_3923_; lean_object* v___x_3925_; uint8_t v_isShared_3926_; uint8_t v_isSharedCheck_3931_; 
v_val_3923_ = lean_ctor_get(v___x_3921_, 0);
v_isSharedCheck_3931_ = !lean_is_exclusive(v___x_3921_);
if (v_isSharedCheck_3931_ == 0)
{
v___x_3925_ = v___x_3921_;
v_isShared_3926_ = v_isSharedCheck_3931_;
goto v_resetjp_3924_;
}
else
{
lean_inc(v_val_3923_);
lean_dec(v___x_3921_);
v___x_3925_ = lean_box(0);
v_isShared_3926_ = v_isSharedCheck_3931_;
goto v_resetjp_3924_;
}
v_resetjp_3924_:
{
lean_object* v___x_3927_; lean_object* v___x_3929_; 
v___x_3927_ = lean_nat_to_int(v_val_3923_);
if (v_isShared_3926_ == 0)
{
lean_ctor_set(v___x_3925_, 0, v___x_3927_);
v___x_3929_ = v___x_3925_;
goto v_reusejp_3928_;
}
else
{
lean_object* v_reuseFailAlloc_3930_; 
v_reuseFailAlloc_3930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3930_, 0, v___x_3927_);
v___x_3929_ = v_reuseFailAlloc_3930_;
goto v_reusejp_3928_;
}
v_reusejp_3928_:
{
return v___x_3929_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__6___boxed(lean_object* v_k_3932_){
_start:
{
lean_object* v_res_3933_; 
v_res_3933_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__6(v_k_3932_);
lean_dec_ref(v_k_3932_);
return v_res_3933_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__1(lean_object* v_e_3934_, lean_object* v_inst_3935_, lean_object* v_inst_3936_, lean_object* v_inst_3937_, lean_object* v_simpAtom_3938_, lean_object* v_toBind_3939_, lean_object* v_r_3940_, lean_object* v___y_3941_, lean_object* v___y_3942_){
_start:
{
lean_object* v___x_3943_; size_t v___x_3944_; size_t v___x_3945_; uint8_t v___x_3946_; 
v___x_3943_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_e_3934_, v_r_3940_);
v___x_3944_ = lean_ptr_addr(v___x_3943_);
v___x_3945_ = lean_ptr_addr(v_e_3934_);
v___x_3946_ = lean_usize_dec_eq(v___x_3944_, v___x_3945_);
if (v___x_3946_ == 0)
{
uint8_t v___x_3947_; 
v___x_3947_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted(v___x_3943_);
if (v___x_3947_ == 0)
{
lean_object* v___x_3948_; 
lean_dec(v_toBind_3939_);
lean_dec(v_simpAtom_3938_);
lean_dec(v_inst_3937_);
lean_dec(v_inst_3936_);
lean_dec_ref(v_e_3934_);
v___x_3948_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_3935_, v___x_3943_, v_r_3940_, v___x_3947_, v___y_3942_);
return v___x_3948_;
}
else
{
lean_object* v___f_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; 
lean_inc_ref(v___x_3943_);
lean_inc(v_inst_3936_);
lean_inc_ref(v_inst_3935_);
v___f_3949_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__0), 6, 5);
lean_closure_set(v___f_3949_, 0, v_inst_3935_);
lean_closure_set(v___f_3949_, 1, v_inst_3936_);
lean_closure_set(v___f_3949_, 2, v_e_3934_);
lean_closure_set(v___f_3949_, 3, v___x_3943_);
lean_closure_set(v___f_3949_, 4, v_r_3940_);
v___x_3950_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_3935_, v_inst_3936_, v_inst_3937_, v_simpAtom_3938_, v___x_3943_, v___y_3941_, v___y_3942_);
v___x_3951_ = lean_apply_4(v_toBind_3939_, lean_box(0), lean_box(0), v___x_3950_, v___f_3949_);
return v___x_3951_;
}
}
else
{
uint8_t v___x_3952_; lean_object* v___x_3953_; 
lean_dec(v_toBind_3939_);
lean_dec(v_simpAtom_3938_);
lean_dec(v_inst_3937_);
lean_dec(v_inst_3936_);
lean_dec_ref(v_e_3934_);
v___x_3952_ = 0;
v___x_3953_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_3935_, v___x_3943_, v_r_3940_, v___x_3952_, v___y_3942_);
return v___x_3953_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__1___boxed(lean_object* v_e_3954_, lean_object* v_inst_3955_, lean_object* v_inst_3956_, lean_object* v_inst_3957_, lean_object* v_simpAtom_3958_, lean_object* v_toBind_3959_, lean_object* v_r_3960_, lean_object* v___y_3961_, lean_object* v___y_3962_){
_start:
{
lean_object* v_res_3963_; 
v_res_3963_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__1(v_e_3954_, v_inst_3955_, v_inst_3956_, v_inst_3957_, v_simpAtom_3958_, v_toBind_3959_, v_r_3960_, v___y_3961_, v___y_3962_);
lean_dec_ref(v___y_3961_);
return v_res_3963_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___closed__0(void){
_start:
{
lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; lean_object* v___x_3979_; lean_object* v___x_3980_; 
v___x_3975_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__2));
v___x_3976_ = lean_unsigned_to_nat(11u);
v___x_3977_ = lean_unsigned_to_nat(301u);
v___x_3978_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__1));
v___x_3979_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__0));
v___x_3980_ = l_mkPanicMessageWithDecl(v___x_3979_, v___x_3978_, v___x_3977_, v___x_3976_, v___x_3975_);
return v___x_3980_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__19(lean_object* v___f_3981_, lean_object* v_fn_3982_, lean_object* v_fn_3983_, lean_object* v_arg_3984_, lean_object* v_arg_3985_, lean_object* v___y_3986_, lean_object* v_lit_x3f_3987_, lean_object* v_mk_3988_, lean_object* v_toPure_3989_, lean_object* v_e_3990_, lean_object* v_inst_3991_, lean_object* v_toBind_3992_, lean_object* v_inst_3993_, lean_object* v_inst_3994_, lean_object* v_simpAtom_3995_, lean_object* v_____x_3996_){
_start:
{
lean_object* v_fst_3997_; lean_object* v_snd_3998_; lean_object* v___f_3999_; lean_object* v___f_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; 
v_fst_3997_ = lean_ctor_get(v_____x_3996_, 0);
lean_inc_n(v_fst_3997_, 2);
v_snd_3998_ = lean_ctor_get(v_____x_3996_, 1);
lean_inc(v_snd_3998_);
lean_dec_ref(v_____x_3996_);
lean_inc_ref_n(v___y_3986_, 2);
lean_inc_ref_n(v_arg_3985_, 2);
lean_inc_ref(v_arg_3984_);
lean_inc_ref(v_fn_3983_);
lean_inc_ref(v_fn_3982_);
v___f_3999_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15___boxed), 8, 7);
lean_closure_set(v___f_3999_, 0, v___f_3981_);
lean_closure_set(v___f_3999_, 1, v_fn_3982_);
lean_closure_set(v___f_3999_, 2, v_fn_3983_);
lean_closure_set(v___f_3999_, 3, v_arg_3984_);
lean_closure_set(v___f_3999_, 4, v_arg_3985_);
lean_closure_set(v___f_3999_, 5, v_fst_3997_);
lean_closure_set(v___f_3999_, 6, v___y_3986_);
lean_inc(v_inst_3994_);
lean_inc_ref(v_inst_3993_);
lean_inc(v_toBind_3992_);
lean_inc(v_inst_3991_);
v___f_4000_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__18___boxed), 16, 15);
lean_closure_set(v___f_4000_, 0, v_arg_3984_);
lean_closure_set(v___f_4000_, 1, v_fst_3997_);
lean_closure_set(v___f_4000_, 2, v_lit_x3f_3987_);
lean_closure_set(v___f_4000_, 3, v_mk_3988_);
lean_closure_set(v___f_4000_, 4, v_toPure_3989_);
lean_closure_set(v___f_4000_, 5, v_e_3990_);
lean_closure_set(v___f_4000_, 6, v_fn_3982_);
lean_closure_set(v___f_4000_, 7, v_fn_3983_);
lean_closure_set(v___f_4000_, 8, v_arg_3985_);
lean_closure_set(v___f_4000_, 9, v_inst_3991_);
lean_closure_set(v___f_4000_, 10, v_toBind_3992_);
lean_closure_set(v___f_4000_, 11, v_inst_3993_);
lean_closure_set(v___f_4000_, 12, v_inst_3994_);
lean_closure_set(v___f_4000_, 13, v___y_3986_);
lean_closure_set(v___f_4000_, 14, v___f_3999_);
v___x_4001_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_3993_, v_inst_3991_, v_inst_3994_, v_simpAtom_3995_, v_arg_3985_, v___y_3986_, v_snd_3998_);
v___x_4002_ = lean_apply_4(v_toBind_3992_, lean_box(0), lean_box(0), v___x_4001_, v___f_4000_);
return v___x_4002_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__19___boxed(lean_object* v___f_4003_, lean_object* v_fn_4004_, lean_object* v_fn_4005_, lean_object* v_arg_4006_, lean_object* v_arg_4007_, lean_object* v___y_4008_, lean_object* v_lit_x3f_4009_, lean_object* v_mk_4010_, lean_object* v_toPure_4011_, lean_object* v_e_4012_, lean_object* v_inst_4013_, lean_object* v_toBind_4014_, lean_object* v_inst_4015_, lean_object* v_inst_4016_, lean_object* v_simpAtom_4017_, lean_object* v_____x_4018_){
_start:
{
lean_object* v_res_4019_; 
v_res_4019_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__19(v___f_4003_, v_fn_4004_, v_fn_4005_, v_arg_4006_, v_arg_4007_, v___y_4008_, v_lit_x3f_4009_, v_mk_4010_, v_toPure_4011_, v_e_4012_, v_inst_4013_, v_toBind_4014_, v_inst_4015_, v_inst_4016_, v_simpAtom_4017_, v_____x_4018_);
lean_dec_ref(v___y_4008_);
return v_res_4019_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__21(lean_object* v_e_4020_, lean_object* v_inst_4021_, lean_object* v_inst_4022_, lean_object* v_inst_4023_, lean_object* v_simpAtom_4024_, lean_object* v___y_4025_, lean_object* v_toBind_4026_, uint8_t v_fst_4027_, lean_object* v_____x_4028_){
_start:
{
lean_object* v_fst_4029_; lean_object* v_snd_4030_; lean_object* v___x_4031_; size_t v___x_4032_; size_t v___x_4033_; uint8_t v___x_4034_; 
v_fst_4029_ = lean_ctor_get(v_____x_4028_, 0);
lean_inc(v_fst_4029_);
v_snd_4030_ = lean_ctor_get(v_____x_4028_, 1);
lean_inc(v_snd_4030_);
lean_dec_ref(v_____x_4028_);
v___x_4031_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_e_4020_, v_fst_4029_);
v___x_4032_ = lean_ptr_addr(v___x_4031_);
v___x_4033_ = lean_ptr_addr(v_e_4020_);
v___x_4034_ = lean_usize_dec_eq(v___x_4032_, v___x_4033_);
if (v___x_4034_ == 0)
{
uint8_t v___x_4035_; 
v___x_4035_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted(v___x_4031_);
if (v___x_4035_ == 0)
{
lean_object* v___x_4036_; 
lean_dec(v_toBind_4026_);
lean_dec(v_simpAtom_4024_);
lean_dec(v_inst_4023_);
lean_dec(v_inst_4022_);
lean_dec_ref(v_e_4020_);
v___x_4036_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_4021_, v___x_4031_, v_fst_4029_, v___x_4035_, v_snd_4030_);
return v___x_4036_;
}
else
{
lean_object* v___f_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; 
lean_inc_ref(v___x_4031_);
lean_inc(v_inst_4022_);
lean_inc_ref(v_inst_4021_);
v___f_4037_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__20), 6, 5);
lean_closure_set(v___f_4037_, 0, v_inst_4021_);
lean_closure_set(v___f_4037_, 1, v_inst_4022_);
lean_closure_set(v___f_4037_, 2, v_e_4020_);
lean_closure_set(v___f_4037_, 3, v___x_4031_);
lean_closure_set(v___f_4037_, 4, v_fst_4029_);
v___x_4038_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4021_, v_inst_4022_, v_inst_4023_, v_simpAtom_4024_, v___x_4031_, v___y_4025_, v_snd_4030_);
v___x_4039_ = lean_apply_4(v_toBind_4026_, lean_box(0), lean_box(0), v___x_4038_, v___f_4037_);
return v___x_4039_;
}
}
else
{
lean_object* v___x_4040_; 
lean_dec(v_toBind_4026_);
lean_dec(v_simpAtom_4024_);
lean_dec(v_inst_4023_);
lean_dec(v_inst_4022_);
lean_dec_ref(v_e_4020_);
v___x_4040_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_4021_, v___x_4031_, v_fst_4029_, v_fst_4027_, v_snd_4030_);
return v___x_4040_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__21___boxed(lean_object* v_e_4041_, lean_object* v_inst_4042_, lean_object* v_inst_4043_, lean_object* v_inst_4044_, lean_object* v_simpAtom_4045_, lean_object* v___y_4046_, lean_object* v_toBind_4047_, lean_object* v_fst_4048_, lean_object* v_____x_4049_){
_start:
{
uint8_t v_fst_24784__boxed_4050_; lean_object* v_res_4051_; 
v_fst_24784__boxed_4050_ = lean_unbox(v_fst_4048_);
v_res_4051_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__21(v_e_4041_, v_inst_4042_, v_inst_4043_, v_inst_4044_, v_simpAtom_4045_, v___y_4046_, v_toBind_4047_, v_fst_24784__boxed_4050_, v_____x_4049_);
lean_dec_ref(v___y_4046_);
return v_res_4051_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__24(lean_object* v_e_4052_, lean_object* v_inst_4053_, lean_object* v_inst_4054_, lean_object* v_inst_4055_, lean_object* v_simpAtom_4056_, lean_object* v___y_4057_, lean_object* v_toBind_4058_, lean_object* v_toPure_4059_, lean_object* v___x_4060_, lean_object* v_arg_4061_, lean_object* v___f_4062_, lean_object* v_____x_4063_){
_start:
{
lean_object* v_fst_4064_; uint8_t v___x_4065_; 
v_fst_4064_ = lean_ctor_get(v_____x_4063_, 0);
v___x_4065_ = lean_unbox(v_fst_4064_);
if (v___x_4065_ == 0)
{
lean_object* v_snd_4066_; lean_object* v___f_4067_; lean_object* v___f_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; 
lean_inc(v_fst_4064_);
lean_dec(v___f_4062_);
lean_dec_ref(v_arg_4061_);
v_snd_4066_ = lean_ctor_get(v_____x_4063_, 1);
lean_inc(v_snd_4066_);
lean_dec_ref(v_____x_4063_);
lean_inc_n(v_toBind_4058_, 2);
lean_inc_ref(v___y_4057_);
v___f_4067_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__21___boxed), 9, 8);
lean_closure_set(v___f_4067_, 0, v_e_4052_);
lean_closure_set(v___f_4067_, 1, v_inst_4053_);
lean_closure_set(v___f_4067_, 2, v_inst_4054_);
lean_closure_set(v___f_4067_, 3, v_inst_4055_);
lean_closure_set(v___f_4067_, 4, v_simpAtom_4056_);
lean_closure_set(v___f_4067_, 5, v___y_4057_);
lean_closure_set(v___f_4067_, 6, v_toBind_4058_);
lean_closure_set(v___f_4067_, 7, v_fst_4064_);
v___f_4068_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_4068_, 0, v_snd_4066_);
lean_closure_set(v___f_4068_, 1, v_toPure_4059_);
v___x_4069_ = lean_apply_4(v_toBind_4058_, lean_box(0), lean_box(0), v___x_4060_, v___f_4068_);
v___x_4070_ = lean_apply_4(v_toBind_4058_, lean_box(0), lean_box(0), v___x_4069_, v___f_4067_);
return v___x_4070_;
}
else
{
lean_object* v_snd_4071_; lean_object* v___x_4072_; lean_object* v___f_4073_; lean_object* v___x_4074_; lean_object* v___x_4075_; 
lean_dec(v___x_4060_);
lean_dec(v_inst_4055_);
lean_dec(v_inst_4054_);
lean_dec_ref(v_inst_4053_);
lean_dec_ref(v_e_4052_);
v_snd_4071_ = lean_ctor_get(v_____x_4063_, 1);
lean_inc(v_snd_4071_);
lean_dec_ref(v_____x_4063_);
v___x_4072_ = lean_apply_1(v_simpAtom_4056_, v_arg_4061_);
v___f_4073_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_4073_, 0, v_snd_4071_);
lean_closure_set(v___f_4073_, 1, v_toPure_4059_);
lean_inc(v_toBind_4058_);
v___x_4074_ = lean_apply_4(v_toBind_4058_, lean_box(0), lean_box(0), v___x_4072_, v___f_4073_);
v___x_4075_ = lean_apply_4(v_toBind_4058_, lean_box(0), lean_box(0), v___x_4074_, v___f_4062_);
return v___x_4075_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__24___boxed(lean_object* v_e_4076_, lean_object* v_inst_4077_, lean_object* v_inst_4078_, lean_object* v_inst_4079_, lean_object* v_simpAtom_4080_, lean_object* v___y_4081_, lean_object* v_toBind_4082_, lean_object* v_toPure_4083_, lean_object* v___x_4084_, lean_object* v_arg_4085_, lean_object* v___f_4086_, lean_object* v_____x_4087_){
_start:
{
lean_object* v_res_4088_; 
v_res_4088_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__24(v_e_4076_, v_inst_4077_, v_inst_4078_, v_inst_4079_, v_simpAtom_4080_, v___y_4081_, v_toBind_4082_, v_toPure_4083_, v___x_4084_, v_arg_4085_, v___f_4086_, v_____x_4087_);
lean_dec_ref(v___y_4081_);
return v_res_4088_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22(lean_object* v___f_4089_, lean_object* v_e_4090_, lean_object* v___f_4091_, lean_object* v_toPure_4092_, lean_object* v_inst_4093_, lean_object* v_toBind_4094_, lean_object* v_inst_4095_, lean_object* v_inst_4096_, lean_object* v_simpAtom_4097_, lean_object* v___x_4098_, lean_object* v_fn_4099_, lean_object* v_lit_x3f_4100_, lean_object* v_mk_4101_, lean_object* v___y_4102_, lean_object* v___y_4103_){
_start:
{
if (lean_obj_tag(v_e_4090_) == 5)
{
lean_object* v_fn_4108_; 
v_fn_4108_ = lean_ctor_get(v_e_4090_, 0);
if (lean_obj_tag(v_fn_4108_) == 5)
{
lean_object* v_arg_4109_; lean_object* v_fn_4110_; lean_object* v_arg_4111_; lean_object* v___f_4112_; lean_object* v___f_4113_; lean_object* v___x_4114_; lean_object* v___x_4115_; 
v_arg_4109_ = lean_ctor_get(v_e_4090_, 1);
v_fn_4110_ = lean_ctor_get(v_fn_4108_, 0);
lean_inc_ref_n(v_fn_4110_, 2);
v_arg_4111_ = lean_ctor_get(v_fn_4108_, 1);
lean_inc_ref_n(v_arg_4111_, 2);
lean_inc(v_simpAtom_4097_);
lean_inc(v_inst_4096_);
lean_inc_ref_n(v_inst_4095_, 2);
lean_inc_n(v_toBind_4094_, 2);
lean_inc_n(v_inst_4093_, 2);
lean_inc_ref(v_e_4090_);
lean_inc(v_toPure_4092_);
lean_inc_ref_n(v___y_4102_, 2);
lean_inc_ref(v_arg_4109_);
lean_inc_ref(v_fn_4108_);
v___f_4112_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__19___boxed), 16, 15);
lean_closure_set(v___f_4112_, 0, v___f_4091_);
lean_closure_set(v___f_4112_, 1, v_fn_4108_);
lean_closure_set(v___f_4112_, 2, v_fn_4110_);
lean_closure_set(v___f_4112_, 3, v_arg_4111_);
lean_closure_set(v___f_4112_, 4, v_arg_4109_);
lean_closure_set(v___f_4112_, 5, v___y_4102_);
lean_closure_set(v___f_4112_, 6, v_lit_x3f_4100_);
lean_closure_set(v___f_4112_, 7, v_mk_4101_);
lean_closure_set(v___f_4112_, 8, v_toPure_4092_);
lean_closure_set(v___f_4112_, 9, v_e_4090_);
lean_closure_set(v___f_4112_, 10, v_inst_4093_);
lean_closure_set(v___f_4112_, 11, v_toBind_4094_);
lean_closure_set(v___f_4112_, 12, v_inst_4095_);
lean_closure_set(v___f_4112_, 13, v_inst_4096_);
lean_closure_set(v___f_4112_, 14, v_simpAtom_4097_);
v___f_4113_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__24___boxed), 12, 11);
lean_closure_set(v___f_4113_, 0, v_e_4090_);
lean_closure_set(v___f_4113_, 1, v_inst_4095_);
lean_closure_set(v___f_4113_, 2, v_inst_4093_);
lean_closure_set(v___f_4113_, 3, v_inst_4096_);
lean_closure_set(v___f_4113_, 4, v_simpAtom_4097_);
lean_closure_set(v___f_4113_, 5, v___y_4102_);
lean_closure_set(v___f_4113_, 6, v_toBind_4094_);
lean_closure_set(v___f_4113_, 7, v_toPure_4092_);
lean_closure_set(v___f_4113_, 8, v___x_4098_);
lean_closure_set(v___f_4113_, 9, v_arg_4111_);
lean_closure_set(v___f_4113_, 10, v___f_4112_);
v___x_4114_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(v_inst_4095_, v_inst_4093_, v_fn_4099_, v_fn_4110_, v___y_4103_);
v___x_4115_ = lean_apply_4(v_toBind_4094_, lean_box(0), lean_box(0), v___x_4114_, v___f_4113_);
return v___x_4115_;
}
else
{
lean_dec_ref_known(v_e_4090_, 2);
lean_dec_ref(v_mk_4101_);
lean_dec_ref(v_lit_x3f_4100_);
lean_dec_ref(v_fn_4099_);
lean_dec(v___x_4098_);
lean_dec(v_simpAtom_4097_);
lean_dec(v_inst_4096_);
lean_dec_ref(v_inst_4095_);
lean_dec(v_toBind_4094_);
lean_dec(v_inst_4093_);
lean_dec(v_toPure_4092_);
lean_dec(v___f_4091_);
goto v___jp_4104_;
}
}
else
{
lean_dec_ref(v_mk_4101_);
lean_dec_ref(v_lit_x3f_4100_);
lean_dec_ref(v_fn_4099_);
lean_dec(v___x_4098_);
lean_dec(v_simpAtom_4097_);
lean_dec(v_inst_4096_);
lean_dec_ref(v_inst_4095_);
lean_dec(v_toBind_4094_);
lean_dec(v_inst_4093_);
lean_dec(v_toPure_4092_);
lean_dec(v___f_4091_);
lean_dec_ref(v_e_4090_);
goto v___jp_4104_;
}
v___jp_4104_:
{
lean_object* v___x_4105_; lean_object* v___x_23038__overap_4106_; lean_object* v___x_4107_; 
v___x_4105_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___closed__0);
v___x_23038__overap_4106_ = l_panic___redArg(v___f_4089_, v___x_4105_);
lean_inc_ref(v___y_4102_);
v___x_4107_ = lean_apply_2(v___x_23038__overap_4106_, v___y_4102_, v___y_4103_);
return v___x_4107_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___boxed(lean_object* v___f_4116_, lean_object* v_e_4117_, lean_object* v___f_4118_, lean_object* v_toPure_4119_, lean_object* v_inst_4120_, lean_object* v_toBind_4121_, lean_object* v_inst_4122_, lean_object* v_inst_4123_, lean_object* v_simpAtom_4124_, lean_object* v___x_4125_, lean_object* v_fn_4126_, lean_object* v_lit_x3f_4127_, lean_object* v_mk_4128_, lean_object* v___y_4129_, lean_object* v___y_4130_){
_start:
{
lean_object* v_res_4131_; 
v_res_4131_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22(v___f_4116_, v_e_4117_, v___f_4118_, v_toPure_4119_, v_inst_4120_, v_toBind_4121_, v_inst_4122_, v_inst_4123_, v_simpAtom_4124_, v___x_4125_, v_fn_4126_, v_lit_x3f_4127_, v_mk_4128_, v___y_4129_, v___y_4130_);
lean_dec_ref(v___y_4129_);
lean_dec(v___f_4116_);
return v_res_4131_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__1(void){
_start:
{
lean_object* v___x_4133_; lean_object* v___x_4134_; 
v___x_4133_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__0));
v___x_4134_ = l_Lean_stringToMessageData(v___x_4133_);
return v___x_4134_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__3(void){
_start:
{
lean_object* v___x_4135_; lean_object* v___x_4136_; lean_object* v___x_4137_; lean_object* v___x_4138_; lean_object* v___x_4139_; lean_object* v___x_4140_; 
v___x_4135_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__2));
v___x_4136_ = lean_unsigned_to_nat(11u);
v___x_4137_ = lean_unsigned_to_nat(290u);
v___x_4138_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__1));
v___x_4139_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__0));
v___x_4140_ = l_mkPanicMessageWithDecl(v___x_4139_, v___x_4138_, v___x_4137_, v___x_4136_, v___x_4135_);
return v___x_4140_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__33___boxed(lean_object** _args){
lean_object* v___f_4141_ = _args[0];
lean_object* v_fn_4142_ = _args[1];
lean_object* v_fn_4143_ = _args[2];
lean_object* v_arg_4144_ = _args[3];
lean_object* v_arg_4145_ = _args[4];
lean_object* v___y_4146_ = _args[5];
lean_object* v_inst_4147_ = _args[6];
lean_object* v_inst_4148_ = _args[7];
lean_object* v_inst_4149_ = _args[8];
lean_object* v_toBind_4150_ = _args[9];
lean_object* v_toPure_4151_ = _args[10];
lean_object* v___x_4152_ = _args[11];
lean_object* v_mk_4153_ = _args[12];
lean_object* v_op_4154_ = _args[13];
lean_object* v_e_4155_ = _args[14];
lean_object* v_fn_4156_ = _args[15];
lean_object* v_simpAtom_4157_ = _args[16];
lean_object* v_____x_4158_ = _args[17];
_start:
{
lean_object* v_res_4159_; 
v_res_4159_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__33(v___f_4141_, v_fn_4142_, v_fn_4143_, v_arg_4144_, v_arg_4145_, v___y_4146_, v_inst_4147_, v_inst_4148_, v_inst_4149_, v_toBind_4150_, v_toPure_4151_, v___x_4152_, v_mk_4153_, v_op_4154_, v_e_4155_, v_fn_4156_, v_simpAtom_4157_, v_____x_4158_);
lean_dec_ref(v___y_4146_);
return v_res_4159_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34(lean_object* v___f_4160_, lean_object* v_e_4161_, lean_object* v___f_4162_, lean_object* v_inst_4163_, lean_object* v_inst_4164_, lean_object* v_inst_4165_, lean_object* v_toBind_4166_, lean_object* v_toPure_4167_, lean_object* v___x_4168_, lean_object* v_simpAtom_4169_, lean_object* v_fn_4170_, lean_object* v_mk_4171_, lean_object* v_op_4172_, lean_object* v___y_4173_, lean_object* v___y_4174_){
_start:
{
if (lean_obj_tag(v_e_4161_) == 5)
{
lean_object* v_fn_4179_; 
v_fn_4179_ = lean_ctor_get(v_e_4161_, 0);
lean_inc_ref(v_fn_4179_);
if (lean_obj_tag(v_fn_4179_) == 5)
{
lean_object* v_arg_4180_; lean_object* v_fn_4181_; lean_object* v_arg_4182_; lean_object* v___f_4183_; lean_object* v___x_4184_; lean_object* v___x_4185_; 
v_arg_4180_ = lean_ctor_get(v_e_4161_, 1);
lean_inc_ref(v_arg_4180_);
v_fn_4181_ = lean_ctor_get(v_fn_4179_, 0);
lean_inc_ref(v_fn_4181_);
v_arg_4182_ = lean_ctor_get(v_fn_4179_, 1);
lean_inc_ref_n(v_arg_4182_, 2);
lean_inc(v_simpAtom_4169_);
lean_inc(v_toBind_4166_);
lean_inc(v_inst_4165_);
lean_inc(v_inst_4164_);
lean_inc_ref(v_inst_4163_);
lean_inc_ref(v___y_4173_);
v___f_4183_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__33___boxed), 18, 17);
lean_closure_set(v___f_4183_, 0, v___f_4162_);
lean_closure_set(v___f_4183_, 1, v_fn_4179_);
lean_closure_set(v___f_4183_, 2, v_fn_4181_);
lean_closure_set(v___f_4183_, 3, v_arg_4182_);
lean_closure_set(v___f_4183_, 4, v_arg_4180_);
lean_closure_set(v___f_4183_, 5, v___y_4173_);
lean_closure_set(v___f_4183_, 6, v_inst_4163_);
lean_closure_set(v___f_4183_, 7, v_inst_4164_);
lean_closure_set(v___f_4183_, 8, v_inst_4165_);
lean_closure_set(v___f_4183_, 9, v_toBind_4166_);
lean_closure_set(v___f_4183_, 10, v_toPure_4167_);
lean_closure_set(v___f_4183_, 11, v___x_4168_);
lean_closure_set(v___f_4183_, 12, v_mk_4171_);
lean_closure_set(v___f_4183_, 13, v_op_4172_);
lean_closure_set(v___f_4183_, 14, v_e_4161_);
lean_closure_set(v___f_4183_, 15, v_fn_4170_);
lean_closure_set(v___f_4183_, 16, v_simpAtom_4169_);
v___x_4184_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4163_, v_inst_4164_, v_inst_4165_, v_simpAtom_4169_, v_arg_4182_, v___y_4173_, v___y_4174_);
v___x_4185_ = lean_apply_4(v_toBind_4166_, lean_box(0), lean_box(0), v___x_4184_, v___f_4183_);
return v___x_4185_;
}
else
{
lean_dec_ref(v_fn_4179_);
lean_dec_ref_known(v_e_4161_, 2);
lean_dec_ref(v_op_4172_);
lean_dec_ref(v_mk_4171_);
lean_dec_ref(v_fn_4170_);
lean_dec(v_simpAtom_4169_);
lean_dec(v___x_4168_);
lean_dec(v_toPure_4167_);
lean_dec(v_toBind_4166_);
lean_dec(v_inst_4165_);
lean_dec(v_inst_4164_);
lean_dec_ref(v_inst_4163_);
lean_dec(v___f_4162_);
goto v___jp_4175_;
}
}
else
{
lean_dec_ref(v_op_4172_);
lean_dec_ref(v_mk_4171_);
lean_dec_ref(v_fn_4170_);
lean_dec(v_simpAtom_4169_);
lean_dec(v___x_4168_);
lean_dec(v_toPure_4167_);
lean_dec(v_toBind_4166_);
lean_dec(v_inst_4165_);
lean_dec(v_inst_4164_);
lean_dec_ref(v_inst_4163_);
lean_dec(v___f_4162_);
lean_dec_ref(v_e_4161_);
goto v___jp_4175_;
}
v___jp_4175_:
{
lean_object* v___x_4176_; lean_object* v___x_23255__overap_4177_; lean_object* v___x_4178_; 
v___x_4176_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__3);
v___x_23255__overap_4177_ = l_panic___redArg(v___f_4160_, v___x_4176_);
lean_inc_ref(v___y_4173_);
v___x_4178_ = lean_apply_2(v___x_23255__overap_4177_, v___y_4173_, v___y_4174_);
return v___x_4178_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___boxed(lean_object* v___f_4186_, lean_object* v_e_4187_, lean_object* v___f_4188_, lean_object* v_inst_4189_, lean_object* v_inst_4190_, lean_object* v_inst_4191_, lean_object* v_toBind_4192_, lean_object* v_toPure_4193_, lean_object* v___x_4194_, lean_object* v_simpAtom_4195_, lean_object* v_fn_4196_, lean_object* v_mk_4197_, lean_object* v_op_4198_, lean_object* v___y_4199_, lean_object* v___y_4200_){
_start:
{
lean_object* v_res_4201_; 
v_res_4201_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34(v___f_4186_, v_e_4187_, v___f_4188_, v_inst_4189_, v_inst_4190_, v_inst_4191_, v_toBind_4192_, v_toPure_4193_, v___x_4194_, v_simpAtom_4195_, v_fn_4196_, v_mk_4197_, v_op_4198_, v___y_4199_, v___y_4200_);
lean_dec_ref(v___y_4199_);
lean_dec(v___f_4186_);
return v_res_4201_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___closed__0(void){
_start:
{
lean_object* v___x_4202_; lean_object* v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; lean_object* v___x_4206_; lean_object* v___x_4207_; 
v___x_4202_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__2));
v___x_4203_ = lean_unsigned_to_nat(11u);
v___x_4204_ = lean_unsigned_to_nat(322u);
v___x_4205_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__1));
v___x_4206_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__0));
v___x_4207_ = l_mkPanicMessageWithDecl(v___x_4206_, v___x_4205_, v___x_4204_, v___x_4203_, v___x_4202_);
return v___x_4207_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45(lean_object* v___f_4208_, lean_object* v___f_4209_, lean_object* v_toBind_4210_, lean_object* v_a_4211_, lean_object* v___f_4212_, lean_object* v_fst_4213_, lean_object* v___f_4214_, lean_object* v___f_4215_, lean_object* v___f_4216_, lean_object* v___f_4217_, lean_object* v___f_4218_, lean_object* v___f_4219_, lean_object* v___f_4220_, lean_object* v___f_4221_, lean_object* v___f_4222_, lean_object* v___f_4223_, lean_object* v___f_4224_, lean_object* v___f_4225_, lean_object* v___f_4226_, lean_object* v___f_4227_, lean_object* v_e_4228_, lean_object* v_inst_4229_, lean_object* v_inst_4230_, lean_object* v_toPure_4231_, lean_object* v_inst_4232_, lean_object* v___x_4233_, lean_object* v_simpAtom_4234_, lean_object* v___f_4235_, lean_object* v___f_4236_, lean_object* v___f_4237_, lean_object* v___f_4238_, lean_object* v_____x_4239_){
_start:
{
lean_object* v_fst_4240_; lean_object* v_snd_4241_; lean_object* v___y_4243_; lean_object* v___x_4247_; uint8_t v___x_4248_; 
v_fst_4240_ = lean_ctor_get(v_____x_4239_, 0);
lean_inc(v_fst_4240_);
v_snd_4241_ = lean_ctor_get(v_____x_4239_, 1);
lean_inc(v_snd_4241_);
lean_dec_ref(v_____x_4239_);
v___x_4247_ = l_Lean_Expr_cleanupAnnotations(v_fst_4240_);
lean_dec(v_fst_4240_);
v___x_4248_ = l_Lean_Expr_isApp(v___x_4247_);
if (v___x_4248_ == 0)
{
lean_dec_ref(v___x_4247_);
lean_dec(v___f_4238_);
lean_dec(v___f_4237_);
lean_dec(v___f_4236_);
lean_dec(v_simpAtom_4234_);
lean_dec(v___x_4233_);
lean_dec(v_inst_4232_);
lean_dec(v_toPure_4231_);
lean_dec(v_inst_4230_);
lean_dec_ref(v_inst_4229_);
lean_dec_ref(v_e_4228_);
lean_dec_ref(v___f_4227_);
lean_dec_ref(v___f_4226_);
lean_dec(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec_ref(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec_ref(v___f_4218_);
lean_dec(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec_ref(v___f_4215_);
lean_dec(v___f_4214_);
lean_dec_ref(v_fst_4213_);
lean_dec(v___f_4212_);
v___y_4243_ = v_a_4211_;
goto v___jp_4242_;
}
else
{
lean_object* v___x_4249_; uint8_t v___x_4250_; 
v___x_4249_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4247_);
lean_dec_ref(v___x_4247_);
v___x_4250_ = l_Lean_Expr_isApp(v___x_4249_);
if (v___x_4250_ == 0)
{
lean_dec_ref(v___x_4249_);
lean_dec(v___f_4238_);
lean_dec(v___f_4237_);
lean_dec(v___f_4236_);
lean_dec(v_simpAtom_4234_);
lean_dec(v___x_4233_);
lean_dec(v_inst_4232_);
lean_dec(v_toPure_4231_);
lean_dec(v_inst_4230_);
lean_dec_ref(v_inst_4229_);
lean_dec_ref(v_e_4228_);
lean_dec_ref(v___f_4227_);
lean_dec_ref(v___f_4226_);
lean_dec(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec_ref(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec_ref(v___f_4218_);
lean_dec(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec_ref(v___f_4215_);
lean_dec(v___f_4214_);
lean_dec_ref(v_fst_4213_);
lean_dec(v___f_4212_);
v___y_4243_ = v_a_4211_;
goto v___jp_4242_;
}
else
{
lean_object* v___x_4251_; lean_object* v___x_4252_; uint8_t v___x_4253_; 
v___x_4251_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4249_);
v___x_4252_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__43));
v___x_4253_ = l_Lean_Expr_isConstOf(v___x_4251_, v___x_4252_);
if (v___x_4253_ == 0)
{
uint8_t v___x_4254_; 
lean_dec(v___f_4238_);
v___x_4254_ = l_Lean_Expr_isApp(v___x_4251_);
if (v___x_4254_ == 0)
{
lean_dec_ref(v___x_4251_);
lean_dec_ref(v___x_4249_);
lean_dec(v___f_4237_);
lean_dec(v___f_4236_);
lean_dec(v_simpAtom_4234_);
lean_dec(v___x_4233_);
lean_dec(v_inst_4232_);
lean_dec(v_toPure_4231_);
lean_dec(v_inst_4230_);
lean_dec_ref(v_inst_4229_);
lean_dec_ref(v_e_4228_);
lean_dec_ref(v___f_4227_);
lean_dec_ref(v___f_4226_);
lean_dec(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec_ref(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec_ref(v___f_4218_);
lean_dec(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec_ref(v___f_4215_);
lean_dec(v___f_4214_);
lean_dec_ref(v_fst_4213_);
lean_dec(v___f_4212_);
v___y_4243_ = v_a_4211_;
goto v___jp_4242_;
}
else
{
lean_object* v___x_4255_; lean_object* v___x_4256_; uint8_t v___x_4257_; 
v___x_4255_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4251_);
lean_dec_ref(v___x_4251_);
v___x_4256_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22));
v___x_4257_ = l_Lean_Expr_isConstOf(v___x_4255_, v___x_4256_);
if (v___x_4257_ == 0)
{
lean_object* v___x_4258_; uint8_t v___x_4259_; 
lean_dec_ref(v___x_4249_);
lean_dec(v___f_4237_);
v___x_4258_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_4259_ = l_Lean_Expr_isConstOf(v___x_4255_, v___x_4258_);
if (v___x_4259_ == 0)
{
uint8_t v___x_4260_; 
lean_dec(v___f_4236_);
lean_dec(v_simpAtom_4234_);
lean_dec(v___x_4233_);
lean_dec(v_inst_4232_);
lean_dec(v_toPure_4231_);
lean_dec(v_inst_4230_);
lean_dec_ref(v_inst_4229_);
lean_dec_ref(v_e_4228_);
v___x_4260_ = l_Lean_Expr_isApp(v___x_4255_);
if (v___x_4260_ == 0)
{
lean_dec_ref(v___x_4255_);
lean_dec_ref(v___f_4227_);
lean_dec_ref(v___f_4226_);
lean_dec(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec_ref(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec_ref(v___f_4218_);
lean_dec(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec_ref(v___f_4215_);
lean_dec(v___f_4214_);
lean_dec_ref(v_fst_4213_);
lean_dec(v___f_4212_);
v___y_4243_ = v_a_4211_;
goto v___jp_4242_;
}
else
{
lean_object* v___x_4261_; uint8_t v___x_4262_; 
v___x_4261_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4255_);
v___x_4262_ = l_Lean_Expr_isApp(v___x_4261_);
if (v___x_4262_ == 0)
{
lean_dec_ref(v___x_4261_);
lean_dec_ref(v___x_4255_);
lean_dec_ref(v___f_4227_);
lean_dec_ref(v___f_4226_);
lean_dec(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec_ref(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec_ref(v___f_4218_);
lean_dec(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec_ref(v___f_4215_);
lean_dec(v___f_4214_);
lean_dec_ref(v_fst_4213_);
lean_dec(v___f_4212_);
v___y_4243_ = v_a_4211_;
goto v___jp_4242_;
}
else
{
lean_object* v___x_4263_; uint8_t v___x_4264_; 
v___x_4263_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4261_);
v___x_4264_ = l_Lean_Expr_isApp(v___x_4263_);
if (v___x_4264_ == 0)
{
lean_dec_ref(v___x_4263_);
lean_dec_ref(v___x_4261_);
lean_dec_ref(v___x_4255_);
lean_dec_ref(v___f_4227_);
lean_dec_ref(v___f_4226_);
lean_dec(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec_ref(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec_ref(v___f_4218_);
lean_dec(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec_ref(v___f_4215_);
lean_dec(v___f_4214_);
lean_dec_ref(v_fst_4213_);
lean_dec(v___f_4212_);
v___y_4243_ = v_a_4211_;
goto v___jp_4242_;
}
else
{
lean_object* v_arg_4265_; lean_object* v___x_4266_; lean_object* v___x_4267_; uint8_t v___x_4268_; 
v_arg_4265_ = lean_ctor_get(v___x_4263_, 1);
lean_inc_ref(v_arg_4265_);
v___x_4266_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4263_);
lean_dec_ref(v___x_4263_);
v___x_4267_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6));
v___x_4268_ = l_Lean_Expr_isConstOf(v___x_4266_, v___x_4267_);
if (v___x_4268_ == 0)
{
lean_object* v_arg_4269_; lean_object* v_arg_4270_; lean_object* v___x_4271_; uint8_t v___x_4272_; 
lean_dec_ref(v___f_4227_);
lean_dec_ref(v___f_4226_);
lean_dec(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec_ref(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
v_arg_4269_ = lean_ctor_get(v___x_4255_, 1);
lean_inc_ref(v_arg_4269_);
lean_dec_ref(v___x_4255_);
v_arg_4270_ = lean_ctor_get(v___x_4261_, 1);
lean_inc_ref(v_arg_4270_);
lean_dec_ref(v___x_4261_);
v___x_4271_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6));
v___x_4272_ = l_Lean_Expr_isConstOf(v___x_4266_, v___x_4271_);
if (v___x_4272_ == 0)
{
lean_object* v___x_4273_; uint8_t v___x_4274_; 
lean_dec(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec_ref(v___f_4218_);
lean_dec(v___f_4217_);
v___x_4273_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31));
v___x_4274_ = l_Lean_Expr_isConstOf(v___x_4266_, v___x_4273_);
lean_dec_ref(v___x_4266_);
if (v___x_4274_ == 0)
{
lean_dec_ref(v_arg_4270_);
lean_dec_ref(v_arg_4269_);
lean_dec_ref(v_arg_4265_);
lean_dec_ref(v___f_4216_);
lean_dec_ref(v___f_4215_);
lean_dec(v___f_4214_);
lean_dec_ref(v_fst_4213_);
lean_dec(v___f_4212_);
v___y_4243_ = v_a_4211_;
goto v___jp_4242_;
}
else
{
lean_object* v___x_4275_; 
lean_dec(v___f_4208_);
v___x_4275_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_arg_4265_, v_arg_4270_, v_arg_4269_);
lean_dec_ref(v_arg_4269_);
lean_dec_ref(v_arg_4270_);
if (lean_obj_tag(v___x_4275_) == 0)
{
lean_object* v___x_4276_; lean_object* v___x_4277_; 
lean_dec_ref(v___f_4216_);
lean_dec_ref(v___f_4215_);
lean_dec(v___f_4214_);
lean_dec_ref(v_fst_4213_);
lean_inc_ref(v_a_4211_);
v___x_4276_ = lean_apply_2(v___f_4209_, v_a_4211_, v_snd_4241_);
v___x_4277_ = lean_apply_4(v_toBind_4210_, lean_box(0), lean_box(0), v___x_4276_, v___f_4212_);
return v___x_4277_;
}
else
{
lean_object* v_addFn_4278_; lean_object* v___x_4279_; 
lean_dec_ref_known(v___x_4275_, 1);
lean_dec(v___f_4212_);
lean_dec(v_toBind_4210_);
lean_dec(v___f_4209_);
v_addFn_4278_ = lean_ctor_get(v_fst_4213_, 4);
lean_inc_ref(v_addFn_4278_);
lean_dec_ref(v_fst_4213_);
lean_inc_ref(v_a_4211_);
v___x_4279_ = lean_apply_5(v___f_4214_, v_addFn_4278_, v___f_4215_, v___f_4216_, v_a_4211_, v_snd_4241_);
return v___x_4279_;
}
}
}
else
{
lean_object* v_subFn_x3f_4280_; 
lean_dec_ref(v___x_4266_);
lean_dec_ref(v___f_4216_);
lean_dec_ref(v___f_4215_);
lean_dec(v___f_4212_);
lean_dec(v___f_4208_);
v_subFn_x3f_4280_ = lean_ctor_get(v_fst_4213_, 8);
lean_inc(v_subFn_x3f_4280_);
lean_dec_ref(v_fst_4213_);
if (lean_obj_tag(v_subFn_x3f_4280_) == 1)
{
lean_object* v_val_4281_; lean_object* v___x_4282_; 
lean_dec(v___f_4220_);
v_val_4281_ = lean_ctor_get(v_subFn_x3f_4280_, 0);
lean_inc(v_val_4281_);
lean_dec_ref_known(v_subFn_x3f_4280_, 1);
v___x_4282_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_arg_4265_, v_arg_4270_, v_arg_4269_);
lean_dec_ref(v_arg_4269_);
lean_dec_ref(v_arg_4270_);
if (lean_obj_tag(v___x_4282_) == 0)
{
lean_object* v___x_4283_; lean_object* v___x_4284_; 
lean_dec(v_val_4281_);
lean_dec_ref(v___f_4219_);
lean_dec_ref(v___f_4218_);
lean_dec(v___f_4214_);
lean_inc_ref(v_a_4211_);
v___x_4283_ = lean_apply_2(v___f_4209_, v_a_4211_, v_snd_4241_);
v___x_4284_ = lean_apply_4(v_toBind_4210_, lean_box(0), lean_box(0), v___x_4283_, v___f_4217_);
return v___x_4284_;
}
else
{
lean_object* v___x_4285_; 
lean_dec_ref_known(v___x_4282_, 1);
lean_dec(v___f_4217_);
lean_dec(v_toBind_4210_);
lean_dec(v___f_4209_);
lean_inc_ref(v_a_4211_);
v___x_4285_ = lean_apply_5(v___f_4214_, v_val_4281_, v___f_4218_, v___f_4219_, v_a_4211_, v_snd_4241_);
return v___x_4285_;
}
}
else
{
lean_object* v___x_4286_; lean_object* v___x_4287_; 
lean_dec(v_subFn_x3f_4280_);
lean_dec_ref(v_arg_4270_);
lean_dec_ref(v_arg_4269_);
lean_dec_ref(v_arg_4265_);
lean_dec_ref(v___f_4219_);
lean_dec_ref(v___f_4218_);
lean_dec(v___f_4217_);
lean_dec(v___f_4214_);
lean_inc_ref(v_a_4211_);
v___x_4286_ = lean_apply_2(v___f_4209_, v_a_4211_, v_snd_4241_);
v___x_4287_ = lean_apply_4(v_toBind_4210_, lean_box(0), lean_box(0), v___x_4286_, v___f_4220_);
return v___x_4287_;
}
}
}
else
{
lean_object* v___x_4288_; uint8_t v___x_4289_; 
lean_dec_ref(v___x_4266_);
lean_dec_ref(v___x_4261_);
lean_dec_ref(v___x_4255_);
lean_dec(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec_ref(v___f_4218_);
lean_dec(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec_ref(v___f_4215_);
lean_dec(v___f_4214_);
lean_dec(v___f_4212_);
lean_dec(v___f_4208_);
v___x_4288_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_4289_ = l_Lean_Expr_isConstOf(v_arg_4265_, v___x_4288_);
if (v___x_4289_ == 0)
{
lean_object* v___x_4290_; uint8_t v___x_4291_; 
lean_dec_ref(v___f_4227_);
lean_dec_ref(v___f_4226_);
v___x_4290_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5));
v___x_4291_ = l_Lean_Expr_isConstOf(v_arg_4265_, v___x_4290_);
lean_dec_ref(v_arg_4265_);
if (v___x_4291_ == 0)
{
lean_object* v___x_4292_; lean_object* v___x_4293_; 
lean_dec(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec_ref(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec_ref(v_fst_4213_);
lean_inc_ref(v_a_4211_);
v___x_4292_ = lean_apply_2(v___f_4209_, v_a_4211_, v_snd_4241_);
v___x_4293_ = lean_apply_4(v_toBind_4210_, lean_box(0), lean_box(0), v___x_4292_, v___f_4221_);
return v___x_4293_;
}
else
{
lean_object* v_intSMulFn_x3f_4294_; 
lean_dec(v___f_4221_);
v_intSMulFn_x3f_4294_ = lean_ctor_get(v_fst_4213_, 10);
lean_inc(v_intSMulFn_x3f_4294_);
lean_dec_ref(v_fst_4213_);
if (lean_obj_tag(v_intSMulFn_x3f_4294_) == 1)
{
lean_object* v_val_4295_; lean_object* v___x_4296_; 
lean_dec(v___f_4225_);
lean_dec(v_toBind_4210_);
lean_dec(v___f_4209_);
v_val_4295_ = lean_ctor_get(v_intSMulFn_x3f_4294_, 0);
lean_inc(v_val_4295_);
lean_dec_ref_known(v_intSMulFn_x3f_4294_, 1);
lean_inc_ref(v_a_4211_);
v___x_4296_ = lean_apply_5(v___f_4222_, v_val_4295_, v___f_4223_, v___f_4224_, v_a_4211_, v_snd_4241_);
return v___x_4296_;
}
else
{
lean_object* v___x_4297_; lean_object* v___x_4298_; 
lean_dec(v_intSMulFn_x3f_4294_);
lean_dec_ref(v___f_4224_);
lean_dec_ref(v___f_4223_);
lean_dec(v___f_4222_);
lean_inc_ref(v_a_4211_);
v___x_4297_ = lean_apply_2(v___f_4209_, v_a_4211_, v_snd_4241_);
v___x_4298_ = lean_apply_4(v_toBind_4210_, lean_box(0), lean_box(0), v___x_4297_, v___f_4225_);
return v___x_4298_;
}
}
}
else
{
lean_object* v_natSMulFn_4299_; lean_object* v___x_4300_; 
lean_dec_ref(v_arg_4265_);
lean_dec(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec_ref(v___f_4223_);
lean_dec(v___f_4221_);
lean_dec(v_toBind_4210_);
lean_dec(v___f_4209_);
v_natSMulFn_4299_ = lean_ctor_get(v_fst_4213_, 5);
lean_inc_ref(v_natSMulFn_4299_);
lean_dec_ref(v_fst_4213_);
lean_inc_ref(v_a_4211_);
v___x_4300_ = lean_apply_5(v___f_4222_, v_natSMulFn_4299_, v___f_4226_, v___f_4227_, v_a_4211_, v_snd_4241_);
return v___x_4300_;
}
}
}
}
}
}
else
{
lean_object* v_negFn_x3f_4301_; 
lean_dec_ref(v___x_4255_);
lean_dec_ref(v___f_4227_);
lean_dec_ref(v___f_4226_);
lean_dec(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec_ref(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec_ref(v___f_4218_);
lean_dec(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec_ref(v___f_4215_);
lean_dec(v___f_4214_);
lean_dec(v___f_4212_);
lean_dec(v___f_4208_);
v_negFn_x3f_4301_ = lean_ctor_get(v_fst_4213_, 9);
lean_inc(v_negFn_x3f_4301_);
lean_dec_ref(v_fst_4213_);
if (lean_obj_tag(v_negFn_x3f_4301_) == 1)
{
lean_dec(v___f_4236_);
lean_dec(v___f_4209_);
if (lean_obj_tag(v_e_4228_) == 5)
{
lean_object* v_val_4302_; lean_object* v_fn_4303_; lean_object* v_arg_4304_; lean_object* v___x_4305_; lean_object* v___f_4306_; lean_object* v___f_4307_; lean_object* v___x_4308_; lean_object* v___f_4309_; lean_object* v___x_4310_; lean_object* v___x_4311_; 
v_val_4302_ = lean_ctor_get(v_negFn_x3f_4301_, 0);
lean_inc(v_val_4302_);
lean_dec_ref_known(v_negFn_x3f_4301_, 1);
v_fn_4303_ = lean_ctor_get(v_e_4228_, 0);
lean_inc_ref_n(v_fn_4303_, 2);
v_arg_4304_ = lean_ctor_get(v_e_4228_, 1);
lean_inc_ref_n(v_arg_4304_, 3);
v___x_4305_ = lean_box(v___x_4259_);
lean_inc_ref_n(v_e_4228_, 2);
lean_inc_ref_n(v_inst_4229_, 2);
v___f_4306_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__36___boxed), 4, 3);
lean_closure_set(v___f_4306_, 0, v_inst_4229_);
lean_closure_set(v___f_4306_, 1, v_e_4228_);
lean_closure_set(v___f_4306_, 2, v___x_4305_);
lean_inc_n(v_toBind_4210_, 2);
lean_inc(v_toPure_4231_);
lean_inc_n(v_inst_4230_, 2);
v___f_4307_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__38), 8, 7);
lean_closure_set(v___f_4307_, 0, v_e_4228_);
lean_closure_set(v___f_4307_, 1, v_fn_4303_);
lean_closure_set(v___f_4307_, 2, v_arg_4304_);
lean_closure_set(v___f_4307_, 3, v_inst_4230_);
lean_closure_set(v___f_4307_, 4, v_toPure_4231_);
lean_closure_set(v___f_4307_, 5, v_toBind_4210_);
lean_closure_set(v___f_4307_, 6, v___f_4306_);
v___x_4308_ = lean_box(v___x_4257_);
lean_inc_ref(v_a_4211_);
lean_inc(v_inst_4232_);
v___f_4309_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__40___boxed), 14, 13);
lean_closure_set(v___f_4309_, 0, v___x_4308_);
lean_closure_set(v___f_4309_, 1, v_toPure_4231_);
lean_closure_set(v___f_4309_, 2, v_inst_4229_);
lean_closure_set(v___f_4309_, 3, v_inst_4230_);
lean_closure_set(v___f_4309_, 4, v_inst_4232_);
lean_closure_set(v___f_4309_, 5, v_arg_4304_);
lean_closure_set(v___f_4309_, 6, v_a_4211_);
lean_closure_set(v___f_4309_, 7, v_toBind_4210_);
lean_closure_set(v___f_4309_, 8, v___f_4307_);
lean_closure_set(v___f_4309_, 9, v___x_4233_);
lean_closure_set(v___f_4309_, 10, v_e_4228_);
lean_closure_set(v___f_4309_, 11, v_fn_4303_);
lean_closure_set(v___f_4309_, 12, v_val_4302_);
v___x_4310_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4229_, v_inst_4230_, v_inst_4232_, v_simpAtom_4234_, v_arg_4304_, v_a_4211_, v_snd_4241_);
v___x_4311_ = lean_apply_4(v_toBind_4210_, lean_box(0), lean_box(0), v___x_4310_, v___f_4309_);
return v___x_4311_;
}
else
{
lean_object* v___x_4312_; lean_object* v___x_23526__overap_4313_; lean_object* v___x_4314_; 
lean_dec_ref_known(v_negFn_x3f_4301_, 1);
lean_dec(v_simpAtom_4234_);
lean_dec(v___x_4233_);
lean_dec(v_inst_4232_);
lean_dec(v_toPure_4231_);
lean_dec(v_inst_4230_);
lean_dec_ref(v_inst_4229_);
lean_dec_ref(v_e_4228_);
lean_dec(v_toBind_4210_);
v___x_4312_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___closed__0);
v___x_23526__overap_4313_ = l_panic___redArg(v___f_4235_, v___x_4312_);
lean_inc_ref(v_a_4211_);
v___x_4314_ = lean_apply_2(v___x_23526__overap_4313_, v_a_4211_, v_snd_4241_);
return v___x_4314_;
}
}
else
{
lean_object* v___x_4315_; lean_object* v___x_4316_; 
lean_dec(v_negFn_x3f_4301_);
lean_dec(v_simpAtom_4234_);
lean_dec(v___x_4233_);
lean_dec(v_inst_4232_);
lean_dec(v_toPure_4231_);
lean_dec(v_inst_4230_);
lean_dec_ref(v_inst_4229_);
lean_dec_ref(v_e_4228_);
lean_inc_ref(v_a_4211_);
v___x_4315_ = lean_apply_2(v___f_4209_, v_a_4211_, v_snd_4241_);
v___x_4316_ = lean_apply_4(v_toBind_4210_, lean_box(0), lean_box(0), v___x_4315_, v___f_4236_);
return v___x_4316_;
}
}
}
else
{
lean_object* v_arg_4317_; lean_object* v___x_4318_; lean_object* v___f_4319_; lean_object* v___x_4320_; lean_object* v___f_4321_; lean_object* v___x_4322_; lean_object* v___x_4323_; 
lean_dec_ref(v___x_4255_);
lean_dec(v___f_4236_);
lean_dec(v_simpAtom_4234_);
lean_dec(v___x_4233_);
lean_dec_ref(v___f_4227_);
lean_dec_ref(v___f_4226_);
lean_dec(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec_ref(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec_ref(v___f_4218_);
lean_dec(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec_ref(v___f_4215_);
lean_dec(v___f_4214_);
lean_dec(v___f_4212_);
lean_dec(v___f_4208_);
v_arg_4317_ = lean_ctor_get(v___x_4249_, 1);
lean_inc_ref(v_arg_4317_);
lean_dec_ref(v___x_4249_);
v___x_4318_ = lean_box(v___x_4253_);
lean_inc(v_toPure_4231_);
lean_inc_n(v_toBind_4210_, 2);
lean_inc_ref_n(v_a_4211_, 2);
v___f_4319_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___boxed), 9, 8);
lean_closure_set(v___f_4319_, 0, v___f_4209_);
lean_closure_set(v___f_4319_, 1, v_a_4211_);
lean_closure_set(v___f_4319_, 2, v_toBind_4210_);
lean_closure_set(v___f_4319_, 3, v___f_4237_);
lean_closure_set(v___f_4319_, 4, v_arg_4317_);
lean_closure_set(v___f_4319_, 5, v_fst_4213_);
lean_closure_set(v___f_4319_, 6, v___x_4318_);
lean_closure_set(v___f_4319_, 7, v_toPure_4231_);
v___x_4320_ = lean_box(v___x_4253_);
lean_inc_ref(v_e_4228_);
lean_inc_ref(v_inst_4229_);
v___f_4321_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__44___boxed), 9, 8);
lean_closure_set(v___f_4321_, 0, v_inst_4229_);
lean_closure_set(v___f_4321_, 1, v_inst_4230_);
lean_closure_set(v___f_4321_, 2, v_a_4211_);
lean_closure_set(v___f_4321_, 3, v___x_4320_);
lean_closure_set(v___f_4321_, 4, v_toPure_4231_);
lean_closure_set(v___f_4321_, 5, v_e_4228_);
lean_closure_set(v___f_4321_, 6, v_toBind_4210_);
lean_closure_set(v___f_4321_, 7, v___f_4319_);
v___x_4322_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg(v_inst_4229_, v_inst_4232_, v_e_4228_, v_snd_4241_);
lean_dec_ref(v_e_4228_);
v___x_4323_ = lean_apply_4(v_toBind_4210_, lean_box(0), lean_box(0), v___x_4322_, v___f_4321_);
return v___x_4323_;
}
}
}
else
{
lean_object* v___x_4324_; lean_object* v___x_4325_; lean_object* v___f_4326_; lean_object* v___x_4327_; lean_object* v___x_4328_; 
lean_dec_ref(v___x_4251_);
lean_dec_ref(v___x_4249_);
lean_dec(v___f_4237_);
lean_dec(v___f_4236_);
lean_dec(v_simpAtom_4234_);
lean_dec(v___x_4233_);
lean_dec(v_inst_4232_);
lean_dec_ref(v_inst_4229_);
lean_dec_ref(v___f_4227_);
lean_dec_ref(v___f_4226_);
lean_dec(v___f_4225_);
lean_dec_ref(v___f_4224_);
lean_dec_ref(v___f_4223_);
lean_dec(v___f_4222_);
lean_dec(v___f_4221_);
lean_dec(v___f_4220_);
lean_dec_ref(v___f_4219_);
lean_dec_ref(v___f_4218_);
lean_dec(v___f_4217_);
lean_dec_ref(v___f_4216_);
lean_dec_ref(v___f_4215_);
lean_dec(v___f_4214_);
lean_dec_ref(v_fst_4213_);
lean_dec(v___f_4212_);
lean_dec(v___f_4209_);
lean_dec(v___f_4208_);
v___x_4324_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed), 8, 1);
lean_closure_set(v___x_4324_, 0, v_e_4228_);
v___x_4325_ = lean_apply_2(v_inst_4230_, lean_box(0), v___x_4324_);
v___f_4326_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13), 3, 2);
lean_closure_set(v___f_4326_, 0, v_snd_4241_);
lean_closure_set(v___f_4326_, 1, v_toPure_4231_);
lean_inc(v_toBind_4210_);
v___x_4327_ = lean_apply_4(v_toBind_4210_, lean_box(0), lean_box(0), v___x_4325_, v___f_4326_);
v___x_4328_ = lean_apply_4(v_toBind_4210_, lean_box(0), lean_box(0), v___x_4327_, v___f_4238_);
return v___x_4328_;
}
}
}
v___jp_4242_:
{
lean_object* v___f_4244_; lean_object* v___x_4245_; lean_object* v___x_4246_; 
lean_inc_ref_n(v___y_4243_, 2);
v___f_4244_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__35___boxed), 3, 2);
lean_closure_set(v___f_4244_, 0, v___f_4208_);
lean_closure_set(v___f_4244_, 1, v___y_4243_);
v___x_4245_ = lean_apply_2(v___f_4209_, v___y_4243_, v_snd_4241_);
v___x_4246_ = lean_apply_4(v_toBind_4210_, lean_box(0), lean_box(0), v___x_4245_, v___f_4244_);
return v___x_4246_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___boxed(lean_object** _args){
lean_object* v___f_4329_ = _args[0];
lean_object* v___f_4330_ = _args[1];
lean_object* v_toBind_4331_ = _args[2];
lean_object* v_a_4332_ = _args[3];
lean_object* v___f_4333_ = _args[4];
lean_object* v_fst_4334_ = _args[5];
lean_object* v___f_4335_ = _args[6];
lean_object* v___f_4336_ = _args[7];
lean_object* v___f_4337_ = _args[8];
lean_object* v___f_4338_ = _args[9];
lean_object* v___f_4339_ = _args[10];
lean_object* v___f_4340_ = _args[11];
lean_object* v___f_4341_ = _args[12];
lean_object* v___f_4342_ = _args[13];
lean_object* v___f_4343_ = _args[14];
lean_object* v___f_4344_ = _args[15];
lean_object* v___f_4345_ = _args[16];
lean_object* v___f_4346_ = _args[17];
lean_object* v___f_4347_ = _args[18];
lean_object* v___f_4348_ = _args[19];
lean_object* v_e_4349_ = _args[20];
lean_object* v_inst_4350_ = _args[21];
lean_object* v_inst_4351_ = _args[22];
lean_object* v_toPure_4352_ = _args[23];
lean_object* v_inst_4353_ = _args[24];
lean_object* v___x_4354_ = _args[25];
lean_object* v_simpAtom_4355_ = _args[26];
lean_object* v___f_4356_ = _args[27];
lean_object* v___f_4357_ = _args[28];
lean_object* v___f_4358_ = _args[29];
lean_object* v___f_4359_ = _args[30];
lean_object* v_____x_4360_ = _args[31];
_start:
{
lean_object* v_res_4361_; 
v_res_4361_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45(v___f_4329_, v___f_4330_, v_toBind_4331_, v_a_4332_, v___f_4333_, v_fst_4334_, v___f_4335_, v___f_4336_, v___f_4337_, v___f_4338_, v___f_4339_, v___f_4340_, v___f_4341_, v___f_4342_, v___f_4343_, v___f_4344_, v___f_4345_, v___f_4346_, v___f_4347_, v___f_4348_, v_e_4349_, v_inst_4350_, v_inst_4351_, v_toPure_4352_, v_inst_4353_, v___x_4354_, v_simpAtom_4355_, v___f_4356_, v___f_4357_, v___f_4358_, v___f_4359_, v_____x_4360_);
lean_dec(v___f_4356_);
lean_dec_ref(v_a_4332_);
return v_res_4361_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46(lean_object* v_e_4362_, lean_object* v_inst_4363_, lean_object* v_inst_4364_, lean_object* v_toPure_4365_, lean_object* v_toBind_4366_, lean_object* v_inst_4367_, lean_object* v_simpAtom_4368_, lean_object* v_a_4369_, lean_object* v___f_4370_, lean_object* v___f_4371_, lean_object* v___f_4372_, lean_object* v___f_4373_, lean_object* v___f_4374_, lean_object* v___f_4375_, lean_object* v___f_4376_, lean_object* v___f_4377_, lean_object* v___f_4378_, lean_object* v___f_4379_, lean_object* v___f_4380_, lean_object* v___f_4381_, lean_object* v___f_4382_, lean_object* v___f_4383_, lean_object* v___f_4384_, lean_object* v___f_4385_, lean_object* v___f_4386_, lean_object* v___f_4387_, lean_object* v___f_4388_, lean_object* v_____x_4389_){
_start:
{
if (lean_obj_tag(v_e_4362_) == 10)
{
lean_object* v_snd_4390_; lean_object* v_expr_4391_; lean_object* v___f_4392_; lean_object* v___x_4393_; lean_object* v___x_4394_; 
lean_dec(v___f_4388_);
lean_dec(v___f_4387_);
lean_dec_ref(v___f_4386_);
lean_dec_ref(v___f_4385_);
lean_dec(v___f_4384_);
lean_dec_ref(v___f_4383_);
lean_dec_ref(v___f_4382_);
lean_dec(v___f_4381_);
lean_dec(v___f_4380_);
lean_dec_ref(v___f_4379_);
lean_dec_ref(v___f_4378_);
lean_dec(v___f_4377_);
lean_dec_ref(v___f_4376_);
lean_dec_ref(v___f_4375_);
lean_dec(v___f_4374_);
lean_dec(v___f_4373_);
lean_dec(v___f_4372_);
lean_dec(v___f_4371_);
lean_dec(v___f_4370_);
v_snd_4390_ = lean_ctor_get(v_____x_4389_, 1);
lean_inc(v_snd_4390_);
lean_dec_ref(v_____x_4389_);
v_expr_4391_ = lean_ctor_get(v_e_4362_, 1);
lean_inc_ref_n(v_expr_4391_, 2);
lean_inc(v_toBind_4366_);
lean_inc(v_inst_4364_);
lean_inc_ref(v_inst_4363_);
v___f_4392_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__14), 7, 6);
lean_closure_set(v___f_4392_, 0, v_expr_4391_);
lean_closure_set(v___f_4392_, 1, v_inst_4363_);
lean_closure_set(v___f_4392_, 2, v_inst_4364_);
lean_closure_set(v___f_4392_, 3, v_e_4362_);
lean_closure_set(v___f_4392_, 4, v_toPure_4365_);
lean_closure_set(v___f_4392_, 5, v_toBind_4366_);
v___x_4393_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4363_, v_inst_4364_, v_inst_4367_, v_simpAtom_4368_, v_expr_4391_, v_a_4369_, v_snd_4390_);
v___x_4394_ = lean_apply_4(v_toBind_4366_, lean_box(0), lean_box(0), v___x_4393_, v___f_4392_);
return v___x_4394_;
}
else
{
lean_object* v_fst_4395_; lean_object* v_snd_4396_; lean_object* v___x_4398_; uint8_t v_isShared_4399_; uint8_t v_isSharedCheck_4418_; 
v_fst_4395_ = lean_ctor_get(v_____x_4389_, 0);
v_snd_4396_ = lean_ctor_get(v_____x_4389_, 1);
v_isSharedCheck_4418_ = !lean_is_exclusive(v_____x_4389_);
if (v_isSharedCheck_4418_ == 0)
{
v___x_4398_ = v_____x_4389_;
v_isShared_4399_ = v_isSharedCheck_4418_;
goto v_resetjp_4397_;
}
else
{
lean_inc(v_snd_4396_);
lean_inc(v_fst_4395_);
lean_dec(v_____x_4389_);
v___x_4398_ = lean_box(0);
v_isShared_4399_ = v_isSharedCheck_4418_;
goto v_resetjp_4397_;
}
v_resetjp_4397_:
{
lean_object* v___x_4400_; lean_object* v___x_4401_; lean_object* v___f_4402_; lean_object* v___f_4403_; lean_object* v___f_4404_; lean_object* v___x_4405_; lean_object* v___x_4407_; 
lean_inc_n(v_simpAtom_4368_, 2);
lean_inc_ref_n(v_e_4362_, 3);
v___x_4400_ = lean_apply_1(v_simpAtom_4368_, v_e_4362_);
v___x_4401_ = l_Lean_indentExpr(v_e_4362_);
lean_inc(v___x_4400_);
lean_inc(v_inst_4367_);
lean_inc_ref(v_inst_4363_);
lean_inc_n(v_toBind_4366_, 3);
lean_inc(v_inst_4364_);
lean_inc_n(v_toPure_4365_, 3);
lean_inc(v___f_4371_);
lean_inc(v___f_4370_);
v___f_4402_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___boxed), 15, 10);
lean_closure_set(v___f_4402_, 0, v___f_4370_);
lean_closure_set(v___f_4402_, 1, v_e_4362_);
lean_closure_set(v___f_4402_, 2, v___f_4371_);
lean_closure_set(v___f_4402_, 3, v_toPure_4365_);
lean_closure_set(v___f_4402_, 4, v_inst_4364_);
lean_closure_set(v___f_4402_, 5, v_toBind_4366_);
lean_closure_set(v___f_4402_, 6, v_inst_4363_);
lean_closure_set(v___f_4402_, 7, v_inst_4367_);
lean_closure_set(v___f_4402_, 8, v_simpAtom_4368_);
lean_closure_set(v___f_4402_, 9, v___x_4400_);
v___f_4403_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__25___boxed), 5, 3);
lean_closure_set(v___f_4403_, 0, v_toPure_4365_);
lean_closure_set(v___f_4403_, 1, v_toBind_4366_);
lean_closure_set(v___f_4403_, 2, v___x_4400_);
lean_inc_ref(v_a_4369_);
lean_inc_ref(v___f_4403_);
lean_inc(v_fst_4395_);
v___f_4404_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__23___boxed), 7, 6);
lean_closure_set(v___f_4404_, 0, v_fst_4395_);
lean_closure_set(v___f_4404_, 1, v___f_4403_);
lean_closure_set(v___f_4404_, 2, v_a_4369_);
lean_closure_set(v___f_4404_, 3, v_toBind_4366_);
lean_closure_set(v___f_4404_, 4, v___f_4372_);
lean_closure_set(v___f_4404_, 5, v_toPure_4365_);
v___x_4405_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__1, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__1);
if (v_isShared_4399_ == 0)
{
lean_ctor_set_tag(v___x_4398_, 7);
lean_ctor_set(v___x_4398_, 1, v___x_4401_);
lean_ctor_set(v___x_4398_, 0, v___x_4405_);
v___x_4407_ = v___x_4398_;
goto v_reusejp_4406_;
}
else
{
lean_object* v_reuseFailAlloc_4417_; 
v_reuseFailAlloc_4417_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4417_, 0, v___x_4405_);
lean_ctor_set(v_reuseFailAlloc_4417_, 1, v___x_4401_);
v___x_4407_ = v_reuseFailAlloc_4417_;
goto v_reusejp_4406_;
}
v_reusejp_4406_:
{
lean_object* v___x_4408_; lean_object* v___x_4409_; lean_object* v___f_4410_; lean_object* v___f_4411_; lean_object* v___x_4412_; lean_object* v___x_4413_; lean_object* v___f_4414_; lean_object* v___x_4415_; lean_object* v___x_4416_; 
v___x_4408_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_reportIssueIfVerbose___boxed), 8, 1);
lean_closure_set(v___x_4408_, 0, v___x_4407_);
lean_inc_n(v_inst_4364_, 2);
v___x_4409_ = lean_apply_2(v_inst_4364_, lean_box(0), v___x_4408_);
lean_inc(v_simpAtom_4368_);
lean_inc(v___x_4409_);
lean_inc_n(v_toPure_4365_, 2);
lean_inc_n(v_toBind_4366_, 3);
lean_inc_n(v_inst_4367_, 2);
lean_inc_ref(v_inst_4363_);
lean_inc_ref_n(v_e_4362_, 2);
lean_inc(v___f_4370_);
v___f_4410_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___boxed), 15, 10);
lean_closure_set(v___f_4410_, 0, v___f_4370_);
lean_closure_set(v___f_4410_, 1, v_e_4362_);
lean_closure_set(v___f_4410_, 2, v___f_4371_);
lean_closure_set(v___f_4410_, 3, v_inst_4363_);
lean_closure_set(v___f_4410_, 4, v_inst_4364_);
lean_closure_set(v___f_4410_, 5, v_inst_4367_);
lean_closure_set(v___f_4410_, 6, v_toBind_4366_);
lean_closure_set(v___f_4410_, 7, v_toPure_4365_);
lean_closure_set(v___f_4410_, 8, v___x_4409_);
lean_closure_set(v___f_4410_, 9, v_simpAtom_4368_);
lean_inc_ref(v_a_4369_);
v___f_4411_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___boxed), 32, 31);
lean_closure_set(v___f_4411_, 0, v___f_4373_);
lean_closure_set(v___f_4411_, 1, v___f_4403_);
lean_closure_set(v___f_4411_, 2, v_toBind_4366_);
lean_closure_set(v___f_4411_, 3, v_a_4369_);
lean_closure_set(v___f_4411_, 4, v___f_4374_);
lean_closure_set(v___f_4411_, 5, v_fst_4395_);
lean_closure_set(v___f_4411_, 6, v___f_4410_);
lean_closure_set(v___f_4411_, 7, v___f_4375_);
lean_closure_set(v___f_4411_, 8, v___f_4376_);
lean_closure_set(v___f_4411_, 9, v___f_4377_);
lean_closure_set(v___f_4411_, 10, v___f_4378_);
lean_closure_set(v___f_4411_, 11, v___f_4379_);
lean_closure_set(v___f_4411_, 12, v___f_4380_);
lean_closure_set(v___f_4411_, 13, v___f_4381_);
lean_closure_set(v___f_4411_, 14, v___f_4402_);
lean_closure_set(v___f_4411_, 15, v___f_4382_);
lean_closure_set(v___f_4411_, 16, v___f_4383_);
lean_closure_set(v___f_4411_, 17, v___f_4384_);
lean_closure_set(v___f_4411_, 18, v___f_4385_);
lean_closure_set(v___f_4411_, 19, v___f_4386_);
lean_closure_set(v___f_4411_, 20, v_e_4362_);
lean_closure_set(v___f_4411_, 21, v_inst_4363_);
lean_closure_set(v___f_4411_, 22, v_inst_4364_);
lean_closure_set(v___f_4411_, 23, v_toPure_4365_);
lean_closure_set(v___f_4411_, 24, v_inst_4367_);
lean_closure_set(v___f_4411_, 25, v___x_4409_);
lean_closure_set(v___f_4411_, 26, v_simpAtom_4368_);
lean_closure_set(v___f_4411_, 27, v___f_4370_);
lean_closure_set(v___f_4411_, 28, v___f_4387_);
lean_closure_set(v___f_4411_, 29, v___f_4388_);
lean_closure_set(v___f_4411_, 30, v___f_4404_);
v___x_4412_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateMVarsIfMVarApp___boxed), 6, 1);
lean_closure_set(v___x_4412_, 0, v_e_4362_);
v___x_4413_ = lean_apply_2(v_inst_4367_, lean_box(0), v___x_4412_);
v___f_4414_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13), 3, 2);
lean_closure_set(v___f_4414_, 0, v_snd_4396_);
lean_closure_set(v___f_4414_, 1, v_toPure_4365_);
v___x_4415_ = lean_apply_4(v_toBind_4366_, lean_box(0), lean_box(0), v___x_4413_, v___f_4414_);
v___x_4416_ = lean_apply_4(v_toBind_4366_, lean_box(0), lean_box(0), v___x_4415_, v___f_4411_);
return v___x_4416_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___boxed(lean_object** _args){
lean_object* v_e_4419_ = _args[0];
lean_object* v_inst_4420_ = _args[1];
lean_object* v_inst_4421_ = _args[2];
lean_object* v_toPure_4422_ = _args[3];
lean_object* v_toBind_4423_ = _args[4];
lean_object* v_inst_4424_ = _args[5];
lean_object* v_simpAtom_4425_ = _args[6];
lean_object* v_a_4426_ = _args[7];
lean_object* v___f_4427_ = _args[8];
lean_object* v___f_4428_ = _args[9];
lean_object* v___f_4429_ = _args[10];
lean_object* v___f_4430_ = _args[11];
lean_object* v___f_4431_ = _args[12];
lean_object* v___f_4432_ = _args[13];
lean_object* v___f_4433_ = _args[14];
lean_object* v___f_4434_ = _args[15];
lean_object* v___f_4435_ = _args[16];
lean_object* v___f_4436_ = _args[17];
lean_object* v___f_4437_ = _args[18];
lean_object* v___f_4438_ = _args[19];
lean_object* v___f_4439_ = _args[20];
lean_object* v___f_4440_ = _args[21];
lean_object* v___f_4441_ = _args[22];
lean_object* v___f_4442_ = _args[23];
lean_object* v___f_4443_ = _args[24];
lean_object* v___f_4444_ = _args[25];
lean_object* v___f_4445_ = _args[26];
lean_object* v_____x_4446_ = _args[27];
_start:
{
lean_object* v_res_4447_; 
v_res_4447_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46(v_e_4419_, v_inst_4420_, v_inst_4421_, v_toPure_4422_, v_toBind_4423_, v_inst_4424_, v_simpAtom_4425_, v_a_4426_, v___f_4427_, v___f_4428_, v___f_4429_, v___f_4430_, v___f_4431_, v___f_4432_, v___f_4433_, v___f_4434_, v___f_4435_, v___f_4436_, v___f_4437_, v___f_4438_, v___f_4439_, v___f_4440_, v___f_4441_, v___f_4442_, v___f_4443_, v___f_4444_, v___f_4445_, v_____x_4446_);
lean_dec_ref(v_a_4426_);
return v_res_4447_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(lean_object* v_inst_4448_, lean_object* v_inst_4449_, lean_object* v_inst_4450_, lean_object* v_simpAtom_4451_, lean_object* v_e_4452_, lean_object* v_a_4453_, lean_object* v_a_4454_){
_start:
{
lean_object* v___f_4455_; lean_object* v___f_4456_; lean_object* v___f_4457_; lean_object* v___f_4458_; lean_object* v___x_4459_; lean_object* v___x_4460_; lean_object* v___x_4461_; lean_object* v___x_4462_; lean_object* v___x_4463_; lean_object* v___x_4464_; lean_object* v_toApplicative_4465_; lean_object* v_toBind_4466_; lean_object* v_toPure_4467_; lean_object* v___f_4468_; lean_object* v___f_4469_; lean_object* v___f_4470_; lean_object* v___f_4471_; lean_object* v___f_4472_; lean_object* v___f_4473_; lean_object* v___f_4474_; lean_object* v___f_4475_; lean_object* v___f_4476_; lean_object* v___f_4477_; lean_object* v___f_4478_; lean_object* v___f_4479_; lean_object* v___x_4480_; lean_object* v___x_4481_; lean_object* v___f_4482_; lean_object* v___f_4483_; lean_object* v___x_4484_; lean_object* v___x_4485_; lean_object* v___x_4486_; 
lean_inc_ref_n(v_inst_4448_, 9);
v___f_4455_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4455_, 0, v_inst_4448_);
v___f_4456_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4456_, 0, v_inst_4448_);
v___f_4457_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_4457_, 0, v_inst_4448_);
v___f_4458_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_4458_, 0, v_inst_4448_);
v___x_4459_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_4459_, 0, lean_box(0));
lean_closure_set(v___x_4459_, 1, lean_box(0));
lean_closure_set(v___x_4459_, 2, v_inst_4448_);
v___x_4460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4460_, 0, v___x_4459_);
lean_ctor_set(v___x_4460_, 1, v___f_4455_);
v___x_4461_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_4461_, 0, lean_box(0));
lean_closure_set(v___x_4461_, 1, lean_box(0));
lean_closure_set(v___x_4461_, 2, v_inst_4448_);
v___x_4462_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4462_, 0, v___x_4460_);
lean_ctor_set(v___x_4462_, 1, v___x_4461_);
lean_ctor_set(v___x_4462_, 2, v___f_4456_);
lean_ctor_set(v___x_4462_, 3, v___f_4457_);
lean_ctor_set(v___x_4462_, 4, v___f_4458_);
v___x_4463_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_4463_, 0, lean_box(0));
lean_closure_set(v___x_4463_, 1, lean_box(0));
lean_closure_set(v___x_4463_, 2, v_inst_4448_);
v___x_4464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4464_, 0, v___x_4462_);
lean_ctor_set(v___x_4464_, 1, v___x_4463_);
v_toApplicative_4465_ = lean_ctor_get(v_inst_4448_, 0);
v_toBind_4466_ = lean_ctor_get(v_inst_4448_, 1);
lean_inc_n(v_toBind_4466_, 4);
v_toPure_4467_ = lean_ctor_get(v_toApplicative_4465_, 1);
lean_inc_n(v_toPure_4467_, 3);
lean_inc(v_simpAtom_4451_);
lean_inc(v_inst_4450_);
lean_inc_n(v_inst_4449_, 2);
lean_inc_ref_n(v_e_4452_, 3);
v___f_4468_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__1___boxed), 9, 6);
lean_closure_set(v___f_4468_, 0, v_e_4452_);
lean_closure_set(v___f_4468_, 1, v_inst_4448_);
lean_closure_set(v___f_4468_, 2, v_inst_4449_);
lean_closure_set(v___f_4468_, 3, v_inst_4450_);
lean_closure_set(v___f_4468_, 4, v_simpAtom_4451_);
lean_closure_set(v___f_4468_, 5, v_toBind_4466_);
lean_inc_ref_n(v_a_4453_, 3);
lean_inc_ref(v___f_4468_);
v___f_4469_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_4469_, 0, v___f_4468_);
lean_closure_set(v___f_4469_, 1, v_a_4453_);
v___f_4470_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__10___boxed), 3, 2);
lean_closure_set(v___f_4470_, 0, v_e_4452_);
lean_closure_set(v___f_4470_, 1, v_inst_4448_);
v___f_4471_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__4___boxed), 15, 5);
lean_closure_set(v___f_4471_, 0, v_e_4452_);
lean_closure_set(v___f_4471_, 1, v_inst_4449_);
lean_closure_set(v___f_4471_, 2, v_toPure_4467_);
lean_closure_set(v___f_4471_, 3, v_toBind_4466_);
lean_closure_set(v___f_4471_, 4, v___f_4470_);
v___f_4472_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__0));
v___f_4473_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__1));
v___f_4474_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__2));
v___f_4475_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__3));
v___f_4476_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__4));
v___f_4477_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__5));
v___f_4478_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__6));
v___f_4479_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__7));
v___x_4480_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode));
v___x_4481_ = l_instInhabitedOfMonad___redArg(v___x_4464_, v___x_4480_);
v___f_4482_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4482_, 0, v___x_4481_);
lean_inc_ref_n(v___f_4469_, 7);
v___f_4483_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___boxed), 28, 27);
lean_closure_set(v___f_4483_, 0, v_e_4452_);
lean_closure_set(v___f_4483_, 1, v_inst_4448_);
lean_closure_set(v___f_4483_, 2, v_inst_4449_);
lean_closure_set(v___f_4483_, 3, v_toPure_4467_);
lean_closure_set(v___f_4483_, 4, v_toBind_4466_);
lean_closure_set(v___f_4483_, 5, v_inst_4450_);
lean_closure_set(v___f_4483_, 6, v_simpAtom_4451_);
lean_closure_set(v___f_4483_, 7, v_a_4453_);
lean_closure_set(v___f_4483_, 8, v___f_4482_);
lean_closure_set(v___f_4483_, 9, v___f_4471_);
lean_closure_set(v___f_4483_, 10, v___f_4469_);
lean_closure_set(v___f_4483_, 11, v___f_4468_);
lean_closure_set(v___f_4483_, 12, v___f_4469_);
lean_closure_set(v___f_4483_, 13, v___f_4479_);
lean_closure_set(v___f_4483_, 14, v___f_4478_);
lean_closure_set(v___f_4483_, 15, v___f_4469_);
lean_closure_set(v___f_4483_, 16, v___f_4477_);
lean_closure_set(v___f_4483_, 17, v___f_4476_);
lean_closure_set(v___f_4483_, 18, v___f_4469_);
lean_closure_set(v___f_4483_, 19, v___f_4469_);
lean_closure_set(v___f_4483_, 20, v___f_4475_);
lean_closure_set(v___f_4483_, 21, v___f_4474_);
lean_closure_set(v___f_4483_, 22, v___f_4469_);
lean_closure_set(v___f_4483_, 23, v___f_4473_);
lean_closure_set(v___f_4483_, 24, v___f_4472_);
lean_closure_set(v___f_4483_, 25, v___f_4469_);
lean_closure_set(v___f_4483_, 26, v___f_4469_);
v___x_4484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4484_, 0, v_a_4453_);
lean_ctor_set(v___x_4484_, 1, v_a_4454_);
v___x_4485_ = lean_apply_2(v_toPure_4467_, lean_box(0), v___x_4484_);
v___x_4486_ = lean_apply_4(v_toBind_4466_, lean_box(0), lean_box(0), v___x_4485_, v___f_4483_);
return v___x_4486_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__33(lean_object* v___f_4487_, lean_object* v_fn_4488_, lean_object* v_fn_4489_, lean_object* v_arg_4490_, lean_object* v_arg_4491_, lean_object* v___y_4492_, lean_object* v_inst_4493_, lean_object* v_inst_4494_, lean_object* v_inst_4495_, lean_object* v_toBind_4496_, lean_object* v_toPure_4497_, lean_object* v___x_4498_, lean_object* v_mk_4499_, lean_object* v_op_4500_, lean_object* v_e_4501_, lean_object* v_fn_4502_, lean_object* v_simpAtom_4503_, lean_object* v_____x_4504_){
_start:
{
lean_object* v_fst_4505_; lean_object* v_snd_4506_; lean_object* v___f_4507_; lean_object* v___x_4508_; lean_object* v___x_4509_; 
v_fst_4505_ = lean_ctor_get(v_____x_4504_, 0);
lean_inc(v_fst_4505_);
v_snd_4506_ = lean_ctor_get(v_____x_4504_, 1);
lean_inc(v_snd_4506_);
lean_dec_ref(v_____x_4504_);
lean_inc(v_toBind_4496_);
lean_inc(v_inst_4495_);
lean_inc(v_inst_4494_);
lean_inc_ref(v_inst_4493_);
lean_inc_ref(v___y_4492_);
lean_inc_ref(v_arg_4491_);
v___f_4507_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__32___boxed), 18, 17);
lean_closure_set(v___f_4507_, 0, v___f_4487_);
lean_closure_set(v___f_4507_, 1, v_fn_4488_);
lean_closure_set(v___f_4507_, 2, v_fn_4489_);
lean_closure_set(v___f_4507_, 3, v_arg_4490_);
lean_closure_set(v___f_4507_, 4, v_arg_4491_);
lean_closure_set(v___f_4507_, 5, v___y_4492_);
lean_closure_set(v___f_4507_, 6, v_inst_4493_);
lean_closure_set(v___f_4507_, 7, v_inst_4494_);
lean_closure_set(v___f_4507_, 8, v_inst_4495_);
lean_closure_set(v___f_4507_, 9, v_toBind_4496_);
lean_closure_set(v___f_4507_, 10, v_fst_4505_);
lean_closure_set(v___f_4507_, 11, v_toPure_4497_);
lean_closure_set(v___f_4507_, 12, v___x_4498_);
lean_closure_set(v___f_4507_, 13, v_mk_4499_);
lean_closure_set(v___f_4507_, 14, v_op_4500_);
lean_closure_set(v___f_4507_, 15, v_e_4501_);
lean_closure_set(v___f_4507_, 16, v_fn_4502_);
v___x_4508_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4493_, v_inst_4494_, v_inst_4495_, v_simpAtom_4503_, v_arg_4491_, v___y_4492_, v_snd_4506_);
v___x_4509_ = lean_apply_4(v_toBind_4496_, lean_box(0), lean_box(0), v___x_4508_, v___f_4507_);
return v___x_4509_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___boxed(lean_object* v_inst_4510_, lean_object* v_inst_4511_, lean_object* v_inst_4512_, lean_object* v_simpAtom_4513_, lean_object* v_e_4514_, lean_object* v_a_4515_, lean_object* v_a_4516_){
_start:
{
lean_object* v_res_4517_; 
v_res_4517_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4510_, v_inst_4511_, v_inst_4512_, v_simpAtom_4513_, v_e_4514_, v_a_4515_, v_a_4516_);
lean_dec_ref(v_a_4515_);
return v_res_4517_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit(lean_object* v_m_4518_, lean_object* v_inst_4519_, lean_object* v_inst_4520_, lean_object* v_inst_4521_, lean_object* v_simpAtom_4522_, lean_object* v_e_4523_, lean_object* v_a_4524_, lean_object* v_a_4525_){
_start:
{
lean_object* v___x_4526_; 
v___x_4526_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4519_, v_inst_4520_, v_inst_4521_, v_simpAtom_4522_, v_e_4523_, v_a_4524_, v_a_4525_);
return v___x_4526_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___boxed(lean_object* v_m_4527_, lean_object* v_inst_4528_, lean_object* v_inst_4529_, lean_object* v_inst_4530_, lean_object* v_simpAtom_4531_, lean_object* v_e_4532_, lean_object* v_a_4533_, lean_object* v_a_4534_){
_start:
{
lean_object* v_res_4535_; 
v_res_4535_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit(v_m_4527_, v_inst_4528_, v_inst_4529_, v_inst_4530_, v_simpAtom_4531_, v_e_4532_, v_a_4533_, v_a_4534_);
lean_dec_ref(v_a_4533_);
return v_res_4535_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__0(lean_object* v___y_4536_, lean_object* v___y_4537_, lean_object* v___y_4538_, lean_object* v___y_4539_){
_start:
{
lean_object* v___x_4541_; lean_object* v___x_4542_; 
v___x_4541_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4538_);
v___x_4542_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4542_, 0, v___x_4541_);
return v___x_4542_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__0___boxed(lean_object* v___y_4543_, lean_object* v___y_4544_, lean_object* v___y_4545_, lean_object* v___y_4546_, lean_object* v___y_4547_){
_start:
{
lean_object* v_res_4548_; 
v_res_4548_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__0(v___y_4543_, v___y_4544_, v___y_4545_, v___y_4546_);
lean_dec(v___y_4546_);
lean_dec_ref(v___y_4545_);
lean_dec(v___y_4544_);
lean_dec_ref(v___y_4543_);
return v_res_4548_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__1(lean_object* v_toPure_4549_, lean_object* v_____do__lift_4550_){
_start:
{
lean_object* v_fst_4551_; lean_object* v___x_4552_; 
v_fst_4551_ = lean_ctor_get(v_____do__lift_4550_, 0);
lean_inc(v_fst_4551_);
lean_dec_ref(v_____do__lift_4550_);
v___x_4552_ = lean_apply_2(v_toPure_4549_, lean_box(0), v_fst_4551_);
return v___x_4552_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__1(void){
_start:
{
lean_object* v___x_4555_; 
v___x_4555_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_4555_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__2(void){
_start:
{
lean_object* v___x_4556_; lean_object* v___x_4557_; 
v___x_4556_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__1, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__1);
v___x_4557_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4557_, 0, v___x_4556_);
return v___x_4557_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2(lean_object* v___x_4558_, lean_object* v_x_4559_, lean_object* v_mod_4560_, lean_object* v_toBind_4561_, lean_object* v___f_4562_, lean_object* v_____do__lift_4563_){
_start:
{
lean_object* v___x_4564_; lean_object* v_maxTerms_4565_; lean_object* v___x_4566_; lean_object* v___x_4567_; lean_object* v___x_4568_; lean_object* v___x_4569_; lean_object* v___x_4570_; lean_object* v___x_4571_; 
v___x_4564_ = l_Lean_Meta_Sym_Arith_sym_arith_maxTerms;
v_maxTerms_4565_ = l_Lean_Option_get___redArg(v___x_4558_, v_____do__lift_4563_, v___x_4564_);
v___x_4566_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__0));
v___x_4567_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__2, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__2);
v___x_4568_ = lean_box(0);
v___x_4569_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4569_, 0, v___x_4566_);
lean_ctor_set(v___x_4569_, 1, v___x_4567_);
lean_ctor_set(v___x_4569_, 2, v___x_4568_);
lean_ctor_set(v___x_4569_, 3, v_maxTerms_4565_);
v___x_4570_ = lean_apply_2(v_x_4559_, v_mod_4560_, v___x_4569_);
v___x_4571_ = lean_apply_4(v_toBind_4561_, lean_box(0), lean_box(0), v___x_4570_, v___f_4562_);
return v___x_4571_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___boxed(lean_object* v___x_4572_, lean_object* v_x_4573_, lean_object* v_mod_4574_, lean_object* v_toBind_4575_, lean_object* v___f_4576_, lean_object* v_____do__lift_4577_){
_start:
{
lean_object* v_res_4578_; 
v_res_4578_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2(v___x_4572_, v_x_4573_, v_mod_4574_, v_toBind_4575_, v___f_4576_, v_____do__lift_4577_);
lean_dec_ref(v_____do__lift_4577_);
return v_res_4578_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg(lean_object* v_inst_4580_, lean_object* v_inst_4581_, lean_object* v_mod_4582_, lean_object* v_x_4583_){
_start:
{
lean_object* v___x_4584_; lean_object* v_toApplicative_4585_; lean_object* v_toBind_4586_; lean_object* v_toPure_4587_; lean_object* v___f_4588_; lean_object* v___x_4589_; lean_object* v___f_4590_; lean_object* v___f_4591_; lean_object* v___x_4592_; 
v___x_4584_ = l_Lean_KVMap_instValueNat;
v_toApplicative_4585_ = lean_ctor_get(v_inst_4580_, 0);
lean_inc_ref(v_toApplicative_4585_);
v_toBind_4586_ = lean_ctor_get(v_inst_4580_, 1);
lean_inc_n(v_toBind_4586_, 2);
lean_dec_ref(v_inst_4580_);
v_toPure_4587_ = lean_ctor_get(v_toApplicative_4585_, 1);
lean_inc(v_toPure_4587_);
lean_dec_ref(v_toApplicative_4585_);
v___f_4588_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___closed__0));
v___x_4589_ = lean_apply_2(v_inst_4581_, lean_box(0), v___f_4588_);
v___f_4590_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4590_, 0, v_toPure_4587_);
v___f_4591_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___boxed), 6, 5);
lean_closure_set(v___f_4591_, 0, v___x_4584_);
lean_closure_set(v___f_4591_, 1, v_x_4583_);
lean_closure_set(v___f_4591_, 2, v_mod_4582_);
lean_closure_set(v___f_4591_, 3, v_toBind_4586_);
lean_closure_set(v___f_4591_, 4, v___f_4590_);
v___x_4592_ = lean_apply_4(v_toBind_4586_, lean_box(0), lean_box(0), v___x_4589_, v___f_4591_);
return v___x_4592_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit(lean_object* v_m_4593_, lean_object* v_00_u03b1_4594_, lean_object* v_inst_4595_, lean_object* v_inst_4596_, lean_object* v_mod_4597_, lean_object* v_x_4598_){
_start:
{
lean_object* v___x_4599_; 
v___x_4599_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg(v_inst_4595_, v_inst_4596_, v_mod_4597_, v_x_4598_);
return v___x_4599_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f(lean_object* v_e_4600_, lean_object* v_a_4601_, lean_object* v_a_4602_, lean_object* v_a_4603_, lean_object* v_a_4604_, lean_object* v_a_4605_, lean_object* v_a_4606_){
_start:
{
lean_object* v___x_4611_; lean_object* v_val_4613_; lean_object* v___y_4614_; lean_object* v___y_4615_; lean_object* v___y_4616_; lean_object* v___y_4617_; lean_object* v___y_4618_; lean_object* v___y_4619_; lean_object* v_00_u03b1_4666_; lean_object* v_00_u03b2_4667_; lean_object* v_00_u03b3_4668_; lean_object* v___y_4669_; lean_object* v___y_4670_; lean_object* v___y_4671_; lean_object* v___y_4672_; lean_object* v___y_4673_; lean_object* v___y_4674_; lean_object* v___x_4677_; 
v___x_4611_ = l_Lean_Meta_Sym_Arith_instInhabitedModule_default;
v___x_4677_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_4600_, v_a_4604_);
if (lean_obj_tag(v___x_4677_) == 0)
{
lean_object* v_a_4678_; lean_object* v___x_4679_; uint8_t v___x_4680_; 
v_a_4678_ = lean_ctor_get(v___x_4677_, 0);
lean_inc(v_a_4678_);
lean_dec_ref_known(v___x_4677_, 1);
v___x_4679_ = l_Lean_Expr_cleanupAnnotations(v_a_4678_);
lean_dec(v_a_4678_);
v___x_4680_ = l_Lean_Expr_isApp(v___x_4679_);
if (v___x_4680_ == 0)
{
lean_dec_ref(v___x_4679_);
goto v___jp_4608_;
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
goto v___jp_4608_;
}
else
{
lean_object* v___x_4683_; uint8_t v___x_4684_; 
v___x_4683_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4681_);
lean_dec_ref(v___x_4681_);
v___x_4684_ = l_Lean_Expr_isApp(v___x_4683_);
if (v___x_4684_ == 0)
{
lean_dec_ref(v___x_4683_);
goto v___jp_4608_;
}
else
{
lean_object* v___x_4685_; lean_object* v___x_4686_; uint8_t v___x_4687_; 
v___x_4685_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4683_);
v___x_4686_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_4687_ = l_Lean_Expr_isConstOf(v___x_4685_, v___x_4686_);
if (v___x_4687_ == 0)
{
uint8_t v___x_4688_; 
lean_dec_ref(v___x_4683_);
v___x_4688_ = l_Lean_Expr_isApp(v___x_4685_);
if (v___x_4688_ == 0)
{
lean_dec_ref(v___x_4685_);
goto v___jp_4608_;
}
else
{
lean_object* v___x_4689_; uint8_t v___x_4690_; 
v___x_4689_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4685_);
v___x_4690_ = l_Lean_Expr_isApp(v___x_4689_);
if (v___x_4690_ == 0)
{
lean_dec_ref(v___x_4689_);
lean_dec_ref(v___x_4685_);
goto v___jp_4608_;
}
else
{
lean_object* v___x_4691_; uint8_t v___x_4692_; 
v___x_4691_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4689_);
v___x_4692_ = l_Lean_Expr_isApp(v___x_4691_);
if (v___x_4692_ == 0)
{
lean_dec_ref(v___x_4691_);
lean_dec_ref(v___x_4689_);
lean_dec_ref(v___x_4685_);
goto v___jp_4608_;
}
else
{
lean_object* v_arg_4693_; lean_object* v_arg_4694_; lean_object* v_arg_4699_; lean_object* v___x_4700_; lean_object* v___x_4701_; uint8_t v___x_4702_; 
v_arg_4693_ = lean_ctor_get(v___x_4685_, 1);
lean_inc_ref(v_arg_4693_);
lean_dec_ref(v___x_4685_);
v_arg_4694_ = lean_ctor_get(v___x_4689_, 1);
lean_inc_ref(v_arg_4694_);
lean_dec_ref(v___x_4689_);
v_arg_4699_ = lean_ctor_get(v___x_4691_, 1);
lean_inc_ref(v_arg_4699_);
v___x_4700_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4691_);
lean_dec_ref(v___x_4691_);
v___x_4701_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6));
v___x_4702_ = l_Lean_Expr_isConstOf(v___x_4700_, v___x_4701_);
if (v___x_4702_ == 0)
{
lean_object* v___x_4703_; uint8_t v___x_4704_; 
v___x_4703_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6));
v___x_4704_ = l_Lean_Expr_isConstOf(v___x_4700_, v___x_4703_);
if (v___x_4704_ == 0)
{
lean_object* v___x_4705_; uint8_t v___x_4706_; 
v___x_4705_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31));
v___x_4706_ = l_Lean_Expr_isConstOf(v___x_4700_, v___x_4705_);
lean_dec_ref(v___x_4700_);
if (v___x_4706_ == 0)
{
lean_dec_ref(v_arg_4699_);
lean_dec_ref(v_arg_4694_);
lean_dec_ref(v_arg_4693_);
goto v___jp_4608_;
}
else
{
v_00_u03b1_4666_ = v_arg_4699_;
v_00_u03b2_4667_ = v_arg_4694_;
v_00_u03b3_4668_ = v_arg_4693_;
v___y_4669_ = v_a_4601_;
v___y_4670_ = v_a_4602_;
v___y_4671_ = v_a_4603_;
v___y_4672_ = v_a_4604_;
v___y_4673_ = v_a_4605_;
v___y_4674_ = v_a_4606_;
goto v___jp_4665_;
}
}
else
{
lean_dec_ref(v___x_4700_);
v_00_u03b1_4666_ = v_arg_4699_;
v_00_u03b2_4667_ = v_arg_4694_;
v_00_u03b3_4668_ = v_arg_4693_;
v___y_4669_ = v_a_4601_;
v___y_4670_ = v_a_4602_;
v___y_4671_ = v_a_4603_;
v___y_4672_ = v_a_4604_;
v___y_4673_ = v_a_4605_;
v___y_4674_ = v_a_4606_;
goto v___jp_4665_;
}
}
else
{
lean_object* v___x_4707_; uint8_t v___x_4708_; 
lean_dec_ref(v___x_4700_);
v___x_4707_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_4708_ = l_Lean_Expr_isConstOf(v_arg_4699_, v___x_4707_);
if (v___x_4708_ == 0)
{
lean_object* v___x_4709_; uint8_t v___x_4710_; 
v___x_4709_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5));
v___x_4710_ = l_Lean_Expr_isConstOf(v_arg_4699_, v___x_4709_);
lean_dec_ref(v_arg_4699_);
if (v___x_4710_ == 0)
{
lean_dec_ref(v_arg_4694_);
lean_dec_ref(v_arg_4693_);
goto v___jp_4608_;
}
else
{
goto v___jp_4695_;
}
}
else
{
lean_dec_ref(v_arg_4699_);
goto v___jp_4695_;
}
}
v___jp_4695_:
{
size_t v___x_4696_; size_t v___x_4697_; uint8_t v___x_4698_; 
v___x_4696_ = lean_ptr_addr(v_arg_4694_);
v___x_4697_ = lean_ptr_addr(v_arg_4693_);
lean_dec_ref(v_arg_4693_);
v___x_4698_ = lean_usize_dec_eq(v___x_4696_, v___x_4697_);
if (v___x_4698_ == 0)
{
lean_dec_ref(v_arg_4694_);
goto v___jp_4608_;
}
else
{
v_val_4613_ = v_arg_4694_;
v___y_4614_ = v_a_4601_;
v___y_4615_ = v_a_4602_;
v___y_4616_ = v_a_4603_;
v___y_4617_ = v_a_4604_;
v___y_4618_ = v_a_4605_;
v___y_4619_ = v_a_4606_;
goto v___jp_4612_;
}
}
}
}
}
}
else
{
lean_object* v_arg_4711_; 
lean_dec_ref(v___x_4685_);
v_arg_4711_ = lean_ctor_get(v___x_4683_, 1);
lean_inc_ref(v_arg_4711_);
lean_dec_ref(v___x_4683_);
v_val_4613_ = v_arg_4711_;
v___y_4614_ = v_a_4601_;
v___y_4615_ = v_a_4602_;
v___y_4616_ = v_a_4603_;
v___y_4617_ = v_a_4604_;
v___y_4618_ = v_a_4605_;
v___y_4619_ = v_a_4606_;
goto v___jp_4612_;
}
}
}
}
}
else
{
lean_object* v_a_4712_; lean_object* v___x_4714_; uint8_t v_isShared_4715_; uint8_t v_isSharedCheck_4719_; 
v_a_4712_ = lean_ctor_get(v___x_4677_, 0);
v_isSharedCheck_4719_ = !lean_is_exclusive(v___x_4677_);
if (v_isSharedCheck_4719_ == 0)
{
v___x_4714_ = v___x_4677_;
v_isShared_4715_ = v_isSharedCheck_4719_;
goto v_resetjp_4713_;
}
else
{
lean_inc(v_a_4712_);
lean_dec(v___x_4677_);
v___x_4714_ = lean_box(0);
v_isShared_4715_ = v_isSharedCheck_4719_;
goto v_resetjp_4713_;
}
v_resetjp_4713_:
{
lean_object* v___x_4717_; 
if (v_isShared_4715_ == 0)
{
v___x_4717_ = v___x_4714_;
goto v_reusejp_4716_;
}
else
{
lean_object* v_reuseFailAlloc_4718_; 
v_reuseFailAlloc_4718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4718_, 0, v_a_4712_);
v___x_4717_ = v_reuseFailAlloc_4718_;
goto v_reusejp_4716_;
}
v_reusejp_4716_:
{
return v___x_4717_;
}
}
}
v___jp_4608_:
{
lean_object* v___x_4609_; lean_object* v___x_4610_; 
v___x_4609_ = lean_box(0);
v___x_4610_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4610_, 0, v___x_4609_);
return v___x_4610_;
}
v___jp_4612_:
{
lean_object* v___x_4620_; 
v___x_4620_ = l_Lean_Meta_Sym_Arith_classifyModule_x3f(v_val_4613_, v___y_4614_, v___y_4615_, v___y_4616_, v___y_4617_, v___y_4618_, v___y_4619_);
if (lean_obj_tag(v___x_4620_) == 0)
{
lean_object* v_a_4621_; lean_object* v___x_4623_; uint8_t v_isShared_4624_; uint8_t v_isSharedCheck_4656_; 
v_a_4621_ = lean_ctor_get(v___x_4620_, 0);
v_isSharedCheck_4656_ = !lean_is_exclusive(v___x_4620_);
if (v_isSharedCheck_4656_ == 0)
{
v___x_4623_ = v___x_4620_;
v_isShared_4624_ = v_isSharedCheck_4656_;
goto v_resetjp_4622_;
}
else
{
lean_inc(v_a_4621_);
lean_dec(v___x_4620_);
v___x_4623_ = lean_box(0);
v_isShared_4624_ = v_isSharedCheck_4656_;
goto v_resetjp_4622_;
}
v_resetjp_4622_:
{
if (lean_obj_tag(v_a_4621_) == 1)
{
lean_object* v_val_4625_; lean_object* v___x_4627_; uint8_t v_isShared_4628_; uint8_t v_isSharedCheck_4651_; 
lean_del_object(v___x_4623_);
v_val_4625_ = lean_ctor_get(v_a_4621_, 0);
v_isSharedCheck_4651_ = !lean_is_exclusive(v_a_4621_);
if (v_isSharedCheck_4651_ == 0)
{
v___x_4627_ = v_a_4621_;
v_isShared_4628_ = v_isSharedCheck_4651_;
goto v_resetjp_4626_;
}
else
{
lean_inc(v_val_4625_);
lean_dec(v_a_4621_);
v___x_4627_ = lean_box(0);
v_isShared_4628_ = v_isSharedCheck_4651_;
goto v_resetjp_4626_;
}
v_resetjp_4626_:
{
lean_object* v___x_4629_; 
v___x_4629_ = l_Lean_Meta_Sym_Arith_getArithState___redArg(v___y_4615_, v___y_4618_);
if (lean_obj_tag(v___x_4629_) == 0)
{
lean_object* v_a_4630_; lean_object* v___x_4632_; uint8_t v_isShared_4633_; uint8_t v_isSharedCheck_4642_; 
v_a_4630_ = lean_ctor_get(v___x_4629_, 0);
v_isSharedCheck_4642_ = !lean_is_exclusive(v___x_4629_);
if (v_isSharedCheck_4642_ == 0)
{
v___x_4632_ = v___x_4629_;
v_isShared_4633_ = v_isSharedCheck_4642_;
goto v_resetjp_4631_;
}
else
{
lean_inc(v_a_4630_);
lean_dec(v___x_4629_);
v___x_4632_ = lean_box(0);
v_isShared_4633_ = v_isSharedCheck_4642_;
goto v_resetjp_4631_;
}
v_resetjp_4631_:
{
lean_object* v_modules_4634_; lean_object* v___x_4635_; lean_object* v___x_4637_; 
v_modules_4634_ = lean_ctor_get(v_a_4630_, 8);
lean_inc_ref(v_modules_4634_);
lean_dec(v_a_4630_);
v___x_4635_ = lean_array_get(v___x_4611_, v_modules_4634_, v_val_4625_);
lean_dec(v_val_4625_);
lean_dec_ref(v_modules_4634_);
if (v_isShared_4628_ == 0)
{
lean_ctor_set(v___x_4627_, 0, v___x_4635_);
v___x_4637_ = v___x_4627_;
goto v_reusejp_4636_;
}
else
{
lean_object* v_reuseFailAlloc_4641_; 
v_reuseFailAlloc_4641_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4641_, 0, v___x_4635_);
v___x_4637_ = v_reuseFailAlloc_4641_;
goto v_reusejp_4636_;
}
v_reusejp_4636_:
{
lean_object* v___x_4639_; 
if (v_isShared_4633_ == 0)
{
lean_ctor_set(v___x_4632_, 0, v___x_4637_);
v___x_4639_ = v___x_4632_;
goto v_reusejp_4638_;
}
else
{
lean_object* v_reuseFailAlloc_4640_; 
v_reuseFailAlloc_4640_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4640_, 0, v___x_4637_);
v___x_4639_ = v_reuseFailAlloc_4640_;
goto v_reusejp_4638_;
}
v_reusejp_4638_:
{
return v___x_4639_;
}
}
}
}
else
{
lean_object* v_a_4643_; lean_object* v___x_4645_; uint8_t v_isShared_4646_; uint8_t v_isSharedCheck_4650_; 
lean_del_object(v___x_4627_);
lean_dec(v_val_4625_);
v_a_4643_ = lean_ctor_get(v___x_4629_, 0);
v_isSharedCheck_4650_ = !lean_is_exclusive(v___x_4629_);
if (v_isSharedCheck_4650_ == 0)
{
v___x_4645_ = v___x_4629_;
v_isShared_4646_ = v_isSharedCheck_4650_;
goto v_resetjp_4644_;
}
else
{
lean_inc(v_a_4643_);
lean_dec(v___x_4629_);
v___x_4645_ = lean_box(0);
v_isShared_4646_ = v_isSharedCheck_4650_;
goto v_resetjp_4644_;
}
v_resetjp_4644_:
{
lean_object* v___x_4648_; 
if (v_isShared_4646_ == 0)
{
v___x_4648_ = v___x_4645_;
goto v_reusejp_4647_;
}
else
{
lean_object* v_reuseFailAlloc_4649_; 
v_reuseFailAlloc_4649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4649_, 0, v_a_4643_);
v___x_4648_ = v_reuseFailAlloc_4649_;
goto v_reusejp_4647_;
}
v_reusejp_4647_:
{
return v___x_4648_;
}
}
}
}
}
else
{
lean_object* v___x_4652_; lean_object* v___x_4654_; 
lean_dec(v_a_4621_);
v___x_4652_ = lean_box(0);
if (v_isShared_4624_ == 0)
{
lean_ctor_set(v___x_4623_, 0, v___x_4652_);
v___x_4654_ = v___x_4623_;
goto v_reusejp_4653_;
}
else
{
lean_object* v_reuseFailAlloc_4655_; 
v_reuseFailAlloc_4655_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4655_, 0, v___x_4652_);
v___x_4654_ = v_reuseFailAlloc_4655_;
goto v_reusejp_4653_;
}
v_reusejp_4653_:
{
return v___x_4654_;
}
}
}
}
else
{
lean_object* v_a_4657_; lean_object* v___x_4659_; uint8_t v_isShared_4660_; uint8_t v_isSharedCheck_4664_; 
v_a_4657_ = lean_ctor_get(v___x_4620_, 0);
v_isSharedCheck_4664_ = !lean_is_exclusive(v___x_4620_);
if (v_isSharedCheck_4664_ == 0)
{
v___x_4659_ = v___x_4620_;
v_isShared_4660_ = v_isSharedCheck_4664_;
goto v_resetjp_4658_;
}
else
{
lean_inc(v_a_4657_);
lean_dec(v___x_4620_);
v___x_4659_ = lean_box(0);
v_isShared_4660_ = v_isSharedCheck_4664_;
goto v_resetjp_4658_;
}
v_resetjp_4658_:
{
lean_object* v___x_4662_; 
if (v_isShared_4660_ == 0)
{
v___x_4662_ = v___x_4659_;
goto v_reusejp_4661_;
}
else
{
lean_object* v_reuseFailAlloc_4663_; 
v_reuseFailAlloc_4663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4663_, 0, v_a_4657_);
v___x_4662_ = v_reuseFailAlloc_4663_;
goto v_reusejp_4661_;
}
v_reusejp_4661_:
{
return v___x_4662_;
}
}
}
}
v___jp_4665_:
{
lean_object* v___x_4675_; 
v___x_4675_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_00_u03b1_4666_, v_00_u03b2_4667_, v_00_u03b3_4668_);
lean_dec_ref(v_00_u03b3_4668_);
lean_dec_ref(v_00_u03b2_4667_);
if (lean_obj_tag(v___x_4675_) == 1)
{
lean_object* v_val_4676_; 
v_val_4676_ = lean_ctor_get(v___x_4675_, 0);
lean_inc(v_val_4676_);
lean_dec_ref_known(v___x_4675_, 1);
v_val_4613_ = v_val_4676_;
v___y_4614_ = v___y_4669_;
v___y_4615_ = v___y_4670_;
v___y_4616_ = v___y_4671_;
v___y_4617_ = v___y_4672_;
v___y_4618_ = v___y_4673_;
v___y_4619_ = v___y_4674_;
goto v___jp_4612_;
}
else
{
lean_dec(v___x_4675_);
goto v___jp_4608_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f___boxed(lean_object* v_e_4720_, lean_object* v_a_4721_, lean_object* v_a_4722_, lean_object* v_a_4723_, lean_object* v_a_4724_, lean_object* v_a_4725_, lean_object* v_a_4726_, lean_object* v_a_4727_){
_start:
{
lean_object* v_res_4728_; 
v_res_4728_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f(v_e_4720_, v_a_4721_, v_a_4722_, v_a_4723_, v_a_4724_, v_a_4725_, v_a_4726_);
lean_dec(v_a_4726_);
lean_dec_ref(v_a_4725_);
lean_dec(v_a_4724_);
lean_dec_ref(v_a_4723_);
lean_dec(v_a_4722_);
lean_dec_ref(v_a_4721_);
return v_res_4728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__0(lean_object* v_inst_4729_, lean_object* v_inst_4730_, lean_object* v_inst_4731_, lean_object* v_e_4732_, lean_object* v_n_4733_, lean_object* v___y_4734_, lean_object* v___y_4735_){
_start:
{
lean_object* v___x_4736_; 
v___x_4736_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_4729_, v_inst_4730_, v_inst_4731_, v_e_4732_, v_n_4733_, v___y_4734_, v___y_4735_);
return v___x_4736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__0___boxed(lean_object* v_inst_4737_, lean_object* v_inst_4738_, lean_object* v_inst_4739_, lean_object* v_e_4740_, lean_object* v_n_4741_, lean_object* v___y_4742_, lean_object* v___y_4743_){
_start:
{
lean_object* v_res_4744_; 
v_res_4744_ = l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__0(v_inst_4737_, v_inst_4738_, v_inst_4739_, v_e_4740_, v_n_4741_, v___y_4742_, v___y_4743_);
lean_dec_ref(v___y_4742_);
return v_res_4744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__1(lean_object* v_inst_4745_, lean_object* v_inst_4746_, lean_object* v_inst_4747_, lean_object* v_simpAtom_4748_, lean_object* v_e_4749_, lean_object* v___x_4750_, lean_object* v___f_4751_, lean_object* v_toPure_4752_, lean_object* v_____x_4753_){
_start:
{
if (lean_obj_tag(v_____x_4753_) == 1)
{
lean_object* v_val_4754_; lean_object* v___x_4755_; lean_object* v___x_4756_; lean_object* v___x_4757_; 
lean_dec(v_toPure_4752_);
v_val_4754_ = lean_ctor_get(v_____x_4753_, 0);
lean_inc(v_val_4754_);
lean_dec_ref_known(v_____x_4753_, 1);
lean_inc(v_inst_4747_);
lean_inc_ref(v_inst_4745_);
v___x_4755_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___boxed), 8, 6);
lean_closure_set(v___x_4755_, 0, lean_box(0));
lean_closure_set(v___x_4755_, 1, v_inst_4745_);
lean_closure_set(v___x_4755_, 2, v_inst_4746_);
lean_closure_set(v___x_4755_, 3, v_inst_4747_);
lean_closure_set(v___x_4755_, 4, v_simpAtom_4748_);
lean_closure_set(v___x_4755_, 5, v_e_4749_);
v___x_4756_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_4756_, 0, lean_box(0));
lean_closure_set(v___x_4756_, 1, lean_box(0));
lean_closure_set(v___x_4756_, 2, v___x_4750_);
lean_closure_set(v___x_4756_, 3, lean_box(0));
lean_closure_set(v___x_4756_, 4, lean_box(0));
lean_closure_set(v___x_4756_, 5, v___x_4755_);
lean_closure_set(v___x_4756_, 6, v___f_4751_);
v___x_4757_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg(v_inst_4745_, v_inst_4747_, v_val_4754_, v___x_4756_);
return v___x_4757_;
}
else
{
lean_object* v___x_4758_; lean_object* v___x_4759_; 
lean_dec(v_____x_4753_);
lean_dec(v___f_4751_);
lean_dec_ref(v___x_4750_);
lean_dec_ref(v_e_4749_);
lean_dec(v_simpAtom_4748_);
lean_dec(v_inst_4747_);
lean_dec(v_inst_4746_);
lean_dec_ref(v_inst_4745_);
v___x_4758_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__0));
v___x_4759_ = lean_apply_2(v_toPure_4752_, lean_box(0), v___x_4758_);
return v___x_4759_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg(lean_object* v_inst_4760_, lean_object* v_inst_4761_, lean_object* v_inst_4762_, lean_object* v_e_4763_, lean_object* v_simpAtom_4764_){
_start:
{
lean_object* v_toApplicative_4765_; lean_object* v_toBind_4766_; lean_object* v___f_4767_; lean_object* v___f_4768_; lean_object* v___f_4769_; lean_object* v___f_4770_; lean_object* v___x_4771_; lean_object* v___x_4772_; lean_object* v___x_4773_; lean_object* v___x_4774_; lean_object* v___x_4775_; lean_object* v___x_4776_; lean_object* v_toPure_4777_; lean_object* v___f_4778_; lean_object* v___x_4779_; lean_object* v___x_4780_; lean_object* v___f_4781_; lean_object* v___x_4782_; 
v_toApplicative_4765_ = lean_ctor_get(v_inst_4760_, 0);
v_toBind_4766_ = lean_ctor_get(v_inst_4760_, 1);
lean_inc(v_toBind_4766_);
lean_inc_ref_n(v_inst_4760_, 8);
v___f_4767_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4767_, 0, v_inst_4760_);
v___f_4768_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4768_, 0, v_inst_4760_);
v___f_4769_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_4769_, 0, v_inst_4760_);
v___f_4770_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_4770_, 0, v_inst_4760_);
v___x_4771_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_4771_, 0, lean_box(0));
lean_closure_set(v___x_4771_, 1, lean_box(0));
lean_closure_set(v___x_4771_, 2, v_inst_4760_);
v___x_4772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4772_, 0, v___x_4771_);
lean_ctor_set(v___x_4772_, 1, v___f_4767_);
v___x_4773_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_4773_, 0, lean_box(0));
lean_closure_set(v___x_4773_, 1, lean_box(0));
lean_closure_set(v___x_4773_, 2, v_inst_4760_);
v___x_4774_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4774_, 0, v___x_4772_);
lean_ctor_set(v___x_4774_, 1, v___x_4773_);
lean_ctor_set(v___x_4774_, 2, v___f_4768_);
lean_ctor_set(v___x_4774_, 3, v___f_4769_);
lean_ctor_set(v___x_4774_, 4, v___f_4770_);
v___x_4775_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_4775_, 0, lean_box(0));
lean_closure_set(v___x_4775_, 1, lean_box(0));
lean_closure_set(v___x_4775_, 2, v_inst_4760_);
v___x_4776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4776_, 0, v___x_4774_);
lean_ctor_set(v___x_4776_, 1, v___x_4775_);
v_toPure_4777_ = lean_ctor_get(v_toApplicative_4765_, 1);
lean_inc(v_toPure_4777_);
lean_inc_ref_n(v_e_4763_, 2);
lean_inc(v_inst_4762_);
lean_inc_n(v_inst_4761_, 2);
v___f_4778_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__0___boxed), 7, 4);
lean_closure_set(v___f_4778_, 0, v_inst_4760_);
lean_closure_set(v___f_4778_, 1, v_inst_4761_);
lean_closure_set(v___f_4778_, 2, v_inst_4762_);
lean_closure_set(v___f_4778_, 3, v_e_4763_);
v___x_4779_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f___boxed), 8, 1);
lean_closure_set(v___x_4779_, 0, v_e_4763_);
v___x_4780_ = lean_apply_2(v_inst_4761_, lean_box(0), v___x_4779_);
v___f_4781_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__1), 9, 8);
lean_closure_set(v___f_4781_, 0, v_inst_4760_);
lean_closure_set(v___f_4781_, 1, v_inst_4761_);
lean_closure_set(v___f_4781_, 2, v_inst_4762_);
lean_closure_set(v___f_4781_, 3, v_simpAtom_4764_);
lean_closure_set(v___f_4781_, 4, v_e_4763_);
lean_closure_set(v___f_4781_, 5, v___x_4776_);
lean_closure_set(v___f_4781_, 6, v___f_4778_);
lean_closure_set(v___f_4781_, 7, v_toPure_4777_);
v___x_4782_ = lean_apply_4(v_toBind_4766_, lean_box(0), lean_box(0), v___x_4780_, v___f_4781_);
return v___x_4782_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f(lean_object* v_m_4783_, lean_object* v_inst_4784_, lean_object* v_inst_4785_, lean_object* v_inst_4786_, lean_object* v_e_4787_, lean_object* v_simpAtom_4788_){
_start:
{
lean_object* v___x_4789_; 
v___x_4789_ = l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg(v_inst_4784_, v_inst_4785_, v_inst_4786_, v_e_4787_, v_simpAtom_4788_);
return v___x_4789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__0(lean_object* v_e_4790_, lean_object* v_toPure_4791_, lean_object* v_h_4792_, lean_object* v___y_4793_, lean_object* v___y_4794_){
_start:
{
lean_object* v___x_4795_; lean_object* v___x_4796_; lean_object* v___x_4797_; lean_object* v___x_4798_; 
v___x_4795_ = l_Lean_Meta_mkExpectedPropHint(v_h_4792_, v_e_4790_);
v___x_4796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4796_, 0, v___x_4795_);
v___x_4797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4797_, 0, v___x_4796_);
lean_ctor_set(v___x_4797_, 1, v___y_4794_);
v___x_4798_ = lean_apply_2(v_toPure_4791_, lean_box(0), v___x_4797_);
return v___x_4798_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__0___boxed(lean_object* v_e_4799_, lean_object* v_toPure_4800_, lean_object* v_h_4801_, lean_object* v___y_4802_, lean_object* v___y_4803_){
_start:
{
lean_object* v_res_4804_; 
v_res_4804_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__0(v_e_4799_, v_toPure_4800_, v_h_4801_, v___y_4802_, v___y_4803_);
lean_dec_ref(v___y_4802_);
return v_res_4804_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2(lean_object* v___f_4805_, lean_object* v___y_4806_, lean_object* v_____x_4807_){
_start:
{
lean_object* v_fst_4808_; lean_object* v_snd_4809_; lean_object* v___x_4810_; 
v_fst_4808_ = lean_ctor_get(v_____x_4807_, 0);
lean_inc(v_fst_4808_);
v_snd_4809_ = lean_ctor_get(v_____x_4807_, 1);
lean_inc(v_snd_4809_);
lean_dec_ref(v_____x_4807_);
lean_inc_ref(v___y_4806_);
v___x_4810_ = lean_apply_3(v___f_4805_, v_fst_4808_, v___y_4806_, v_snd_4809_);
return v___x_4810_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2___boxed(lean_object* v___f_4811_, lean_object* v___y_4812_, lean_object* v_____x_4813_){
_start:
{
lean_object* v_res_4814_; 
v_res_4814_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2(v___f_4811_, v___y_4812_, v_____x_4813_);
lean_dec_ref(v___y_4812_);
return v_res_4814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__1(lean_object* v___y_4815_, lean_object* v_toPure_4816_, lean_object* v_a_4817_){
_start:
{
lean_object* v___x_4818_; lean_object* v___x_4819_; 
v___x_4818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4818_, 0, v_a_4817_);
lean_ctor_set(v___x_4818_, 1, v___y_4815_);
v___x_4819_ = lean_apply_2(v_toPure_4816_, lean_box(0), v___x_4818_);
return v___x_4819_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4(lean_object* v_r_4821_, lean_object* v___f_4822_, lean_object* v_toPure_4823_, lean_object* v_toBind_4824_, lean_object* v_mod_4825_, lean_object* v___x_4826_, lean_object* v_arg_4827_, lean_object* v_arg_4828_, lean_object* v___x_4829_, lean_object* v_arg_4830_, lean_object* v_inst_4831_, lean_object* v_h_4832_, lean_object* v___y_4833_, lean_object* v___y_4834_){
_start:
{
if (lean_obj_tag(v_r_4821_) == 0)
{
lean_object* v___f_4835_; lean_object* v___x_4836_; lean_object* v___x_4837_; lean_object* v___x_4838_; 
lean_dec_ref_known(v_r_4821_, 0);
lean_dec(v_inst_4831_);
lean_dec_ref(v_arg_4830_);
lean_dec_ref(v___x_4829_);
lean_dec_ref(v_arg_4828_);
lean_dec_ref(v_arg_4827_);
lean_dec_ref(v___x_4826_);
lean_dec_ref(v_mod_4825_);
lean_inc_ref(v___y_4833_);
v___f_4835_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_4835_, 0, v___f_4822_);
lean_closure_set(v___f_4835_, 1, v___y_4833_);
v___x_4836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4836_, 0, v_h_4832_);
lean_ctor_set(v___x_4836_, 1, v___y_4834_);
v___x_4837_ = lean_apply_2(v_toPure_4823_, lean_box(0), v___x_4836_);
v___x_4838_ = lean_apply_4(v_toBind_4824_, lean_box(0), lean_box(0), v___x_4837_, v___f_4835_);
return v___x_4838_;
}
else
{
lean_object* v_proof_4839_; lean_object* v_u_4840_; lean_object* v___f_4841_; lean_object* v___f_4842_; lean_object* v___x_4843_; lean_object* v___x_4844_; lean_object* v___x_4845_; lean_object* v___x_4846_; lean_object* v___x_4847_; lean_object* v___x_4848_; lean_object* v___x_4849_; lean_object* v___x_4850_; lean_object* v___x_4851_; lean_object* v___x_4852_; lean_object* v___x_4853_; 
v_proof_4839_ = lean_ctor_get(v_r_4821_, 1);
lean_inc_ref(v_proof_4839_);
lean_dec_ref_known(v_r_4821_, 2);
v_u_4840_ = lean_ctor_get(v_mod_4825_, 2);
lean_inc(v_u_4840_);
lean_dec_ref(v_mod_4825_);
v___f_4841_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__1), 3, 2);
lean_closure_set(v___f_4841_, 0, v___y_4834_);
lean_closure_set(v___f_4841_, 1, v_toPure_4823_);
lean_inc_ref(v___y_4833_);
v___f_4842_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_4842_, 0, v___f_4822_);
lean_closure_set(v___f_4842_, 1, v___y_4833_);
v___x_4843_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4___closed__0));
v___x_4844_ = l_Lean_Name_mkStr2(v___x_4826_, v___x_4843_);
v___x_4845_ = l_Lean_Level_succ___override(v_u_4840_);
v___x_4846_ = lean_box(0);
v___x_4847_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4847_, 0, v___x_4845_);
lean_ctor_set(v___x_4847_, 1, v___x_4846_);
v___x_4848_ = l_Lean_mkConst(v___x_4844_, v___x_4847_);
lean_inc_ref(v___x_4829_);
lean_inc_ref(v_arg_4828_);
v___x_4849_ = l_Lean_mkApp4(v___x_4848_, v_arg_4827_, v_arg_4828_, v___x_4829_, v_proof_4839_);
v___x_4850_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkEqTrans___boxed), 12, 5);
lean_closure_set(v___x_4850_, 0, v_arg_4830_);
lean_closure_set(v___x_4850_, 1, v___x_4829_);
lean_closure_set(v___x_4850_, 2, v_h_4832_);
lean_closure_set(v___x_4850_, 3, v_arg_4828_);
lean_closure_set(v___x_4850_, 4, v___x_4849_);
v___x_4851_ = lean_apply_2(v_inst_4831_, lean_box(0), v___x_4850_);
lean_inc(v_toBind_4824_);
v___x_4852_ = lean_apply_4(v_toBind_4824_, lean_box(0), lean_box(0), v___x_4851_, v___f_4841_);
v___x_4853_ = lean_apply_4(v_toBind_4824_, lean_box(0), lean_box(0), v___x_4852_, v___f_4842_);
return v___x_4853_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4___boxed(lean_object* v_r_4854_, lean_object* v___f_4855_, lean_object* v_toPure_4856_, lean_object* v_toBind_4857_, lean_object* v_mod_4858_, lean_object* v___x_4859_, lean_object* v_arg_4860_, lean_object* v_arg_4861_, lean_object* v___x_4862_, lean_object* v_arg_4863_, lean_object* v_inst_4864_, lean_object* v_h_4865_, lean_object* v___y_4866_, lean_object* v___y_4867_){
_start:
{
lean_object* v_res_4868_; 
v_res_4868_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4(v_r_4854_, v___f_4855_, v_toPure_4856_, v_toBind_4857_, v_mod_4858_, v___x_4859_, v_arg_4860_, v_arg_4861_, v___x_4862_, v_arg_4863_, v_inst_4864_, v_h_4865_, v___y_4866_, v___y_4867_);
lean_dec_ref(v___y_4866_);
return v_res_4868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__7(lean_object* v_r_4869_, lean_object* v_toPure_4870_, lean_object* v_toBind_4871_, lean_object* v___f_4872_, lean_object* v_arg_4873_, lean_object* v___x_4874_, lean_object* v___x_4875_, lean_object* v_inst_4876_, lean_object* v___f_4877_, lean_object* v_____x_4878_){
_start:
{
if (lean_obj_tag(v_r_4869_) == 0)
{
lean_object* v___x_4879_; lean_object* v___x_4880_; 
lean_dec_ref_known(v_r_4869_, 0);
lean_dec(v___f_4877_);
lean_dec(v_inst_4876_);
lean_dec_ref(v___x_4875_);
lean_dec_ref(v___x_4874_);
lean_dec_ref(v_arg_4873_);
v___x_4879_ = lean_apply_2(v_toPure_4870_, lean_box(0), v_____x_4878_);
v___x_4880_ = lean_apply_4(v_toBind_4871_, lean_box(0), lean_box(0), v___x_4879_, v___f_4872_);
return v___x_4880_;
}
else
{
lean_object* v_fst_4881_; lean_object* v_snd_4882_; lean_object* v_proof_4883_; lean_object* v___f_4884_; lean_object* v___x_4885_; lean_object* v___x_4886_; lean_object* v___x_4887_; lean_object* v___x_4888_; 
lean_dec(v___f_4872_);
v_fst_4881_ = lean_ctor_get(v_____x_4878_, 0);
lean_inc(v_fst_4881_);
v_snd_4882_ = lean_ctor_get(v_____x_4878_, 1);
lean_inc(v_snd_4882_);
lean_dec_ref(v_____x_4878_);
v_proof_4883_ = lean_ctor_get(v_r_4869_, 1);
lean_inc_ref(v_proof_4883_);
lean_dec_ref_known(v_r_4869_, 2);
v___f_4884_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_4884_, 0, v_snd_4882_);
lean_closure_set(v___f_4884_, 1, v_toPure_4870_);
v___x_4885_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkEqTrans___boxed), 12, 5);
lean_closure_set(v___x_4885_, 0, v_arg_4873_);
lean_closure_set(v___x_4885_, 1, v___x_4874_);
lean_closure_set(v___x_4885_, 2, v_proof_4883_);
lean_closure_set(v___x_4885_, 3, v___x_4875_);
lean_closure_set(v___x_4885_, 4, v_fst_4881_);
v___x_4886_ = lean_apply_2(v_inst_4876_, lean_box(0), v___x_4885_);
lean_inc(v_toBind_4871_);
v___x_4887_ = lean_apply_4(v_toBind_4871_, lean_box(0), lean_box(0), v___x_4886_, v___f_4884_);
v___x_4888_ = lean_apply_4(v_toBind_4871_, lean_box(0), lean_box(0), v___x_4887_, v___f_4877_);
return v___x_4888_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__3(lean_object* v_p_4889_, lean_object* v_p_4890_, lean_object* v_toPure_4891_, lean_object* v_re_4892_, lean_object* v_re_4893_, lean_object* v_arg_4894_, lean_object* v_r_4895_, lean_object* v_arg_4896_, lean_object* v_r_4897_, lean_object* v___f_4898_, lean_object* v_toBind_4899_, lean_object* v_mod_4900_, lean_object* v___x_4901_, lean_object* v_arg_4902_, lean_object* v_inst_4903_, lean_object* v___y_4904_, lean_object* v_inst_4905_, lean_object* v_____x_4906_){
_start:
{
lean_object* v_fst_4907_; lean_object* v_snd_4908_; lean_object* v_fst_4909_; lean_object* v_snd_4910_; lean_object* v___x_4912_; uint8_t v_isShared_4913_; uint8_t v_isSharedCheck_4934_; 
v_fst_4907_ = lean_ctor_get(v_____x_4906_, 0);
lean_inc(v_fst_4907_);
v_snd_4908_ = lean_ctor_get(v_____x_4906_, 1);
lean_inc(v_snd_4908_);
lean_dec_ref(v_____x_4906_);
v_fst_4909_ = lean_ctor_get(v_fst_4907_, 0);
v_snd_4910_ = lean_ctor_get(v_fst_4907_, 1);
v_isSharedCheck_4934_ = !lean_is_exclusive(v_fst_4907_);
if (v_isSharedCheck_4934_ == 0)
{
v___x_4912_ = v_fst_4907_;
v_isShared_4913_ = v_isSharedCheck_4934_;
goto v_resetjp_4911_;
}
else
{
lean_inc(v_snd_4910_);
lean_inc(v_fst_4909_);
lean_dec(v_fst_4907_);
v___x_4912_ = lean_box(0);
v_isShared_4913_ = v_isSharedCheck_4934_;
goto v_resetjp_4911_;
}
v_resetjp_4911_:
{
lean_object* v___x_4914_; lean_object* v___x_4915_; uint8_t v___x_4916_; 
v___x_4914_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(v_p_4889_, v_fst_4909_);
v___x_4915_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(v_p_4890_, v_fst_4909_);
v___x_4916_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_4914_, v___x_4915_);
lean_dec(v___x_4915_);
lean_dec(v___x_4914_);
if (v___x_4916_ == 0)
{
lean_object* v___x_4917_; lean_object* v___x_4919_; 
lean_dec(v_snd_4910_);
lean_dec(v_fst_4909_);
lean_dec(v_inst_4905_);
lean_dec(v_inst_4903_);
lean_dec_ref(v_arg_4902_);
lean_dec_ref(v___x_4901_);
lean_dec_ref(v_mod_4900_);
lean_dec(v_toBind_4899_);
lean_dec(v___f_4898_);
lean_dec_ref(v_r_4897_);
lean_dec_ref(v_arg_4896_);
lean_dec_ref(v_r_4895_);
lean_dec_ref(v_arg_4894_);
lean_dec(v_re_4893_);
lean_dec(v_re_4892_);
v___x_4917_ = lean_box(0);
if (v_isShared_4913_ == 0)
{
lean_ctor_set(v___x_4912_, 1, v_snd_4908_);
lean_ctor_set(v___x_4912_, 0, v___x_4917_);
v___x_4919_ = v___x_4912_;
goto v_reusejp_4918_;
}
else
{
lean_object* v_reuseFailAlloc_4921_; 
v_reuseFailAlloc_4921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4921_, 0, v___x_4917_);
lean_ctor_set(v_reuseFailAlloc_4921_, 1, v_snd_4908_);
v___x_4919_ = v_reuseFailAlloc_4921_;
goto v_reusejp_4918_;
}
v_reusejp_4918_:
{
lean_object* v___x_4920_; 
v___x_4920_ = lean_apply_2(v_toPure_4891_, lean_box(0), v___x_4919_);
return v___x_4920_;
}
}
else
{
lean_object* v___f_4922_; lean_object* v___x_4923_; lean_object* v___x_4924_; lean_object* v___x_4925_; lean_object* v___x_4926_; lean_object* v___f_4927_; lean_object* v___f_4928_; lean_object* v___f_4929_; lean_object* v___x_4930_; lean_object* v___x_4931_; lean_object* v___x_4932_; lean_object* v___x_4933_; 
lean_del_object(v___x_4912_);
lean_inc_n(v_toPure_4891_, 2);
v___f_4922_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_4922_, 0, v_snd_4908_);
lean_closure_set(v___f_4922_, 1, v_toPure_4891_);
v___x_4923_ = l_Lean_Grind_Linarith_Expr_renameVars(v_re_4892_, v_fst_4909_);
v___x_4924_ = l_Lean_Grind_Linarith_Expr_renameVars(v_re_4893_, v_fst_4909_);
lean_dec(v_fst_4909_);
v___x_4925_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_arg_4894_, v_r_4895_);
v___x_4926_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_arg_4896_, v_r_4897_);
lean_inc(v_inst_4903_);
lean_inc_ref(v_arg_4894_);
lean_inc_ref_n(v___x_4926_, 2);
lean_inc_ref(v_mod_4900_);
lean_inc_n(v_toBind_4899_, 3);
v___f_4927_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4___boxed), 14, 11);
lean_closure_set(v___f_4927_, 0, v_r_4897_);
lean_closure_set(v___f_4927_, 1, v___f_4898_);
lean_closure_set(v___f_4927_, 2, v_toPure_4891_);
lean_closure_set(v___f_4927_, 3, v_toBind_4899_);
lean_closure_set(v___f_4927_, 4, v_mod_4900_);
lean_closure_set(v___f_4927_, 5, v___x_4901_);
lean_closure_set(v___f_4927_, 6, v_arg_4902_);
lean_closure_set(v___f_4927_, 7, v_arg_4896_);
lean_closure_set(v___f_4927_, 8, v___x_4926_);
lean_closure_set(v___f_4927_, 9, v_arg_4894_);
lean_closure_set(v___f_4927_, 10, v_inst_4903_);
lean_inc_ref(v___y_4904_);
v___f_4928_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_4928_, 0, v___f_4927_);
lean_closure_set(v___f_4928_, 1, v___y_4904_);
lean_inc_ref(v___x_4925_);
lean_inc_ref(v___f_4928_);
v___f_4929_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__7), 10, 9);
lean_closure_set(v___f_4929_, 0, v_r_4895_);
lean_closure_set(v___f_4929_, 1, v_toPure_4891_);
lean_closure_set(v___f_4929_, 2, v_toBind_4899_);
lean_closure_set(v___f_4929_, 3, v___f_4928_);
lean_closure_set(v___f_4929_, 4, v_arg_4894_);
lean_closure_set(v___f_4929_, 5, v___x_4925_);
lean_closure_set(v___f_4929_, 6, v___x_4926_);
lean_closure_set(v___f_4929_, 7, v_inst_4903_);
lean_closure_set(v___f_4929_, 8, v___f_4928_);
v___x_4930_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___boxed), 11, 6);
lean_closure_set(v___x_4930_, 0, v_mod_4900_);
lean_closure_set(v___x_4930_, 1, v_snd_4910_);
lean_closure_set(v___x_4930_, 2, v___x_4925_);
lean_closure_set(v___x_4930_, 3, v___x_4926_);
lean_closure_set(v___x_4930_, 4, v___x_4923_);
lean_closure_set(v___x_4930_, 5, v___x_4924_);
v___x_4931_ = lean_apply_2(v_inst_4905_, lean_box(0), v___x_4930_);
v___x_4932_ = lean_apply_4(v_toBind_4899_, lean_box(0), lean_box(0), v___x_4931_, v___f_4922_);
v___x_4933_ = lean_apply_4(v_toBind_4899_, lean_box(0), lean_box(0), v___x_4932_, v___f_4929_);
return v___x_4933_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__3___boxed(lean_object** _args){
lean_object* v_p_4935_ = _args[0];
lean_object* v_p_4936_ = _args[1];
lean_object* v_toPure_4937_ = _args[2];
lean_object* v_re_4938_ = _args[3];
lean_object* v_re_4939_ = _args[4];
lean_object* v_arg_4940_ = _args[5];
lean_object* v_r_4941_ = _args[6];
lean_object* v_arg_4942_ = _args[7];
lean_object* v_r_4943_ = _args[8];
lean_object* v___f_4944_ = _args[9];
lean_object* v_toBind_4945_ = _args[10];
lean_object* v_mod_4946_ = _args[11];
lean_object* v___x_4947_ = _args[12];
lean_object* v_arg_4948_ = _args[13];
lean_object* v_inst_4949_ = _args[14];
lean_object* v___y_4950_ = _args[15];
lean_object* v_inst_4951_ = _args[16];
lean_object* v_____x_4952_ = _args[17];
_start:
{
lean_object* v_res_4953_; 
v_res_4953_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__3(v_p_4935_, v_p_4936_, v_toPure_4937_, v_re_4938_, v_re_4939_, v_arg_4940_, v_r_4941_, v_arg_4942_, v_r_4943_, v___f_4944_, v_toBind_4945_, v_mod_4946_, v___x_4947_, v_arg_4948_, v_inst_4949_, v___y_4950_, v_inst_4951_, v_____x_4952_);
lean_dec_ref(v___y_4950_);
lean_dec(v_p_4936_);
lean_dec(v_p_4935_);
return v_res_4953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__5(lean_object* v_nl_4954_, lean_object* v_toPure_4955_, lean_object* v_arg_4956_, lean_object* v_arg_4957_, lean_object* v___f_4958_, lean_object* v_toBind_4959_, lean_object* v_mod_4960_, lean_object* v___x_4961_, lean_object* v_arg_4962_, lean_object* v_inst_4963_, lean_object* v___y_4964_, lean_object* v_inst_4965_, lean_object* v_inst_4966_, lean_object* v_____x_4967_){
_start:
{
lean_object* v_fst_4968_; lean_object* v_snd_4969_; lean_object* v___x_4971_; uint8_t v_isShared_4972_; uint8_t v_isSharedCheck_4985_; 
v_fst_4968_ = lean_ctor_get(v_____x_4967_, 0);
v_snd_4969_ = lean_ctor_get(v_____x_4967_, 1);
v_isSharedCheck_4985_ = !lean_is_exclusive(v_____x_4967_);
if (v_isSharedCheck_4985_ == 0)
{
v___x_4971_ = v_____x_4967_;
v_isShared_4972_ = v_isSharedCheck_4985_;
goto v_resetjp_4970_;
}
else
{
lean_inc(v_snd_4969_);
lean_inc(v_fst_4968_);
lean_dec(v_____x_4967_);
v___x_4971_ = lean_box(0);
v_isShared_4972_ = v_isSharedCheck_4985_;
goto v_resetjp_4970_;
}
v_resetjp_4970_:
{
lean_object* v_r_4973_; lean_object* v_re_4974_; lean_object* v_p_4975_; lean_object* v_r_4976_; lean_object* v_re_4977_; lean_object* v_p_4978_; lean_object* v___f_4979_; lean_object* v___x_4981_; 
v_r_4973_ = lean_ctor_get(v_nl_4954_, 0);
lean_inc_ref(v_r_4973_);
v_re_4974_ = lean_ctor_get(v_nl_4954_, 1);
lean_inc_n(v_re_4974_, 2);
v_p_4975_ = lean_ctor_get(v_nl_4954_, 2);
lean_inc(v_p_4975_);
lean_dec_ref(v_nl_4954_);
v_r_4976_ = lean_ctor_get(v_fst_4968_, 0);
lean_inc_ref(v_r_4976_);
v_re_4977_ = lean_ctor_get(v_fst_4968_, 1);
lean_inc_n(v_re_4977_, 2);
v_p_4978_ = lean_ctor_get(v_fst_4968_, 2);
lean_inc(v_p_4978_);
lean_dec(v_fst_4968_);
lean_inc_ref(v___y_4964_);
lean_inc(v_toBind_4959_);
v___f_4979_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__3___boxed), 18, 17);
lean_closure_set(v___f_4979_, 0, v_p_4975_);
lean_closure_set(v___f_4979_, 1, v_p_4978_);
lean_closure_set(v___f_4979_, 2, v_toPure_4955_);
lean_closure_set(v___f_4979_, 3, v_re_4974_);
lean_closure_set(v___f_4979_, 4, v_re_4977_);
lean_closure_set(v___f_4979_, 5, v_arg_4956_);
lean_closure_set(v___f_4979_, 6, v_r_4973_);
lean_closure_set(v___f_4979_, 7, v_arg_4957_);
lean_closure_set(v___f_4979_, 8, v_r_4976_);
lean_closure_set(v___f_4979_, 9, v___f_4958_);
lean_closure_set(v___f_4979_, 10, v_toBind_4959_);
lean_closure_set(v___f_4979_, 11, v_mod_4960_);
lean_closure_set(v___f_4979_, 12, v___x_4961_);
lean_closure_set(v___f_4979_, 13, v_arg_4962_);
lean_closure_set(v___f_4979_, 14, v_inst_4963_);
lean_closure_set(v___f_4979_, 15, v___y_4964_);
lean_closure_set(v___f_4979_, 16, v_inst_4965_);
if (v_isShared_4972_ == 0)
{
lean_ctor_set_tag(v___x_4971_, 2);
lean_ctor_set(v___x_4971_, 1, v_re_4977_);
lean_ctor_set(v___x_4971_, 0, v_re_4974_);
v___x_4981_ = v___x_4971_;
goto v_reusejp_4980_;
}
else
{
lean_object* v_reuseFailAlloc_4984_; 
v_reuseFailAlloc_4984_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4984_, 0, v_re_4974_);
lean_ctor_set(v_reuseFailAlloc_4984_, 1, v_re_4977_);
v___x_4981_ = v_reuseFailAlloc_4984_;
goto v_reusejp_4980_;
}
v_reusejp_4980_:
{
lean_object* v___x_4982_; lean_object* v___x_4983_; 
v___x_4982_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg(v_inst_4966_, v___x_4981_, v_snd_4969_);
v___x_4983_ = lean_apply_4(v_toBind_4959_, lean_box(0), lean_box(0), v___x_4982_, v___f_4979_);
return v___x_4983_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__5___boxed(lean_object* v_nl_4986_, lean_object* v_toPure_4987_, lean_object* v_arg_4988_, lean_object* v_arg_4989_, lean_object* v___f_4990_, lean_object* v_toBind_4991_, lean_object* v_mod_4992_, lean_object* v___x_4993_, lean_object* v_arg_4994_, lean_object* v_inst_4995_, lean_object* v___y_4996_, lean_object* v_inst_4997_, lean_object* v_inst_4998_, lean_object* v_____x_4999_){
_start:
{
lean_object* v_res_5000_; 
v_res_5000_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__5(v_nl_4986_, v_toPure_4987_, v_arg_4988_, v_arg_4989_, v___f_4990_, v_toBind_4991_, v_mod_4992_, v___x_4993_, v_arg_4994_, v_inst_4995_, v___y_4996_, v_inst_4997_, v_inst_4998_, v_____x_4999_);
lean_dec_ref(v___y_4996_);
return v_res_5000_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__6(lean_object* v_toPure_5001_, lean_object* v_arg_5002_, lean_object* v_arg_5003_, lean_object* v___f_5004_, lean_object* v_toBind_5005_, lean_object* v_mod_5006_, lean_object* v___x_5007_, lean_object* v_arg_5008_, lean_object* v_inst_5009_, lean_object* v_inst_5010_, lean_object* v_inst_5011_, lean_object* v_simpAtom_5012_, lean_object* v_nl_5013_, lean_object* v___y_5014_, lean_object* v___y_5015_){
_start:
{
lean_object* v___f_5016_; lean_object* v___x_5017_; lean_object* v___x_5018_; 
lean_inc_ref(v_inst_5011_);
lean_inc(v_inst_5010_);
lean_inc_ref(v___y_5014_);
lean_inc(v_inst_5009_);
lean_inc(v_toBind_5005_);
lean_inc_ref(v_arg_5003_);
v___f_5016_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__5___boxed), 14, 13);
lean_closure_set(v___f_5016_, 0, v_nl_5013_);
lean_closure_set(v___f_5016_, 1, v_toPure_5001_);
lean_closure_set(v___f_5016_, 2, v_arg_5002_);
lean_closure_set(v___f_5016_, 3, v_arg_5003_);
lean_closure_set(v___f_5016_, 4, v___f_5004_);
lean_closure_set(v___f_5016_, 5, v_toBind_5005_);
lean_closure_set(v___f_5016_, 6, v_mod_5006_);
lean_closure_set(v___f_5016_, 7, v___x_5007_);
lean_closure_set(v___f_5016_, 8, v_arg_5008_);
lean_closure_set(v___f_5016_, 9, v_inst_5009_);
lean_closure_set(v___f_5016_, 10, v___y_5014_);
lean_closure_set(v___f_5016_, 11, v_inst_5010_);
lean_closure_set(v___f_5016_, 12, v_inst_5011_);
v___x_5017_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_5011_, v_inst_5009_, v_inst_5010_, v_simpAtom_5012_, v_arg_5003_, v___y_5014_, v___y_5015_);
v___x_5018_ = lean_apply_4(v_toBind_5005_, lean_box(0), lean_box(0), v___x_5017_, v___f_5016_);
return v___x_5018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__6___boxed(lean_object* v_toPure_5019_, lean_object* v_arg_5020_, lean_object* v_arg_5021_, lean_object* v___f_5022_, lean_object* v_toBind_5023_, lean_object* v_mod_5024_, lean_object* v___x_5025_, lean_object* v_arg_5026_, lean_object* v_inst_5027_, lean_object* v_inst_5028_, lean_object* v_inst_5029_, lean_object* v_simpAtom_5030_, lean_object* v_nl_5031_, lean_object* v___y_5032_, lean_object* v___y_5033_){
_start:
{
lean_object* v_res_5034_; 
v_res_5034_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__6(v_toPure_5019_, v_arg_5020_, v_arg_5021_, v___f_5022_, v_toBind_5023_, v_mod_5024_, v___x_5025_, v_arg_5026_, v_inst_5027_, v_inst_5028_, v_inst_5029_, v_simpAtom_5030_, v_nl_5031_, v___y_5032_, v___y_5033_);
lean_dec_ref(v___y_5032_);
return v_res_5034_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__8(lean_object* v___x_5035_, lean_object* v_val_5036_, lean_object* v_toPure_5037_, lean_object* v_arg_5038_, lean_object* v_arg_5039_, lean_object* v___f_5040_, lean_object* v_toBind_5041_, lean_object* v___x_5042_, lean_object* v_arg_5043_, lean_object* v_inst_5044_, lean_object* v_inst_5045_, lean_object* v_inst_5046_, lean_object* v_simpAtom_5047_, lean_object* v___x_5048_, lean_object* v_____do__lift_5049_){
_start:
{
lean_object* v_modules_5050_; lean_object* v_mod_5051_; lean_object* v___f_5052_; lean_object* v___x_5053_; lean_object* v___x_5054_; lean_object* v___x_5055_; 
v_modules_5050_ = lean_ctor_get(v_____do__lift_5049_, 8);
v_mod_5051_ = lean_array_get_borrowed(v___x_5035_, v_modules_5050_, v_val_5036_);
lean_inc(v_simpAtom_5047_);
lean_inc_ref_n(v_inst_5046_, 2);
lean_inc_n(v_inst_5045_, 2);
lean_inc(v_inst_5044_);
lean_inc_n(v_mod_5051_, 2);
lean_inc_ref(v_arg_5038_);
v___f_5052_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__6___boxed), 15, 12);
lean_closure_set(v___f_5052_, 0, v_toPure_5037_);
lean_closure_set(v___f_5052_, 1, v_arg_5038_);
lean_closure_set(v___f_5052_, 2, v_arg_5039_);
lean_closure_set(v___f_5052_, 3, v___f_5040_);
lean_closure_set(v___f_5052_, 4, v_toBind_5041_);
lean_closure_set(v___f_5052_, 5, v_mod_5051_);
lean_closure_set(v___f_5052_, 6, v___x_5042_);
lean_closure_set(v___f_5052_, 7, v_arg_5043_);
lean_closure_set(v___f_5052_, 8, v_inst_5044_);
lean_closure_set(v___f_5052_, 9, v_inst_5045_);
lean_closure_set(v___f_5052_, 10, v_inst_5046_);
lean_closure_set(v___f_5052_, 11, v_simpAtom_5047_);
v___x_5053_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___boxed), 8, 6);
lean_closure_set(v___x_5053_, 0, lean_box(0));
lean_closure_set(v___x_5053_, 1, v_inst_5046_);
lean_closure_set(v___x_5053_, 2, v_inst_5044_);
lean_closure_set(v___x_5053_, 3, v_inst_5045_);
lean_closure_set(v___x_5053_, 4, v_simpAtom_5047_);
lean_closure_set(v___x_5053_, 5, v_arg_5038_);
v___x_5054_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_5054_, 0, lean_box(0));
lean_closure_set(v___x_5054_, 1, lean_box(0));
lean_closure_set(v___x_5054_, 2, v___x_5048_);
lean_closure_set(v___x_5054_, 3, lean_box(0));
lean_closure_set(v___x_5054_, 4, lean_box(0));
lean_closure_set(v___x_5054_, 5, v___x_5053_);
lean_closure_set(v___x_5054_, 6, v___f_5052_);
v___x_5055_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg(v_inst_5046_, v_inst_5045_, v_mod_5051_, v___x_5054_);
return v___x_5055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__8___boxed(lean_object* v___x_5056_, lean_object* v_val_5057_, lean_object* v_toPure_5058_, lean_object* v_arg_5059_, lean_object* v_arg_5060_, lean_object* v___f_5061_, lean_object* v_toBind_5062_, lean_object* v___x_5063_, lean_object* v_arg_5064_, lean_object* v_inst_5065_, lean_object* v_inst_5066_, lean_object* v_inst_5067_, lean_object* v_simpAtom_5068_, lean_object* v___x_5069_, lean_object* v_____do__lift_5070_){
_start:
{
lean_object* v_res_5071_; 
v_res_5071_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__8(v___x_5056_, v_val_5057_, v_toPure_5058_, v_arg_5059_, v_arg_5060_, v___f_5061_, v_toBind_5062_, v___x_5063_, v_arg_5064_, v_inst_5065_, v_inst_5066_, v_inst_5067_, v_simpAtom_5068_, v___x_5069_, v_____do__lift_5070_);
lean_dec_ref(v_____do__lift_5070_);
lean_dec(v_val_5057_);
lean_dec_ref(v___x_5056_);
return v_res_5071_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__9(lean_object* v___x_5073_, lean_object* v_toPure_5074_, lean_object* v_arg_5075_, lean_object* v_arg_5076_, lean_object* v___f_5077_, lean_object* v_toBind_5078_, lean_object* v___x_5079_, lean_object* v_arg_5080_, lean_object* v_inst_5081_, lean_object* v_inst_5082_, lean_object* v_inst_5083_, lean_object* v_simpAtom_5084_, lean_object* v___x_5085_, lean_object* v_____x_5086_){
_start:
{
if (lean_obj_tag(v_____x_5086_) == 1)
{
lean_object* v_val_5087_; lean_object* v___f_5088_; lean_object* v___x_5089_; lean_object* v___x_5090_; lean_object* v___x_5091_; 
v_val_5087_ = lean_ctor_get(v_____x_5086_, 0);
lean_inc(v_val_5087_);
lean_dec_ref_known(v_____x_5086_, 1);
lean_inc(v_inst_5081_);
lean_inc(v_toBind_5078_);
v___f_5088_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__8___boxed), 15, 14);
lean_closure_set(v___f_5088_, 0, v___x_5073_);
lean_closure_set(v___f_5088_, 1, v_val_5087_);
lean_closure_set(v___f_5088_, 2, v_toPure_5074_);
lean_closure_set(v___f_5088_, 3, v_arg_5075_);
lean_closure_set(v___f_5088_, 4, v_arg_5076_);
lean_closure_set(v___f_5088_, 5, v___f_5077_);
lean_closure_set(v___f_5088_, 6, v_toBind_5078_);
lean_closure_set(v___f_5088_, 7, v___x_5079_);
lean_closure_set(v___f_5088_, 8, v_arg_5080_);
lean_closure_set(v___f_5088_, 9, v_inst_5081_);
lean_closure_set(v___f_5088_, 10, v_inst_5082_);
lean_closure_set(v___f_5088_, 11, v_inst_5083_);
lean_closure_set(v___f_5088_, 12, v_simpAtom_5084_);
lean_closure_set(v___f_5088_, 13, v___x_5085_);
v___x_5089_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__9___closed__0));
v___x_5090_ = lean_apply_2(v_inst_5081_, lean_box(0), v___x_5089_);
v___x_5091_ = lean_apply_4(v_toBind_5078_, lean_box(0), lean_box(0), v___x_5090_, v___f_5088_);
return v___x_5091_;
}
else
{
lean_object* v___x_5092_; lean_object* v___x_5093_; 
lean_dec(v_____x_5086_);
lean_dec_ref(v___x_5085_);
lean_dec(v_simpAtom_5084_);
lean_dec_ref(v_inst_5083_);
lean_dec(v_inst_5082_);
lean_dec(v_inst_5081_);
lean_dec_ref(v_arg_5080_);
lean_dec_ref(v___x_5079_);
lean_dec(v_toBind_5078_);
lean_dec(v___f_5077_);
lean_dec_ref(v_arg_5076_);
lean_dec_ref(v_arg_5075_);
lean_dec_ref(v___x_5073_);
v___x_5092_ = lean_box(0);
v___x_5093_ = lean_apply_2(v_toPure_5074_, lean_box(0), v___x_5092_);
return v___x_5093_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg(lean_object* v_inst_5094_, lean_object* v_inst_5095_, lean_object* v_inst_5096_, lean_object* v_e_5097_, lean_object* v_simpAtom_5098_){
_start:
{
lean_object* v_toApplicative_5099_; lean_object* v_toBind_5100_; lean_object* v___f_5101_; lean_object* v___f_5102_; lean_object* v___f_5103_; lean_object* v___f_5104_; lean_object* v___x_5105_; lean_object* v___x_5106_; lean_object* v___x_5107_; lean_object* v___x_5108_; lean_object* v___x_5109_; lean_object* v___x_5110_; lean_object* v_toPure_5111_; lean_object* v___x_5115_; uint8_t v___x_5116_; 
v_toApplicative_5099_ = lean_ctor_get(v_inst_5094_, 0);
v_toBind_5100_ = lean_ctor_get(v_inst_5094_, 1);
lean_inc(v_toBind_5100_);
lean_inc_ref_n(v_inst_5094_, 7);
v___f_5101_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5101_, 0, v_inst_5094_);
v___f_5102_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5102_, 0, v_inst_5094_);
v___f_5103_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_5103_, 0, v_inst_5094_);
v___f_5104_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_5104_, 0, v_inst_5094_);
v___x_5105_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_5105_, 0, lean_box(0));
lean_closure_set(v___x_5105_, 1, lean_box(0));
lean_closure_set(v___x_5105_, 2, v_inst_5094_);
v___x_5106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5106_, 0, v___x_5105_);
lean_ctor_set(v___x_5106_, 1, v___f_5101_);
v___x_5107_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_5107_, 0, lean_box(0));
lean_closure_set(v___x_5107_, 1, lean_box(0));
lean_closure_set(v___x_5107_, 2, v_inst_5094_);
v___x_5108_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5108_, 0, v___x_5106_);
lean_ctor_set(v___x_5108_, 1, v___x_5107_);
lean_ctor_set(v___x_5108_, 2, v___f_5102_);
lean_ctor_set(v___x_5108_, 3, v___f_5103_);
lean_ctor_set(v___x_5108_, 4, v___f_5104_);
v___x_5109_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_5109_, 0, lean_box(0));
lean_closure_set(v___x_5109_, 1, lean_box(0));
lean_closure_set(v___x_5109_, 2, v_inst_5094_);
v___x_5110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5110_, 0, v___x_5108_);
lean_ctor_set(v___x_5110_, 1, v___x_5109_);
v_toPure_5111_ = lean_ctor_get(v_toApplicative_5099_, 1);
lean_inc(v_toPure_5111_);
v___x_5115_ = l_Lean_Expr_cleanupAnnotations(v_e_5097_);
v___x_5116_ = l_Lean_Expr_isApp(v___x_5115_);
if (v___x_5116_ == 0)
{
lean_dec_ref(v___x_5115_);
lean_dec_ref_known(v___x_5110_, 2);
lean_dec(v_toBind_5100_);
lean_dec(v_simpAtom_5098_);
lean_dec_ref(v_e_5097_);
lean_dec(v_inst_5096_);
lean_dec(v_inst_5095_);
lean_dec_ref(v_inst_5094_);
goto v___jp_5112_;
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
lean_dec_ref_known(v___x_5110_, 2);
lean_dec(v_toBind_5100_);
lean_dec(v_simpAtom_5098_);
lean_dec_ref(v_e_5097_);
lean_dec(v_inst_5096_);
lean_dec(v_inst_5095_);
lean_dec_ref(v_inst_5094_);
goto v___jp_5112_;
}
else
{
lean_object* v___x_5119_; uint8_t v___x_5120_; 
v___x_5119_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5117_);
v___x_5120_ = l_Lean_Expr_isApp(v___x_5119_);
if (v___x_5120_ == 0)
{
lean_dec_ref(v___x_5119_);
lean_dec_ref(v___x_5117_);
lean_dec_ref(v___x_5115_);
lean_dec_ref_known(v___x_5110_, 2);
lean_dec(v_toBind_5100_);
lean_dec(v_simpAtom_5098_);
lean_dec_ref(v_e_5097_);
lean_dec(v_inst_5096_);
lean_dec(v_inst_5095_);
lean_dec_ref(v_inst_5094_);
goto v___jp_5112_;
}
else
{
lean_object* v___x_5121_; lean_object* v___x_5122_; lean_object* v___x_5123_; uint8_t v___x_5124_; 
v___x_5121_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5119_);
v___x_5122_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__0));
v___x_5123_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__1));
v___x_5124_ = l_Lean_Expr_isConstOf(v___x_5121_, v___x_5123_);
lean_dec_ref(v___x_5121_);
if (v___x_5124_ == 0)
{
lean_dec_ref(v___x_5119_);
lean_dec_ref(v___x_5117_);
lean_dec_ref(v___x_5115_);
lean_dec_ref_known(v___x_5110_, 2);
lean_dec(v_toBind_5100_);
lean_dec(v_simpAtom_5098_);
lean_dec_ref(v_e_5097_);
lean_dec(v_inst_5096_);
lean_dec(v_inst_5095_);
lean_dec_ref(v_inst_5094_);
goto v___jp_5112_;
}
else
{
lean_object* v_arg_5125_; lean_object* v_arg_5126_; lean_object* v_arg_5127_; lean_object* v___f_5128_; lean_object* v___x_5129_; lean_object* v___f_5130_; lean_object* v___x_5131_; lean_object* v___x_5132_; lean_object* v___x_5133_; 
v_arg_5125_ = lean_ctor_get(v___x_5115_, 1);
lean_inc_ref(v_arg_5125_);
lean_dec_ref(v___x_5115_);
v_arg_5126_ = lean_ctor_get(v___x_5117_, 1);
lean_inc_ref(v_arg_5126_);
lean_dec_ref(v___x_5117_);
v_arg_5127_ = lean_ctor_get(v___x_5119_, 1);
lean_inc_ref_n(v_arg_5127_, 2);
lean_dec_ref(v___x_5119_);
lean_inc(v_toPure_5111_);
v___f_5128_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_5128_, 0, v_e_5097_);
lean_closure_set(v___f_5128_, 1, v_toPure_5111_);
v___x_5129_ = l_Lean_Meta_Sym_Arith_instInhabitedModule_default;
lean_inc(v_inst_5095_);
lean_inc(v_toBind_5100_);
v___f_5130_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__9), 14, 13);
lean_closure_set(v___f_5130_, 0, v___x_5129_);
lean_closure_set(v___f_5130_, 1, v_toPure_5111_);
lean_closure_set(v___f_5130_, 2, v_arg_5126_);
lean_closure_set(v___f_5130_, 3, v_arg_5125_);
lean_closure_set(v___f_5130_, 4, v___f_5128_);
lean_closure_set(v___f_5130_, 5, v_toBind_5100_);
lean_closure_set(v___f_5130_, 6, v___x_5122_);
lean_closure_set(v___f_5130_, 7, v_arg_5127_);
lean_closure_set(v___f_5130_, 8, v_inst_5095_);
lean_closure_set(v___f_5130_, 9, v_inst_5096_);
lean_closure_set(v___f_5130_, 10, v_inst_5094_);
lean_closure_set(v___f_5130_, 11, v_simpAtom_5098_);
lean_closure_set(v___f_5130_, 12, v___x_5110_);
v___x_5131_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_classifyModule_x3f___boxed), 8, 1);
lean_closure_set(v___x_5131_, 0, v_arg_5127_);
v___x_5132_ = lean_apply_2(v_inst_5095_, lean_box(0), v___x_5131_);
v___x_5133_ = lean_apply_4(v_toBind_5100_, lean_box(0), lean_box(0), v___x_5132_, v___f_5130_);
return v___x_5133_;
}
}
}
}
v___jp_5112_:
{
lean_object* v___x_5113_; lean_object* v___x_5114_; 
v___x_5113_ = lean_box(0);
v___x_5114_ = lean_apply_2(v_toPure_5111_, lean_box(0), v___x_5113_);
return v___x_5114_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f(lean_object* v_m_5134_, lean_object* v_inst_5135_, lean_object* v_inst_5136_, lean_object* v_inst_5137_, lean_object* v_e_5138_, lean_object* v_simpAtom_5139_){
_start:
{
lean_object* v___x_5140_; 
v___x_5140_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg(v_inst_5135_, v_inst_5136_, v_inst_5137_, v_e_5138_, v_simpAtom_5139_);
return v___x_5140_;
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
