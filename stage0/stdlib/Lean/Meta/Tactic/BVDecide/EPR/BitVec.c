// Lean compiler output
// Module: Lean.Meta.Tactic.BVDecide.EPR.BitVec
// Imports: public import Lean.Meta.Tactic.BVDecide.EPR.Basic public import Std.Tactic.BVDecide.Syntax import Std.Tactic.BVDecide.EPR.BitVec import Std.Tactic.BVDecide.Normalize.Prop import Lean.Meta.Sym.Simp.Rewrite import Lean.Meta.Sym.AbstractS import Lean.Meta.AppBuilder import Init.Data.Range.Polymorphic.Iterators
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_BitVec_ofNat(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkDecideProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
lean_object* l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLE(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Pi_instInhabited___redArg___lam__0(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_Meta_Tactic_BVDecide_EPR_instHashableSortId_hash(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Std_Tactic_BVDecide_EPR_BitVec_toBvPredPropDecls;
lean_object* lean_nat_sub(lean_object*, lean_object*);
extern lean_object* l_Std_Tactic_BVDecide_EPR_BitVec_toBvPredBoolDecls;
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Std_Tactic_BVDecide_EPR_BitVec_maxToBvPredArity;
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkDecodeProof(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkImageProof(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_log2(lean_object*);
lean_object* l_Lean_Meta_mkListLit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_nextPowerOfTwo(lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
extern lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact_default;
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_Expr_replaceFVars(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isProp(lean_object*);
lean_object* l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_mkIff(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_simp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_SimpM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_mkForallFVarsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_FVarId_getUserName___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instHashableSortId_hash___boxed(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instDecidableEqSortId___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__2;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm;
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2_spec__3(lean_object*);
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Std.Data.DHashMap.Internal.AssocList.Basic"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___closed__0_value;
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DHashMap.Internal.AssocList.get!"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___closed__1 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___closed__1_value;
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "key is not present in hash table"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___closed__2 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___closed__2_value;
static lean_once_cell_t l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___closed__3;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__0___redArg(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__0 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__0_value;
static const lean_ctor_object l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__1 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__1_value;
static lean_once_cell_t l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__2;
static lean_once_cell_t l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__3;
static lean_once_cell_t l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__4;
static const lean_string_object l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__5 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__5_value;
static const lean_ctor_object l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__6 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__6_value;
static lean_once_cell_t l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__7;
static const lean_string_object l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__8 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__8_value;
static const lean_ctor_object l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__9_value_aux_0),((lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__9 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__9_value;
static lean_once_cell_t l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__10;
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__0;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "BVDecide"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ofProp"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__1_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__2_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__3_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__5_value_aux_2),((lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(189, 0, 62, 153, 37, 253, 54, 88)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__5_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__4_value),LEAN_SCALAR_PTR_LITERAL(153, 71, 30, 209, 57, 12, 129, 48)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__6;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "eq_ofProp_eq_true"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__1_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__2_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__3_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__8_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__8_value_aux_2),((lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(189, 0, 62, 153, 37, 253, 54, 88)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__8_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__7_value),LEAN_SCALAR_PTR_LITERAL(156, 23, 81, 111, 11, 180, 107, 135)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__8_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__9;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "EPR"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__10_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "toBvAux"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__12_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__1_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__13_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__2_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__13_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__3_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__13_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__13_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__10_value),LEAN_SCALAR_PTR_LITERAL(194, 239, 89, 128, 83, 215, 9, 208)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__13_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__13_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__11_value),LEAN_SCALAR_PTR_LITERAL(169, 219, 99, 232, 185, 85, 134, 115)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__13_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__12_value),LEAN_SCALAR_PTR_LITERAL(169, 44, 27, 80, 162, 73, 229, 119)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__11_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__14_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__15;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "eq_eq_of_toSortAux_eq"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__16_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__1_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__17_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__17_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__2_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__17_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__17_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__3_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__17_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__17_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__10_value),LEAN_SCALAR_PTR_LITERAL(194, 239, 89, 128, 83, 215, 9, 208)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__17_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__17_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__11_value),LEAN_SCALAR_PTR_LITERAL(169, 219, 99, 232, 185, 85, 134, 115)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__17_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__16_value),LEAN_SCALAR_PTR_LITERAL(208, 130, 179, 32, 200, 13, 98, 220)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__17_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "propext"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__18_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__18_value),LEAN_SCALAR_PTR_LITERAL(53, 150, 49, 30, 125, 3, 39, 172)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__19 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__19_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__20;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "eq_iff_iff"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__21 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__21_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__21_value),LEAN_SCALAR_PTR_LITERAL(31, 202, 150, 50, 184, 133, 187, 239)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__22 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__22_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__23;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__0(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_withVarMap___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_withVarMap___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_withVarMap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_withVarMap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_EPR_instHashableSortId_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp_takeSimpCache___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp_takeSimpCache___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp_takeSimpCache(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp_takeSimpCache___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___lam__0___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(100000) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mp"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(183, 66, 254, 161, 210, 133, 94, 78)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__5;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__6;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateGround(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateGround___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__4_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__7___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__7___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__7___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__1_spec__4_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__0___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16_spec__17___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16_spec__17___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16_spec__17___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13___closed__0 = (const lean_object*)&l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__12(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__12___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__8___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__8___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__8(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, size_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__2___redArg(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Lean.Meta.Tactic.BVDecide.EPR.BitVec"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 98, .m_capacity = 98, .m_length = 97, .m_data = "_private.Lean.Meta.Tactic.BVDecide.EPR.BitVec.0.Lean.Meta.Tactic.BVDecide.EPR.translateQuantified"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "assertion violation: xs.size == hyp.boundSorts.size\n    "};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__3;
static const lean_array_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___boxed__const__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___boxed__const__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__2(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__1_spec__4_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16_spec__17(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__0 = (const lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__0_value;
static const lean_string_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "EPR predicates should not have arity 0"};
static const lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__1 = (const lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__1_value;
static lean_once_cell_t l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__2;
static const lean_string_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "EPR predicates with more than "};
static const lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__3 = (const lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__3_value;
static lean_once_cell_t l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__4;
static lean_once_cell_t l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__5;
static lean_once_cell_t l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__6;
static lean_once_cell_t l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__7;
static lean_once_cell_t l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__8;
static const lean_string_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = " arguments are not supported yet: "};
static const lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__9 = (const lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__9_value;
static lean_once_cell_t l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__10;
static lean_once_cell_t l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__11;
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__0(lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__1___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "toBvAux_ne_of_toBvAux_lt"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__2___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__2___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "toBvAux_le_ofNat_of_getElem_eq"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__2___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__2___boxed(lean_object**);
static const lean_closure_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "eagerReduce"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__2_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(238, 243, 67, 12, 220, 84, 120, 222)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__3_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "mem_of_getElem"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__4_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__5_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(82, 30, 238, 95, 18, 206, 11, 137)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__5 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__5_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "toBvAux_lt_ofNat_length_of_mem"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__6 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__6_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__1_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__2_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__3_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__7_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__7_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__10_value),LEAN_SCALAR_PTR_LITERAL(194, 239, 89, 128, 83, 215, 9, 208)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__7_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__7_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__11_value),LEAN_SCALAR_PTR_LITERAL(169, 219, 99, 232, 185, 85, 134, 115)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__7_value_aux_4),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(57, 217, 250, 121, 113, 23, 57, 247)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__7 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__7_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__1_spec__2_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "length"};
static const lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__0 = (const lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__0_value;
static const lean_ctor_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__1_value_aux_0),((lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(43, 95, 29, 103, 198, 8, 79, 225)}};
static const lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__1 = (const lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__1_value;
static const lean_string_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "toSortAux"};
static const lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__2 = (const lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__2_value;
static const lean_ctor_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__1_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__2_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__3_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__10_value),LEAN_SCALAR_PTR_LITERAL(194, 239, 89, 128, 83, 215, 9, 208)}};
static const lean_ctor_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__3_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__3_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__11_value),LEAN_SCALAR_PTR_LITERAL(169, 219, 99, 232, 185, 85, 134, 115)}};
static const lean_ctor_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__3_value_aux_4),((lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 184, 98, 131, 154, 113, 52, 106)}};
static const lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__3 = (const lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__3_value;
static const lean_string_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "InImage"};
static const lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__4 = (const lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__4_value;
static const lean_ctor_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__1_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__2_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__3_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__10_value),LEAN_SCALAR_PTR_LITERAL(194, 239, 89, 128, 83, 215, 9, 208)}};
static const lean_ctor_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__5_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__5_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__11_value),LEAN_SCALAR_PTR_LITERAL(169, 219, 99, 232, 185, 85, 134, 115)}};
static const lean_ctor_object l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__5_value_aux_4),((lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__4_value),LEAN_SCALAR_PTR_LITERAL(134, 86, 82, 56, 98, 168, 124, 16)}};
static const lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__5 = (const lean_object*)&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__5_value;
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__4(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___boxed(lean_object**);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1_spec__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__1_spec__2_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec___lam__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_box(0);
v___x_5_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__1));
v___x_6_ = l_Lean_Expr_const___override(v___x_5_, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__3(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_7_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__2);
v___x_8_ = lean_unsigned_to_nat(0u);
v___x_9_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_9_, 0, v___x_8_);
lean_ctor_set(v___x_9_, 1, v___x_7_);
lean_ctor_set(v___x_9_, 2, v___x_7_);
lean_ctor_set(v___x_9_, 3, v___x_7_);
return v___x_9_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default(void){
_start:
{
lean_object* v___x_10_; 
v___x_10_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__3, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__3);
return v___x_10_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm(void){
_start:
{
lean_object* v___x_11_; 
v___x_11_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default;
return v___x_11_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2_spec__3(lean_object* v_msg_12_){
_start:
{
lean_object* v___x_13_; lean_object* v___x_14_; 
v___x_13_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default;
v___x_14_ = lean_panic_fn_borrowed(v___x_13_, v_msg_12_);
return v___x_14_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; 
v___x_18_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___closed__2));
v___x_19_ = lean_unsigned_to_nat(11u);
v___x_20_ = lean_unsigned_to_nat(163u);
v___x_21_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___closed__1));
v___x_22_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___closed__0));
v___x_23_ = l_mkPanicMessageWithDecl(v___x_22_, v___x_21_, v___x_20_, v___x_19_, v___x_18_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2(lean_object* v_a_24_, lean_object* v_x_25_){
_start:
{
if (lean_obj_tag(v_x_25_) == 0)
{
lean_object* v___x_26_; lean_object* v___x_27_; 
v___x_26_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___closed__3);
v___x_27_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2_spec__3(v___x_26_);
return v___x_27_;
}
else
{
lean_object* v_key_28_; lean_object* v_value_29_; lean_object* v_tail_30_; uint8_t v___x_31_; 
v_key_28_ = lean_ctor_get(v_x_25_, 0);
v_value_29_ = lean_ctor_get(v_x_25_, 1);
v_tail_30_ = lean_ctor_get(v_x_25_, 2);
v___x_31_ = lean_nat_dec_eq(v_key_28_, v_a_24_);
if (v___x_31_ == 0)
{
v_x_25_ = v_tail_30_;
goto _start;
}
else
{
lean_inc(v_value_29_);
return v_value_29_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2___boxed(lean_object* v_a_33_, lean_object* v_x_34_){
_start:
{
lean_object* v_res_35_; 
v_res_35_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2(v_a_33_, v_x_34_);
lean_dec(v_x_34_);
lean_dec(v_a_33_);
return v_res_35_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1(lean_object* v_m_36_, lean_object* v_a_37_){
_start:
{
lean_object* v_buckets_38_; lean_object* v___x_39_; uint64_t v___x_40_; uint64_t v___x_41_; uint64_t v___x_42_; uint64_t v_fold_43_; uint64_t v___x_44_; uint64_t v___x_45_; uint64_t v___x_46_; size_t v___x_47_; size_t v___x_48_; size_t v___x_49_; size_t v___x_50_; size_t v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; 
v_buckets_38_ = lean_ctor_get(v_m_36_, 1);
v___x_39_ = lean_array_get_size(v_buckets_38_);
v___x_40_ = l_Lean_Meta_Tactic_BVDecide_EPR_instHashableSortId_hash(v_a_37_);
v___x_41_ = 32ULL;
v___x_42_ = lean_uint64_shift_right(v___x_40_, v___x_41_);
v_fold_43_ = lean_uint64_xor(v___x_40_, v___x_42_);
v___x_44_ = 16ULL;
v___x_45_ = lean_uint64_shift_right(v_fold_43_, v___x_44_);
v___x_46_ = lean_uint64_xor(v_fold_43_, v___x_45_);
v___x_47_ = lean_uint64_to_usize(v___x_46_);
v___x_48_ = lean_usize_of_nat(v___x_39_);
v___x_49_ = ((size_t)1ULL);
v___x_50_ = lean_usize_sub(v___x_48_, v___x_49_);
v___x_51_ = lean_usize_land(v___x_47_, v___x_50_);
v___x_52_ = lean_array_uget_borrowed(v_buckets_38_, v___x_51_);
v___x_53_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1_spec__2(v_a_37_, v___x_52_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1___boxed(lean_object* v_m_54_, lean_object* v_a_55_){
_start:
{
lean_object* v_res_56_; 
v_res_56_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1(v_m_54_, v_a_55_);
lean_dec(v_a_55_);
lean_dec_ref(v_m_54_);
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0_spec__0___redArg(lean_object* v_a_57_, lean_object* v_x_58_){
_start:
{
if (lean_obj_tag(v_x_58_) == 0)
{
lean_object* v___x_59_; 
v___x_59_ = lean_box(0);
return v___x_59_;
}
else
{
lean_object* v_key_60_; lean_object* v_value_61_; lean_object* v_tail_62_; uint8_t v___x_63_; 
v_key_60_ = lean_ctor_get(v_x_58_, 0);
v_value_61_ = lean_ctor_get(v_x_58_, 1);
v_tail_62_ = lean_ctor_get(v_x_58_, 2);
v___x_63_ = lean_expr_eqv(v_key_60_, v_a_57_);
if (v___x_63_ == 0)
{
v_x_58_ = v_tail_62_;
goto _start;
}
else
{
lean_object* v___x_65_; 
lean_inc(v_value_61_);
v___x_65_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_65_, 0, v_value_61_);
return v___x_65_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_a_66_, lean_object* v_x_67_){
_start:
{
lean_object* v_res_68_; 
v_res_68_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0_spec__0___redArg(v_a_66_, v_x_67_);
lean_dec(v_x_67_);
lean_dec_ref(v_a_66_);
return v_res_68_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0___redArg(lean_object* v_m_69_, lean_object* v_a_70_){
_start:
{
lean_object* v_buckets_71_; lean_object* v___x_72_; uint64_t v___x_73_; uint64_t v___x_74_; uint64_t v___x_75_; uint64_t v_fold_76_; uint64_t v___x_77_; uint64_t v___x_78_; uint64_t v___x_79_; size_t v___x_80_; size_t v___x_81_; size_t v___x_82_; size_t v___x_83_; size_t v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; 
v_buckets_71_ = lean_ctor_get(v_m_69_, 1);
v___x_72_ = lean_array_get_size(v_buckets_71_);
v___x_73_ = l_Lean_Expr_hash(v_a_70_);
v___x_74_ = 32ULL;
v___x_75_ = lean_uint64_shift_right(v___x_73_, v___x_74_);
v_fold_76_ = lean_uint64_xor(v___x_73_, v___x_75_);
v___x_77_ = 16ULL;
v___x_78_ = lean_uint64_shift_right(v_fold_76_, v___x_77_);
v___x_79_ = lean_uint64_xor(v_fold_76_, v___x_78_);
v___x_80_ = lean_uint64_to_usize(v___x_79_);
v___x_81_ = lean_usize_of_nat(v___x_72_);
v___x_82_ = ((size_t)1ULL);
v___x_83_ = lean_usize_sub(v___x_81_, v___x_82_);
v___x_84_ = lean_usize_land(v___x_80_, v___x_83_);
v___x_85_ = lean_array_uget_borrowed(v_buckets_71_, v___x_84_);
v___x_86_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0_spec__0___redArg(v_a_70_, v___x_85_);
return v___x_86_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0___redArg___boxed(lean_object* v_m_87_, lean_object* v_a_88_){
_start:
{
lean_object* v_res_89_; 
v_res_89_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0___redArg(v_m_87_, v_a_88_);
lean_dec_ref(v_a_88_);
lean_dec_ref(v_m_87_);
return v_res_89_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f(lean_object* v_ctx_90_, lean_object* v_e_91_){
_start:
{
lean_object* v_sortInfo_92_; lean_object* v_sortMap_93_; lean_object* v_varMap_94_; lean_object* v___x_96_; uint8_t v_isShared_97_; uint8_t v_isSharedCheck_121_; 
v_sortInfo_92_ = lean_ctor_get(v_ctx_90_, 1);
v_sortMap_93_ = lean_ctor_get(v_ctx_90_, 2);
v_varMap_94_ = lean_ctor_get(v_ctx_90_, 3);
v_isSharedCheck_121_ = !lean_is_exclusive(v_ctx_90_);
if (v_isSharedCheck_121_ == 0)
{
lean_object* v_unused_122_; 
v_unused_122_ = lean_ctor_get(v_ctx_90_, 0);
lean_dec(v_unused_122_);
v___x_96_ = v_ctx_90_;
v_isShared_97_ = v_isSharedCheck_121_;
goto v_resetjp_95_;
}
else
{
lean_inc(v_varMap_94_);
lean_inc(v_sortMap_93_);
lean_inc(v_sortInfo_92_);
lean_dec(v_ctx_90_);
v___x_96_ = lean_box(0);
v_isShared_97_ = v_isSharedCheck_121_;
goto v_resetjp_95_;
}
v_resetjp_95_:
{
lean_object* v___x_98_; 
v___x_98_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0___redArg(v_varMap_94_, v_e_91_);
lean_dec_ref(v_varMap_94_);
if (lean_obj_tag(v___x_98_) == 1)
{
lean_del_object(v___x_96_);
lean_dec_ref(v_sortMap_93_);
lean_dec_ref(v_sortInfo_92_);
lean_dec_ref(v_e_91_);
return v___x_98_;
}
else
{
lean_object* v___x_99_; 
lean_dec(v___x_98_);
v___x_99_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0___redArg(v_sortMap_93_, v_e_91_);
lean_dec_ref(v_sortMap_93_);
if (lean_obj_tag(v___x_99_) == 0)
{
lean_object* v___x_100_; 
lean_del_object(v___x_96_);
lean_dec_ref(v_sortInfo_92_);
lean_dec_ref(v_e_91_);
v___x_100_ = lean_box(0);
return v___x_100_;
}
else
{
lean_object* v_val_101_; lean_object* v___x_102_; lean_object* v_toBv_103_; lean_object* v_elemListMemProofs_104_; lean_object* v___x_105_; 
v_val_101_ = lean_ctor_get(v___x_99_, 0);
lean_inc(v_val_101_);
lean_dec_ref_known(v___x_99_, 1);
v___x_102_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1(v_sortInfo_92_, v_val_101_);
lean_dec_ref(v_sortInfo_92_);
v_toBv_103_ = lean_ctor_get(v___x_102_, 2);
v_elemListMemProofs_104_ = lean_ctor_get(v___x_102_, 8);
v___x_105_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0___redArg(v_elemListMemProofs_104_, v_e_91_);
if (lean_obj_tag(v___x_105_) == 0)
{
lean_object* v___x_106_; 
lean_dec_ref(v___x_102_);
lean_dec(v_val_101_);
lean_del_object(v___x_96_);
lean_dec_ref(v_e_91_);
v___x_106_ = lean_box(0);
return v___x_106_;
}
else
{
lean_object* v_val_107_; lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_120_; 
v_val_107_ = lean_ctor_get(v___x_105_, 0);
v_isSharedCheck_120_ = !lean_is_exclusive(v___x_105_);
if (v_isSharedCheck_120_ == 0)
{
v___x_109_ = v___x_105_;
v_isShared_110_ = v_isSharedCheck_120_;
goto v_resetjp_108_;
}
else
{
lean_inc(v_val_107_);
lean_dec(v___x_105_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_120_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_115_; 
lean_inc_ref_n(v_e_91_, 2);
lean_inc_ref(v_toBv_103_);
v___x_111_ = l_Lean_Expr_app___override(v_toBv_103_, v_e_91_);
lean_inc(v_val_107_);
lean_inc_ref(v___x_102_);
v___x_112_ = l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkDecodeProof(v___x_102_, v_e_91_, v_val_107_);
v___x_113_ = l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkImageProof(v___x_102_, v_e_91_, v_val_107_);
if (v_isShared_97_ == 0)
{
lean_ctor_set(v___x_96_, 3, v___x_113_);
lean_ctor_set(v___x_96_, 2, v___x_112_);
lean_ctor_set(v___x_96_, 1, v___x_111_);
lean_ctor_set(v___x_96_, 0, v_val_101_);
v___x_115_ = v___x_96_;
goto v_reusejp_114_;
}
else
{
lean_object* v_reuseFailAlloc_119_; 
v_reuseFailAlloc_119_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_119_, 0, v_val_101_);
lean_ctor_set(v_reuseFailAlloc_119_, 1, v___x_111_);
lean_ctor_set(v_reuseFailAlloc_119_, 2, v___x_112_);
lean_ctor_set(v_reuseFailAlloc_119_, 3, v___x_113_);
v___x_115_ = v_reuseFailAlloc_119_;
goto v_reusejp_114_;
}
v_reusejp_114_:
{
lean_object* v___x_117_; 
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 0, v___x_115_);
v___x_117_ = v___x_109_;
goto v_reusejp_116_;
}
else
{
lean_object* v_reuseFailAlloc_118_; 
v_reuseFailAlloc_118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_118_, 0, v___x_115_);
v___x_117_ = v_reuseFailAlloc_118_;
goto v_reusejp_116_;
}
v_reusejp_116_:
{
return v___x_117_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0(lean_object* v_00_u03b2_123_, lean_object* v_m_124_, lean_object* v_a_125_){
_start:
{
lean_object* v___x_126_; 
v___x_126_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0___redArg(v_m_124_, v_a_125_);
return v___x_126_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0___boxed(lean_object* v_00_u03b2_127_, lean_object* v_m_128_, lean_object* v_a_129_){
_start:
{
lean_object* v_res_130_; 
v_res_130_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0(v_00_u03b2_127_, v_m_128_, v_a_129_);
lean_dec_ref(v_a_129_);
lean_dec_ref(v_m_128_);
return v_res_130_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0_spec__0(lean_object* v_00_u03b2_131_, lean_object* v_a_132_, lean_object* v_x_133_){
_start:
{
lean_object* v___x_134_; 
v___x_134_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0_spec__0___redArg(v_a_132_, v_x_133_);
return v___x_134_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_135_, lean_object* v_a_136_, lean_object* v_x_137_){
_start:
{
lean_object* v_res_138_; 
v_res_138_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0_spec__0(v_00_u03b2_135_, v_a_136_, v_x_137_);
lean_dec(v_x_137_);
lean_dec_ref(v_a_136_);
return v_res_138_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__0___redArg(lean_object* v_ctx_139_, uint8_t v___x_140_, lean_object* v_as_141_, size_t v_sz_142_, size_t v_i_143_, lean_object* v_b_144_){
_start:
{
uint8_t v___x_146_; 
v___x_146_ = lean_usize_dec_lt(v_i_143_, v_sz_142_);
if (v___x_146_ == 0)
{
lean_object* v___x_147_; 
lean_dec_ref(v_ctx_139_);
v___x_147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_147_, 0, v_b_144_);
return v___x_147_;
}
else
{
lean_object* v_snd_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_184_; 
v_snd_148_ = lean_ctor_get(v_b_144_, 1);
v_isSharedCheck_184_ = !lean_is_exclusive(v_b_144_);
if (v_isSharedCheck_184_ == 0)
{
lean_object* v_unused_185_; 
v_unused_185_ = lean_ctor_get(v_b_144_, 0);
lean_dec(v_unused_185_);
v___x_150_ = v_b_144_;
v_isShared_151_ = v_isSharedCheck_184_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_snd_148_);
lean_dec(v_b_144_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_184_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v_fst_152_; lean_object* v_snd_153_; lean_object* v___x_155_; uint8_t v_isShared_156_; uint8_t v_isSharedCheck_183_; 
v_fst_152_ = lean_ctor_get(v_snd_148_, 0);
v_snd_153_ = lean_ctor_get(v_snd_148_, 1);
v_isSharedCheck_183_ = !lean_is_exclusive(v_snd_148_);
if (v_isSharedCheck_183_ == 0)
{
v___x_155_ = v_snd_148_;
v_isShared_156_ = v_isSharedCheck_183_;
goto v_resetjp_154_;
}
else
{
lean_inc(v_snd_153_);
lean_inc(v_fst_152_);
lean_dec(v_snd_148_);
v___x_155_ = lean_box(0);
v_isShared_156_ = v_isSharedCheck_183_;
goto v_resetjp_154_;
}
v_resetjp_154_:
{
lean_object* v_a_157_; lean_object* v___x_158_; 
v_a_157_ = lean_array_uget_borrowed(v_as_141_, v_i_143_);
lean_inc(v_a_157_);
lean_inc_ref(v_ctx_139_);
v___x_158_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f(v_ctx_139_, v_a_157_);
if (lean_obj_tag(v___x_158_) == 1)
{
lean_object* v_val_159_; lean_object* v_bv_160_; lean_object* v_decodeProof_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_166_; 
v_val_159_ = lean_ctor_get(v___x_158_, 0);
lean_inc(v_val_159_);
lean_dec_ref_known(v___x_158_, 1);
v_bv_160_ = lean_ctor_get(v_val_159_, 1);
lean_inc_ref_n(v_bv_160_, 2);
v_decodeProof_161_ = lean_ctor_get(v_val_159_, 2);
lean_inc_ref(v_decodeProof_161_);
lean_dec(v_val_159_);
v___x_162_ = lean_box(0);
v___x_163_ = l_Lean_Expr_app___override(v_fst_152_, v_bv_160_);
lean_inc(v_a_157_);
v___x_164_ = l_Lean_mkApp3(v_snd_153_, v_a_157_, v_bv_160_, v_decodeProof_161_);
if (v_isShared_156_ == 0)
{
lean_ctor_set(v___x_155_, 1, v___x_164_);
lean_ctor_set(v___x_155_, 0, v___x_163_);
v___x_166_ = v___x_155_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v___x_163_);
lean_ctor_set(v_reuseFailAlloc_173_, 1, v___x_164_);
v___x_166_ = v_reuseFailAlloc_173_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
lean_object* v___x_168_; 
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 1, v___x_166_);
lean_ctor_set(v___x_150_, 0, v___x_162_);
v___x_168_ = v___x_150_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_172_; 
v_reuseFailAlloc_172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_172_, 0, v___x_162_);
lean_ctor_set(v_reuseFailAlloc_172_, 1, v___x_166_);
v___x_168_ = v_reuseFailAlloc_172_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
size_t v___x_169_; size_t v___x_170_; 
v___x_169_ = ((size_t)1ULL);
v___x_170_ = lean_usize_add(v_i_143_, v___x_169_);
v_i_143_ = v___x_170_;
v_b_144_ = v___x_168_;
goto _start;
}
}
}
else
{
lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_177_; 
lean_dec(v___x_158_);
lean_dec_ref(v_ctx_139_);
v___x_174_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_174_, 0, v___x_140_);
lean_ctor_set_uint8(v___x_174_, 1, v___x_140_);
v___x_175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_175_, 0, v___x_174_);
if (v_isShared_156_ == 0)
{
v___x_177_ = v___x_155_;
goto v_reusejp_176_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v_fst_152_);
lean_ctor_set(v_reuseFailAlloc_182_, 1, v_snd_153_);
v___x_177_ = v_reuseFailAlloc_182_;
goto v_reusejp_176_;
}
v_reusejp_176_:
{
lean_object* v___x_179_; 
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 1, v___x_177_);
lean_ctor_set(v___x_150_, 0, v___x_175_);
v___x_179_ = v___x_150_;
goto v_reusejp_178_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_181_, 0, v___x_175_);
lean_ctor_set(v_reuseFailAlloc_181_, 1, v___x_177_);
v___x_179_ = v_reuseFailAlloc_181_;
goto v_reusejp_178_;
}
v_reusejp_178_:
{
lean_object* v___x_180_; 
v___x_180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_180_, 0, v___x_179_);
return v___x_180_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__0___redArg___boxed(lean_object* v_ctx_186_, lean_object* v___x_187_, lean_object* v_as_188_, lean_object* v_sz_189_, lean_object* v_i_190_, lean_object* v_b_191_, lean_object* v___y_192_){
_start:
{
uint8_t v___x_20788__boxed_193_; size_t v_sz_boxed_194_; size_t v_i_boxed_195_; lean_object* v_res_196_; 
v___x_20788__boxed_193_ = lean_unbox(v___x_187_);
v_sz_boxed_194_ = lean_unbox_usize(v_sz_189_);
lean_dec(v_sz_189_);
v_i_boxed_195_ = lean_unbox_usize(v_i_190_);
lean_dec(v_i_190_);
v_res_196_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__0___redArg(v_ctx_186_, v___x_20788__boxed_193_, v_as_188_, v_sz_boxed_194_, v_i_boxed_195_, v_b_191_);
lean_dec_ref(v_as_188_);
return v_res_196_;
}
}
static lean_object* _init_l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__2(void){
_start:
{
lean_object* v___x_200_; lean_object* v___x_201_; 
v___x_200_ = lean_unsigned_to_nat(1u);
v___x_201_ = l_Lean_Level_ofNat(v___x_200_);
return v___x_201_;
}
}
static lean_object* _init_l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__3(void){
_start:
{
lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; 
v___x_202_ = lean_box(0);
v___x_203_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__2, &l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__2_once, _init_l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__2);
v___x_204_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_204_, 0, v___x_203_);
lean_ctor_set(v___x_204_, 1, v___x_202_);
return v___x_204_;
}
}
static lean_object* _init_l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__4(void){
_start:
{
lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; 
v___x_205_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__3, &l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__3_once, _init_l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__3);
v___x_206_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__1));
v___x_207_ = l_Lean_mkConst(v___x_206_, v___x_205_);
return v___x_207_;
}
}
static lean_object* _init_l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__7(void){
_start:
{
lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; 
v___x_211_ = lean_box(0);
v___x_212_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__6));
v___x_213_ = l_Lean_mkConst(v___x_212_, v___x_211_);
return v___x_213_;
}
}
static lean_object* _init_l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__10(void){
_start:
{
lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; 
v___x_218_ = lean_box(0);
v___x_219_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__9));
v___x_220_ = l_Lean_mkConst(v___x_219_, v___x_218_);
return v___x_220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1(lean_object* v_ctx_221_, uint8_t v___x_222_, lean_object* v_x_223_, lean_object* v_x_224_, lean_object* v_x_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_){
_start:
{
if (lean_obj_tag(v_x_223_) == 5)
{
lean_object* v_fn_236_; lean_object* v_arg_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; 
v_fn_236_ = lean_ctor_get(v_x_223_, 0);
lean_inc_ref(v_fn_236_);
v_arg_237_ = lean_ctor_get(v_x_223_, 1);
lean_inc_ref(v_arg_237_);
lean_dec_ref_known(v_x_223_, 2);
v___x_238_ = lean_array_set(v_x_224_, v_x_225_, v_arg_237_);
v___x_239_ = lean_unsigned_to_nat(1u);
v___x_240_ = lean_nat_sub(v_x_225_, v___x_239_);
lean_dec(v_x_225_);
v_x_223_ = v_fn_236_;
v_x_224_ = v___x_238_;
v_x_225_ = v___x_240_;
goto _start;
}
else
{
lean_object* v_predInfo_242_; lean_object* v___x_243_; 
lean_dec(v_x_225_);
v_predInfo_242_ = lean_ctor_get(v_ctx_221_, 0);
v___x_243_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__0___redArg(v_predInfo_242_, v_x_223_);
lean_dec_ref(v_x_223_);
if (lean_obj_tag(v___x_243_) == 1)
{
lean_object* v_val_244_; lean_object* v___x_246_; uint8_t v_isShared_247_; uint8_t v_isSharedCheck_321_; 
v_val_244_ = lean_ctor_get(v___x_243_, 0);
v_isSharedCheck_321_ = !lean_is_exclusive(v___x_243_);
if (v_isSharedCheck_321_ == 0)
{
v___x_246_ = v___x_243_;
v_isShared_247_ = v_isSharedCheck_321_;
goto v_resetjp_245_;
}
else
{
lean_inc(v_val_244_);
lean_dec(v___x_243_);
v___x_246_ = lean_box(0);
v_isShared_247_ = v_isSharedCheck_321_;
goto v_resetjp_245_;
}
v_resetjp_245_:
{
lean_object* v_toPredInfo_248_; lean_object* v_bvPred_249_; lean_object* v_eqThm_250_; lean_object* v_argumentSorts_251_; uint8_t v_encoding_252_; lean_object* v___x_253_; lean_object* v___x_254_; uint8_t v___x_255_; 
v_toPredInfo_248_ = lean_ctor_get(v_val_244_, 0);
lean_inc_ref(v_toPredInfo_248_);
v_bvPred_249_ = lean_ctor_get(v_val_244_, 1);
lean_inc_ref(v_bvPred_249_);
v_eqThm_250_ = lean_ctor_get(v_val_244_, 2);
lean_inc_ref(v_eqThm_250_);
lean_dec(v_val_244_);
v_argumentSorts_251_ = lean_ctor_get(v_toPredInfo_248_, 0);
lean_inc_ref(v_argumentSorts_251_);
v_encoding_252_ = lean_ctor_get_uint8(v_toPredInfo_248_, sizeof(void*)*1);
lean_dec_ref(v_toPredInfo_248_);
v___x_253_ = lean_array_get_size(v_x_224_);
v___x_254_ = lean_array_get_size(v_argumentSorts_251_);
lean_dec_ref(v_argumentSorts_251_);
v___x_255_ = lean_nat_dec_eq(v___x_253_, v___x_254_);
if (v___x_255_ == 0)
{
lean_object* v___x_256_; lean_object* v___x_258_; 
lean_dec_ref(v_eqThm_250_);
lean_dec_ref(v_bvPred_249_);
lean_dec_ref(v_x_224_);
lean_dec_ref(v_ctx_221_);
v___x_256_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_256_, 0, v___x_222_);
lean_ctor_set_uint8(v___x_256_, 1, v___x_222_);
if (v_isShared_247_ == 0)
{
lean_ctor_set_tag(v___x_246_, 0);
lean_ctor_set(v___x_246_, 0, v___x_256_);
v___x_258_ = v___x_246_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v___x_256_);
v___x_258_ = v_reuseFailAlloc_259_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
return v___x_258_;
}
}
else
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; size_t v_sz_263_; size_t v___x_264_; lean_object* v___x_265_; 
lean_del_object(v___x_246_);
v___x_260_ = lean_box(0);
v___x_261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_261_, 0, v_bvPred_249_);
lean_ctor_set(v___x_261_, 1, v_eqThm_250_);
v___x_262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_262_, 0, v___x_260_);
lean_ctor_set(v___x_262_, 1, v___x_261_);
v_sz_263_ = lean_array_size(v_x_224_);
v___x_264_ = ((size_t)0ULL);
v___x_265_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__0___redArg(v_ctx_221_, v___x_222_, v_x_224_, v_sz_263_, v___x_264_, v___x_262_);
lean_dec_ref(v_x_224_);
if (lean_obj_tag(v___x_265_) == 0)
{
lean_object* v_a_266_; lean_object* v___x_268_; uint8_t v_isShared_269_; uint8_t v_isSharedCheck_312_; 
v_a_266_ = lean_ctor_get(v___x_265_, 0);
v_isSharedCheck_312_ = !lean_is_exclusive(v___x_265_);
if (v_isSharedCheck_312_ == 0)
{
v___x_268_ = v___x_265_;
v_isShared_269_ = v_isSharedCheck_312_;
goto v_resetjp_267_;
}
else
{
lean_inc(v_a_266_);
lean_dec(v___x_265_);
v___x_268_ = lean_box(0);
v_isShared_269_ = v_isSharedCheck_312_;
goto v_resetjp_267_;
}
v_resetjp_267_:
{
lean_object* v_fst_270_; 
v_fst_270_ = lean_ctor_get(v_a_266_, 0);
if (lean_obj_tag(v_fst_270_) == 0)
{
lean_object* v_snd_271_; lean_object* v_fst_272_; lean_object* v_snd_273_; lean_object* v_resExpr_275_; lean_object* v___y_276_; lean_object* v___y_277_; lean_object* v___y_278_; lean_object* v___y_279_; lean_object* v___y_280_; lean_object* v___y_281_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; uint8_t v___x_303_; 
lean_del_object(v___x_268_);
v_snd_271_ = lean_ctor_get(v_a_266_, 1);
lean_inc(v_snd_271_);
lean_dec(v_a_266_);
v_fst_272_ = lean_ctor_get(v_snd_271_, 0);
lean_inc(v_fst_272_);
v_snd_273_ = lean_ctor_get(v_snd_271_, 1);
lean_inc(v_snd_273_);
lean_dec(v_snd_271_);
v___x_300_ = lean_box(v_encoding_252_);
v___x_301_ = lean_obj_tag_nat(v___x_300_);
lean_dec(v___x_300_);
v___x_302_ = lean_unsigned_to_nat(0u);
v___x_303_ = lean_nat_dec_eq(v___x_301_, v___x_302_);
if (v___x_303_ == 0)
{
v_resExpr_275_ = v_fst_272_;
v___y_276_ = v___y_229_;
v___y_277_ = v___y_230_;
v___y_278_ = v___y_231_;
v___y_279_ = v___y_232_;
v___y_280_ = v___y_233_;
v___y_281_ = v___y_234_;
goto v___jp_274_;
}
else
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; 
v___x_304_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__4, &l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__4_once, _init_l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__4);
v___x_305_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__7, &l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__7_once, _init_l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__7);
v___x_306_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__10, &l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__10_once, _init_l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__10);
v___x_307_ = l_Lean_mkApp3(v___x_304_, v___x_305_, v_fst_272_, v___x_306_);
v_resExpr_275_ = v___x_307_;
v___y_276_ = v___y_229_;
v___y_277_ = v___y_230_;
v___y_278_ = v___y_231_;
v___y_279_ = v___y_232_;
v___y_280_ = v___y_233_;
v___y_281_ = v___y_234_;
goto v___jp_274_;
}
v___jp_274_:
{
lean_object* v___x_282_; 
v___x_282_ = l_Lean_Meta_Sym_shareCommonInc(v_resExpr_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_, v___y_281_);
if (lean_obj_tag(v___x_282_) == 0)
{
lean_object* v_a_283_; lean_object* v___x_285_; uint8_t v_isShared_286_; uint8_t v_isSharedCheck_291_; 
v_a_283_ = lean_ctor_get(v___x_282_, 0);
v_isSharedCheck_291_ = !lean_is_exclusive(v___x_282_);
if (v_isSharedCheck_291_ == 0)
{
v___x_285_ = v___x_282_;
v_isShared_286_ = v_isSharedCheck_291_;
goto v_resetjp_284_;
}
else
{
lean_inc(v_a_283_);
lean_dec(v___x_282_);
v___x_285_ = lean_box(0);
v_isShared_286_ = v_isSharedCheck_291_;
goto v_resetjp_284_;
}
v_resetjp_284_:
{
lean_object* v___x_287_; lean_object* v___x_289_; 
v___x_287_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_287_, 0, v_a_283_);
lean_ctor_set(v___x_287_, 1, v_snd_273_);
lean_ctor_set_uint8(v___x_287_, sizeof(void*)*2, v___x_255_);
lean_ctor_set_uint8(v___x_287_, sizeof(void*)*2 + 1, v___x_222_);
if (v_isShared_286_ == 0)
{
lean_ctor_set(v___x_285_, 0, v___x_287_);
v___x_289_ = v___x_285_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_290_; 
v_reuseFailAlloc_290_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_290_, 0, v___x_287_);
v___x_289_ = v_reuseFailAlloc_290_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
return v___x_289_;
}
}
}
else
{
lean_object* v_a_292_; lean_object* v___x_294_; uint8_t v_isShared_295_; uint8_t v_isSharedCheck_299_; 
lean_dec(v_snd_273_);
v_a_292_ = lean_ctor_get(v___x_282_, 0);
v_isSharedCheck_299_ = !lean_is_exclusive(v___x_282_);
if (v_isSharedCheck_299_ == 0)
{
v___x_294_ = v___x_282_;
v_isShared_295_ = v_isSharedCheck_299_;
goto v_resetjp_293_;
}
else
{
lean_inc(v_a_292_);
lean_dec(v___x_282_);
v___x_294_ = lean_box(0);
v_isShared_295_ = v_isSharedCheck_299_;
goto v_resetjp_293_;
}
v_resetjp_293_:
{
lean_object* v___x_297_; 
if (v_isShared_295_ == 0)
{
v___x_297_ = v___x_294_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v_a_292_);
v___x_297_ = v_reuseFailAlloc_298_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
return v___x_297_;
}
}
}
}
}
else
{
lean_object* v_val_308_; lean_object* v___x_310_; 
lean_inc_ref(v_fst_270_);
lean_dec(v_a_266_);
v_val_308_ = lean_ctor_get(v_fst_270_, 0);
lean_inc(v_val_308_);
lean_dec_ref_known(v_fst_270_, 1);
if (v_isShared_269_ == 0)
{
lean_ctor_set(v___x_268_, 0, v_val_308_);
v___x_310_ = v___x_268_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v_val_308_);
v___x_310_ = v_reuseFailAlloc_311_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
return v___x_310_;
}
}
}
}
else
{
lean_object* v_a_313_; lean_object* v___x_315_; uint8_t v_isShared_316_; uint8_t v_isSharedCheck_320_; 
v_a_313_ = lean_ctor_get(v___x_265_, 0);
v_isSharedCheck_320_ = !lean_is_exclusive(v___x_265_);
if (v_isSharedCheck_320_ == 0)
{
v___x_315_ = v___x_265_;
v_isShared_316_ = v_isSharedCheck_320_;
goto v_resetjp_314_;
}
else
{
lean_inc(v_a_313_);
lean_dec(v___x_265_);
v___x_315_ = lean_box(0);
v_isShared_316_ = v_isSharedCheck_320_;
goto v_resetjp_314_;
}
v_resetjp_314_:
{
lean_object* v___x_318_; 
if (v_isShared_316_ == 0)
{
v___x_318_ = v___x_315_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v_a_313_);
v___x_318_ = v_reuseFailAlloc_319_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
return v___x_318_;
}
}
}
}
}
}
else
{
lean_object* v___x_322_; lean_object* v___x_323_; 
lean_dec(v___x_243_);
lean_dec_ref(v_x_224_);
lean_dec_ref(v_ctx_221_);
v___x_322_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_322_, 0, v___x_222_);
lean_ctor_set_uint8(v___x_322_, 1, v___x_222_);
v___x_323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_323_, 0, v___x_322_);
return v___x_323_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___boxed(lean_object* v_ctx_324_, lean_object* v___x_325_, lean_object* v_x_326_, lean_object* v_x_327_, lean_object* v_x_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_){
_start:
{
uint8_t v___x_20910__boxed_339_; lean_object* v_res_340_; 
v___x_20910__boxed_339_ = lean_unbox(v___x_325_);
v_res_340_ = l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1(v_ctx_324_, v___x_20910__boxed_339_, v_x_326_, v_x_327_, v_x_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_);
lean_dec(v___y_337_);
lean_dec_ref(v___y_336_);
lean_dec(v___y_335_);
lean_dec_ref(v___y_334_);
lean_dec(v___y_333_);
lean_dec_ref(v___y_332_);
lean_dec(v___y_331_);
lean_dec_ref(v___y_330_);
lean_dec(v___y_329_);
return v_res_340_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__0(void){
_start:
{
lean_object* v___x_341_; lean_object* v_dummy_342_; 
v___x_341_ = lean_box(0);
v_dummy_342_ = l_Lean_Expr_sort___override(v___x_341_);
return v_dummy_342_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__6(void){
_start:
{
lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; 
v___x_353_ = lean_box(0);
v___x_354_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__5));
v___x_355_ = l_Lean_mkConst(v___x_354_, v___x_353_);
return v___x_355_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__9(void){
_start:
{
lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_363_ = lean_box(0);
v___x_364_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__8));
v___x_365_ = l_Lean_mkConst(v___x_364_, v___x_363_);
return v___x_365_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__15(void){
_start:
{
lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_378_ = lean_box(0);
v___x_379_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__14));
v___x_380_ = l_Lean_mkConst(v___x_379_, v___x_378_);
return v___x_380_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__20(void){
_start:
{
lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; 
v___x_392_ = lean_box(0);
v___x_393_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__19));
v___x_394_ = l_Lean_mkConst(v___x_393_, v___x_392_);
return v___x_394_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__23(void){
_start:
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_398_ = lean_box(0);
v___x_399_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__22));
v___x_400_ = l_Lean_mkConst(v___x_399_, v___x_398_);
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom(lean_object* v_ctx_401_, lean_object* v_e_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_){
_start:
{
lean_object* v___y_414_; lean_object* v___y_415_; lean_object* v___y_416_; lean_object* v___y_417_; lean_object* v___y_418_; lean_object* v___y_419_; lean_object* v___y_420_; lean_object* v___y_421_; lean_object* v___y_422_; lean_object* v___x_477_; 
lean_inc_ref(v_e_402_);
v___x_477_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_402_, v_a_409_);
if (lean_obj_tag(v___x_477_) == 0)
{
lean_object* v_a_478_; lean_object* v___x_480_; uint8_t v_isShared_481_; uint8_t v_isSharedCheck_606_; 
v_a_478_ = lean_ctor_get(v___x_477_, 0);
v_isSharedCheck_606_ = !lean_is_exclusive(v___x_477_);
if (v_isSharedCheck_606_ == 0)
{
v___x_480_ = v___x_477_;
v_isShared_481_ = v_isSharedCheck_606_;
goto v_resetjp_479_;
}
else
{
lean_inc(v_a_478_);
lean_dec(v___x_477_);
v___x_480_ = lean_box(0);
v_isShared_481_ = v_isSharedCheck_606_;
goto v_resetjp_479_;
}
v_resetjp_479_:
{
lean_object* v___x_482_; uint8_t v___x_483_; 
v___x_482_ = l_Lean_Expr_cleanupAnnotations(v_a_478_);
lean_dec(v_a_478_);
v___x_483_ = l_Lean_Expr_isApp(v___x_482_);
if (v___x_483_ == 0)
{
lean_dec_ref(v___x_482_);
lean_del_object(v___x_480_);
v___y_414_ = v_a_403_;
v___y_415_ = v_a_404_;
v___y_416_ = v_a_405_;
v___y_417_ = v_a_406_;
v___y_418_ = v_a_407_;
v___y_419_ = v_a_408_;
v___y_420_ = v_a_409_;
v___y_421_ = v_a_410_;
v___y_422_ = v_a_411_;
goto v___jp_413_;
}
else
{
lean_object* v___x_484_; lean_object* v___x_485_; uint8_t v___x_486_; 
v___x_484_ = l_Lean_Expr_appFnCleanup___redArg(v___x_482_);
v___x_485_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__5));
v___x_486_ = l_Lean_Expr_isConstOf(v___x_484_, v___x_485_);
if (v___x_486_ == 0)
{
uint8_t v___x_487_; 
v___x_487_ = l_Lean_Expr_isApp(v___x_484_);
if (v___x_487_ == 0)
{
lean_dec_ref(v___x_484_);
lean_dec_ref(v___x_482_);
lean_del_object(v___x_480_);
v___y_414_ = v_a_403_;
v___y_415_ = v_a_404_;
v___y_416_ = v_a_405_;
v___y_417_ = v_a_406_;
v___y_418_ = v_a_407_;
v___y_419_ = v_a_408_;
v___y_420_ = v_a_409_;
v___y_421_ = v_a_410_;
v___y_422_ = v_a_411_;
goto v___jp_413_;
}
else
{
lean_object* v___x_488_; uint8_t v___x_489_; 
v___x_488_ = l_Lean_Expr_appFnCleanup___redArg(v___x_484_);
v___x_489_ = l_Lean_Expr_isApp(v___x_488_);
if (v___x_489_ == 0)
{
lean_dec_ref(v___x_488_);
lean_dec_ref(v___x_484_);
lean_dec_ref(v___x_482_);
lean_del_object(v___x_480_);
v___y_414_ = v_a_403_;
v___y_415_ = v_a_404_;
v___y_416_ = v_a_405_;
v___y_417_ = v_a_406_;
v___y_418_ = v_a_407_;
v___y_419_ = v_a_408_;
v___y_420_ = v_a_409_;
v___y_421_ = v_a_410_;
v___y_422_ = v_a_411_;
goto v___jp_413_;
}
else
{
lean_object* v___x_490_; lean_object* v___x_491_; uint8_t v___x_492_; 
v___x_490_ = l_Lean_Expr_appFnCleanup___redArg(v___x_488_);
v___x_491_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__1));
v___x_492_ = l_Lean_Expr_isConstOf(v___x_490_, v___x_491_);
if (v___x_492_ == 0)
{
uint8_t v___x_493_; 
lean_dec_ref(v___x_488_);
lean_dec_ref(v___x_484_);
lean_dec_ref(v___x_482_);
v___x_493_ = l_Lean_Expr_isApp(v___x_490_);
if (v___x_493_ == 0)
{
lean_dec_ref(v___x_490_);
lean_del_object(v___x_480_);
v___y_414_ = v_a_403_;
v___y_415_ = v_a_404_;
v___y_416_ = v_a_405_;
v___y_417_ = v_a_406_;
v___y_418_ = v_a_407_;
v___y_419_ = v_a_408_;
v___y_420_ = v_a_409_;
v___y_421_ = v_a_410_;
v___y_422_ = v_a_411_;
goto v___jp_413_;
}
else
{
lean_object* v___x_494_; lean_object* v___x_495_; uint8_t v___x_496_; 
v___x_494_ = l_Lean_Expr_appFnCleanup___redArg(v___x_490_);
lean_dec_ref(v___x_490_);
v___x_495_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__13));
v___x_496_ = l_Lean_Expr_isConstOf(v___x_494_, v___x_495_);
lean_dec_ref(v___x_494_);
if (v___x_496_ == 0)
{
lean_del_object(v___x_480_);
v___y_414_ = v_a_403_;
v___y_415_ = v_a_404_;
v___y_416_ = v_a_405_;
v___y_417_ = v_a_406_;
v___y_418_ = v_a_407_;
v___y_419_ = v_a_408_;
v___y_420_ = v_a_409_;
v___y_421_ = v_a_410_;
v___y_422_ = v_a_411_;
goto v___jp_413_;
}
else
{
lean_object* v___x_497_; lean_object* v___x_499_; 
lean_dec_ref(v_e_402_);
lean_dec_ref(v_ctx_401_);
v___x_497_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_497_, 0, v___x_496_);
lean_ctor_set_uint8(v___x_497_, 1, v___x_492_);
if (v_isShared_481_ == 0)
{
lean_ctor_set(v___x_480_, 0, v___x_497_);
v___x_499_ = v___x_480_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_500_; 
v_reuseFailAlloc_500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_500_, 0, v___x_497_);
v___x_499_ = v_reuseFailAlloc_500_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
return v___x_499_;
}
}
}
}
else
{
lean_object* v_arg_501_; lean_object* v_arg_502_; lean_object* v_arg_503_; uint8_t v___x_504_; 
lean_dec_ref(v___x_490_);
v_arg_501_ = lean_ctor_get(v___x_482_, 1);
lean_inc_ref(v_arg_501_);
lean_dec_ref(v___x_482_);
v_arg_502_ = lean_ctor_get(v___x_484_, 1);
lean_inc_ref(v_arg_502_);
lean_dec_ref(v___x_484_);
v_arg_503_ = lean_ctor_get(v___x_488_, 1);
lean_inc_ref(v_arg_503_);
lean_dec_ref(v___x_488_);
v___x_504_ = l_Lean_Expr_isProp(v_arg_503_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; 
lean_dec_ref(v_e_402_);
lean_inc_ref(v_arg_502_);
lean_inc_ref(v_ctx_401_);
v___x_505_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f(v_ctx_401_, v_arg_502_);
if (lean_obj_tag(v___x_505_) == 1)
{
lean_object* v_val_506_; lean_object* v___x_507_; 
v_val_506_ = lean_ctor_get(v___x_505_, 0);
lean_inc(v_val_506_);
lean_dec_ref_known(v___x_505_, 1);
lean_inc_ref(v_arg_501_);
lean_inc_ref(v_ctx_401_);
v___x_507_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f(v_ctx_401_, v_arg_501_);
if (lean_obj_tag(v___x_507_) == 1)
{
lean_object* v_val_508_; lean_object* v_sortInfo_509_; lean_object* v_sort_510_; lean_object* v_bv_511_; lean_object* v_decodeProof_512_; lean_object* v_imageProof_513_; lean_object* v___x_514_; lean_object* v_toSortInfo_515_; lean_object* v_width_516_; lean_object* v_elemList_517_; lean_object* v_elemListLt_518_; lean_object* v_bv_519_; lean_object* v_decodeProof_520_; lean_object* v_imageProof_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; 
lean_del_object(v___x_480_);
v_val_508_ = lean_ctor_get(v___x_507_, 0);
lean_inc(v_val_508_);
lean_dec_ref_known(v___x_507_, 1);
v_sortInfo_509_ = lean_ctor_get(v_ctx_401_, 1);
lean_inc_ref(v_sortInfo_509_);
lean_dec_ref(v_ctx_401_);
v_sort_510_ = lean_ctor_get(v_val_506_, 0);
lean_inc(v_sort_510_);
v_bv_511_ = lean_ctor_get(v_val_506_, 1);
lean_inc_ref_n(v_bv_511_, 2);
v_decodeProof_512_ = lean_ctor_get(v_val_506_, 2);
lean_inc_ref(v_decodeProof_512_);
v_imageProof_513_ = lean_ctor_get(v_val_506_, 3);
lean_inc_ref(v_imageProof_513_);
lean_dec(v_val_506_);
v___x_514_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1(v_sortInfo_509_, v_sort_510_);
lean_dec(v_sort_510_);
lean_dec_ref(v_sortInfo_509_);
v_toSortInfo_515_ = lean_ctor_get(v___x_514_, 0);
lean_inc_ref(v_toSortInfo_515_);
v_width_516_ = lean_ctor_get(v___x_514_, 1);
lean_inc(v_width_516_);
v_elemList_517_ = lean_ctor_get(v___x_514_, 4);
lean_inc_ref(v_elemList_517_);
v_elemListLt_518_ = lean_ctor_get(v___x_514_, 5);
lean_inc_ref(v_elemListLt_518_);
lean_dec_ref(v___x_514_);
v_bv_519_ = lean_ctor_get(v_val_508_, 1);
lean_inc_ref_n(v_bv_519_, 2);
v_decodeProof_520_ = lean_ctor_get(v_val_508_, 2);
lean_inc_ref(v_decodeProof_520_);
v_imageProof_521_ = lean_ctor_get(v_val_508_, 3);
lean_inc_ref(v_imageProof_521_);
lean_dec(v_val_508_);
v___x_522_ = lean_box(0);
v___x_523_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__4, &l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__4_once, _init_l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__4);
v___x_524_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__15, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__15_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__15);
v___x_525_ = l_Lean_mkNatLit(v_width_516_);
lean_inc_ref(v___x_525_);
v___x_526_ = l_Lean_Expr_app___override(v___x_524_, v___x_525_);
v___x_527_ = l_Lean_mkApp3(v___x_523_, v___x_526_, v_bv_511_, v_bv_519_);
v___x_528_ = l_Lean_Meta_Sym_shareCommonInc(v___x_527_, v_a_406_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_);
if (lean_obj_tag(v___x_528_) == 0)
{
lean_object* v_a_529_; lean_object* v___x_531_; uint8_t v_isShared_532_; uint8_t v_isSharedCheck_561_; 
v_a_529_ = lean_ctor_get(v___x_528_, 0);
v_isSharedCheck_561_ = !lean_is_exclusive(v___x_528_);
if (v_isSharedCheck_561_ == 0)
{
v___x_531_ = v___x_528_;
v_isShared_532_ = v_isSharedCheck_561_;
goto v_resetjp_530_;
}
else
{
lean_inc(v_a_529_);
lean_dec(v___x_528_);
v___x_531_ = lean_box(0);
v_isShared_532_ = v_isSharedCheck_561_;
goto v_resetjp_530_;
}
v_resetjp_530_:
{
lean_object* v_level_533_; lean_object* v_elements_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_559_; 
v_level_533_ = lean_ctor_get(v_toSortInfo_515_, 1);
lean_inc(v_level_533_);
v_elements_534_ = lean_ctor_get(v_toSortInfo_515_, 2);
lean_inc_ref(v_elements_534_);
lean_dec_ref(v_toSortInfo_515_);
v___x_535_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__17));
v___x_536_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_536_, 0, v_level_533_);
lean_ctor_set(v___x_536_, 1, v___x_522_);
v___x_537_ = l_Lean_mkConst(v___x_535_, v___x_536_);
v___x_538_ = l_Lean_instInhabitedExpr;
v___x_539_ = lean_unsigned_to_nat(0u);
v___x_540_ = lean_array_get(v___x_538_, v_elements_534_, v___x_539_);
lean_dec_ref(v_elements_534_);
v___x_541_ = lean_unsigned_to_nat(13u);
v___x_542_ = lean_mk_empty_array_with_capacity(v___x_541_);
v___x_543_ = lean_array_push(v___x_542_, v_arg_503_);
v___x_544_ = lean_array_push(v___x_543_, v___x_525_);
v___x_545_ = lean_array_push(v___x_544_, v_elemList_517_);
v___x_546_ = lean_array_push(v___x_545_, v_elemListLt_518_);
v___x_547_ = lean_array_push(v___x_546_, v___x_540_);
v___x_548_ = lean_array_push(v___x_547_, v_arg_502_);
v___x_549_ = lean_array_push(v___x_548_, v_arg_501_);
v___x_550_ = lean_array_push(v___x_549_, v_bv_511_);
v___x_551_ = lean_array_push(v___x_550_, v_bv_519_);
v___x_552_ = lean_array_push(v___x_551_, v_decodeProof_512_);
v___x_553_ = lean_array_push(v___x_552_, v_decodeProof_520_);
v___x_554_ = lean_array_push(v___x_553_, v_imageProof_513_);
v___x_555_ = lean_array_push(v___x_554_, v_imageProof_521_);
v___x_556_ = l_Lean_mkAppN(v___x_537_, v___x_555_);
lean_dec_ref(v___x_555_);
v___x_557_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_557_, 0, v_a_529_);
lean_ctor_set(v___x_557_, 1, v___x_556_);
lean_ctor_set_uint8(v___x_557_, sizeof(void*)*2, v___x_492_);
lean_ctor_set_uint8(v___x_557_, sizeof(void*)*2 + 1, v___x_504_);
if (v_isShared_532_ == 0)
{
lean_ctor_set(v___x_531_, 0, v___x_557_);
v___x_559_ = v___x_531_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v___x_557_);
v___x_559_ = v_reuseFailAlloc_560_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
return v___x_559_;
}
}
}
else
{
lean_object* v_a_562_; lean_object* v___x_564_; uint8_t v_isShared_565_; uint8_t v_isSharedCheck_569_; 
lean_dec_ref(v___x_525_);
lean_dec_ref(v_imageProof_521_);
lean_dec_ref(v_decodeProof_520_);
lean_dec_ref(v_bv_519_);
lean_dec_ref(v_elemListLt_518_);
lean_dec_ref(v_elemList_517_);
lean_dec_ref(v_toSortInfo_515_);
lean_dec_ref(v_imageProof_513_);
lean_dec_ref(v_decodeProof_512_);
lean_dec_ref(v_bv_511_);
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_arg_502_);
lean_dec_ref(v_arg_501_);
v_a_562_ = lean_ctor_get(v___x_528_, 0);
v_isSharedCheck_569_ = !lean_is_exclusive(v___x_528_);
if (v_isSharedCheck_569_ == 0)
{
v___x_564_ = v___x_528_;
v_isShared_565_ = v_isSharedCheck_569_;
goto v_resetjp_563_;
}
else
{
lean_inc(v_a_562_);
lean_dec(v___x_528_);
v___x_564_ = lean_box(0);
v_isShared_565_ = v_isSharedCheck_569_;
goto v_resetjp_563_;
}
v_resetjp_563_:
{
lean_object* v___x_567_; 
if (v_isShared_565_ == 0)
{
v___x_567_ = v___x_564_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v_a_562_);
v___x_567_ = v_reuseFailAlloc_568_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
return v___x_567_;
}
}
}
}
else
{
lean_object* v___x_570_; lean_object* v___x_572_; 
lean_dec(v___x_507_);
lean_dec(v_val_506_);
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_arg_502_);
lean_dec_ref(v_arg_501_);
lean_dec_ref(v_ctx_401_);
v___x_570_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_570_, 0, v___x_504_);
lean_ctor_set_uint8(v___x_570_, 1, v___x_504_);
if (v_isShared_481_ == 0)
{
lean_ctor_set(v___x_480_, 0, v___x_570_);
v___x_572_ = v___x_480_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v___x_570_);
v___x_572_ = v_reuseFailAlloc_573_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
return v___x_572_;
}
}
}
else
{
lean_object* v___x_574_; lean_object* v___x_576_; 
lean_dec(v___x_505_);
lean_dec_ref(v_arg_503_);
lean_dec_ref(v_arg_502_);
lean_dec_ref(v_arg_501_);
lean_dec_ref(v_ctx_401_);
v___x_574_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_574_, 0, v___x_504_);
lean_ctor_set_uint8(v___x_574_, 1, v___x_504_);
if (v_isShared_481_ == 0)
{
lean_ctor_set(v___x_480_, 0, v___x_574_);
v___x_576_ = v___x_480_;
goto v_reusejp_575_;
}
else
{
lean_object* v_reuseFailAlloc_577_; 
v_reuseFailAlloc_577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_577_, 0, v___x_574_);
v___x_576_ = v_reuseFailAlloc_577_;
goto v_reusejp_575_;
}
v_reusejp_575_:
{
return v___x_576_;
}
}
}
else
{
lean_object* v___x_578_; lean_object* v___x_579_; 
lean_dec_ref(v_arg_503_);
lean_del_object(v___x_480_);
lean_dec_ref(v_ctx_401_);
lean_inc_ref(v_arg_501_);
lean_inc_ref(v_arg_502_);
v___x_578_ = l_Lean_mkIff(v_arg_502_, v_arg_501_);
v___x_579_ = l_Lean_Meta_Sym_shareCommonInc(v___x_578_, v_a_406_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_);
if (lean_obj_tag(v___x_579_) == 0)
{
lean_object* v_a_580_; lean_object* v___x_582_; uint8_t v_isShared_583_; uint8_t v_isSharedCheck_592_; 
v_a_580_ = lean_ctor_get(v___x_579_, 0);
v_isSharedCheck_592_ = !lean_is_exclusive(v___x_579_);
if (v_isSharedCheck_592_ == 0)
{
v___x_582_ = v___x_579_;
v_isShared_583_ = v_isSharedCheck_592_;
goto v_resetjp_581_;
}
else
{
lean_inc(v_a_580_);
lean_dec(v___x_579_);
v___x_582_ = lean_box(0);
v_isShared_583_ = v_isSharedCheck_592_;
goto v_resetjp_581_;
}
v_resetjp_581_:
{
lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_590_; 
v___x_584_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__20, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__20_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__20);
v___x_585_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__23, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__23_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__23);
v___x_586_ = l_Lean_mkAppB(v___x_585_, v_arg_502_, v_arg_501_);
lean_inc(v_a_580_);
v___x_587_ = l_Lean_mkApp3(v___x_584_, v_e_402_, v_a_580_, v___x_586_);
v___x_588_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_588_, 0, v_a_580_);
lean_ctor_set(v___x_588_, 1, v___x_587_);
lean_ctor_set_uint8(v___x_588_, sizeof(void*)*2, v___x_486_);
lean_ctor_set_uint8(v___x_588_, sizeof(void*)*2 + 1, v___x_486_);
if (v_isShared_583_ == 0)
{
lean_ctor_set(v___x_582_, 0, v___x_588_);
v___x_590_ = v___x_582_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v___x_588_);
v___x_590_ = v_reuseFailAlloc_591_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
return v___x_590_;
}
}
}
else
{
lean_object* v_a_593_; lean_object* v___x_595_; uint8_t v_isShared_596_; uint8_t v_isSharedCheck_600_; 
lean_dec_ref(v_arg_502_);
lean_dec_ref(v_arg_501_);
lean_dec_ref(v_e_402_);
v_a_593_ = lean_ctor_get(v___x_579_, 0);
v_isSharedCheck_600_ = !lean_is_exclusive(v___x_579_);
if (v_isSharedCheck_600_ == 0)
{
v___x_595_ = v___x_579_;
v_isShared_596_ = v_isSharedCheck_600_;
goto v_resetjp_594_;
}
else
{
lean_inc(v_a_593_);
lean_dec(v___x_579_);
v___x_595_ = lean_box(0);
v_isShared_596_ = v_isSharedCheck_600_;
goto v_resetjp_594_;
}
v_resetjp_594_:
{
lean_object* v___x_598_; 
if (v_isShared_596_ == 0)
{
v___x_598_ = v___x_595_;
goto v_reusejp_597_;
}
else
{
lean_object* v_reuseFailAlloc_599_; 
v_reuseFailAlloc_599_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_599_, 0, v_a_593_);
v___x_598_ = v_reuseFailAlloc_599_;
goto v_reusejp_597_;
}
v_reusejp_597_:
{
return v___x_598_;
}
}
}
}
}
}
}
}
else
{
uint8_t v___x_601_; lean_object* v___x_602_; lean_object* v___x_604_; 
lean_dec_ref(v___x_484_);
lean_dec_ref(v___x_482_);
lean_dec_ref(v_e_402_);
lean_dec_ref(v_ctx_401_);
v___x_601_ = 0;
v___x_602_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_602_, 0, v___x_486_);
lean_ctor_set_uint8(v___x_602_, 1, v___x_601_);
if (v_isShared_481_ == 0)
{
lean_ctor_set(v___x_480_, 0, v___x_602_);
v___x_604_ = v___x_480_;
goto v_reusejp_603_;
}
else
{
lean_object* v_reuseFailAlloc_605_; 
v_reuseFailAlloc_605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_605_, 0, v___x_602_);
v___x_604_ = v_reuseFailAlloc_605_;
goto v_reusejp_603_;
}
v_reusejp_603_:
{
return v___x_604_;
}
}
}
}
}
else
{
lean_object* v_a_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_614_; 
lean_dec_ref(v_e_402_);
lean_dec_ref(v_ctx_401_);
v_a_607_ = lean_ctor_get(v___x_477_, 0);
v_isSharedCheck_614_ = !lean_is_exclusive(v___x_477_);
if (v_isSharedCheck_614_ == 0)
{
v___x_609_ = v___x_477_;
v_isShared_610_ = v_isSharedCheck_614_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_a_607_);
lean_dec(v___x_477_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_614_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
lean_object* v___x_612_; 
if (v_isShared_610_ == 0)
{
v___x_612_ = v___x_609_;
goto v_reusejp_611_;
}
else
{
lean_object* v_reuseFailAlloc_613_; 
v_reuseFailAlloc_613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_613_, 0, v_a_607_);
v___x_612_ = v_reuseFailAlloc_613_;
goto v_reusejp_611_;
}
v_reusejp_611_:
{
return v___x_612_;
}
}
}
v___jp_413_:
{
uint8_t v___x_423_; 
v___x_423_ = l_Lean_Expr_isFVar(v_e_402_);
if (v___x_423_ == 0)
{
lean_object* v_dummy_424_; lean_object* v_nargs_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; 
v_dummy_424_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__0, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__0_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__0);
v_nargs_425_ = l_Lean_Expr_getAppNumArgs(v_e_402_);
lean_inc(v_nargs_425_);
v___x_426_ = lean_mk_array(v_nargs_425_, v_dummy_424_);
v___x_427_ = lean_unsigned_to_nat(1u);
v___x_428_ = lean_nat_sub(v_nargs_425_, v___x_427_);
lean_dec(v_nargs_425_);
v___x_429_ = l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1(v_ctx_401_, v___x_423_, v_e_402_, v___x_426_, v___x_428_, v___y_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
return v___x_429_;
}
else
{
lean_object* v___x_430_; lean_object* v___x_431_; 
lean_dec_ref(v_ctx_401_);
v___x_430_ = l_Lean_Expr_fvarId_x21(v_e_402_);
v___x_431_ = l_Lean_FVarId_getType___redArg(v___x_430_, v___y_419_, v___y_421_, v___y_422_);
if (lean_obj_tag(v___x_431_) == 0)
{
lean_object* v_a_432_; lean_object* v___x_434_; uint8_t v_isShared_435_; uint8_t v_isSharedCheck_468_; 
v_a_432_ = lean_ctor_get(v___x_431_, 0);
v_isSharedCheck_468_ = !lean_is_exclusive(v___x_431_);
if (v_isSharedCheck_468_ == 0)
{
v___x_434_ = v___x_431_;
v_isShared_435_ = v_isSharedCheck_468_;
goto v_resetjp_433_;
}
else
{
lean_inc(v_a_432_);
lean_dec(v___x_431_);
v___x_434_ = lean_box(0);
v_isShared_435_ = v_isSharedCheck_468_;
goto v_resetjp_433_;
}
v_resetjp_433_:
{
uint8_t v___x_436_; 
v___x_436_ = l_Lean_Expr_isProp(v_a_432_);
lean_dec(v_a_432_);
if (v___x_436_ == 0)
{
lean_object* v___x_437_; lean_object* v___x_439_; 
lean_dec_ref(v_e_402_);
v___x_437_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_437_, 0, v___x_436_);
lean_ctor_set_uint8(v___x_437_, 1, v___x_436_);
if (v_isShared_435_ == 0)
{
lean_ctor_set(v___x_434_, 0, v___x_437_);
v___x_439_ = v___x_434_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_440_; 
v_reuseFailAlloc_440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_440_, 0, v___x_437_);
v___x_439_ = v_reuseFailAlloc_440_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
return v___x_439_;
}
}
else
{
lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; 
lean_del_object(v___x_434_);
v___x_441_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__4, &l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__4_once, _init_l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__4);
v___x_442_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__7, &l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__7_once, _init_l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__7);
v___x_443_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__6);
lean_inc_ref(v_e_402_);
v___x_444_ = l_Lean_Expr_app___override(v___x_443_, v_e_402_);
v___x_445_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__10, &l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__10_once, _init_l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__10);
v___x_446_ = l_Lean_mkApp3(v___x_441_, v___x_442_, v___x_444_, v___x_445_);
v___x_447_ = l_Lean_Meta_Sym_shareCommonInc(v___x_446_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
if (lean_obj_tag(v___x_447_) == 0)
{
lean_object* v_a_448_; lean_object* v___x_450_; uint8_t v_isShared_451_; uint8_t v_isSharedCheck_459_; 
v_a_448_ = lean_ctor_get(v___x_447_, 0);
v_isSharedCheck_459_ = !lean_is_exclusive(v___x_447_);
if (v_isSharedCheck_459_ == 0)
{
v___x_450_ = v___x_447_;
v_isShared_451_ = v_isSharedCheck_459_;
goto v_resetjp_449_;
}
else
{
lean_inc(v_a_448_);
lean_dec(v___x_447_);
v___x_450_ = lean_box(0);
v_isShared_451_ = v_isSharedCheck_459_;
goto v_resetjp_449_;
}
v_resetjp_449_:
{
lean_object* v___x_452_; lean_object* v___x_453_; uint8_t v___x_454_; lean_object* v___x_455_; lean_object* v___x_457_; 
v___x_452_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__9, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__9_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__9);
v___x_453_ = l_Lean_Expr_app___override(v___x_452_, v_e_402_);
v___x_454_ = 0;
v___x_455_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_455_, 0, v_a_448_);
lean_ctor_set(v___x_455_, 1, v___x_453_);
lean_ctor_set_uint8(v___x_455_, sizeof(void*)*2, v___x_423_);
lean_ctor_set_uint8(v___x_455_, sizeof(void*)*2 + 1, v___x_454_);
if (v_isShared_451_ == 0)
{
lean_ctor_set(v___x_450_, 0, v___x_455_);
v___x_457_ = v___x_450_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v___x_455_);
v___x_457_ = v_reuseFailAlloc_458_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
return v___x_457_;
}
}
}
else
{
lean_object* v_a_460_; lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_467_; 
lean_dec_ref(v_e_402_);
v_a_460_ = lean_ctor_get(v___x_447_, 0);
v_isSharedCheck_467_ = !lean_is_exclusive(v___x_447_);
if (v_isSharedCheck_467_ == 0)
{
v___x_462_ = v___x_447_;
v_isShared_463_ = v_isSharedCheck_467_;
goto v_resetjp_461_;
}
else
{
lean_inc(v_a_460_);
lean_dec(v___x_447_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_467_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v___x_465_; 
if (v_isShared_463_ == 0)
{
v___x_465_ = v___x_462_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_a_460_);
v___x_465_ = v_reuseFailAlloc_466_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
return v___x_465_;
}
}
}
}
}
}
else
{
lean_object* v_a_469_; lean_object* v___x_471_; uint8_t v_isShared_472_; uint8_t v_isSharedCheck_476_; 
lean_dec_ref(v_e_402_);
v_a_469_ = lean_ctor_get(v___x_431_, 0);
v_isSharedCheck_476_ = !lean_is_exclusive(v___x_431_);
if (v_isSharedCheck_476_ == 0)
{
v___x_471_ = v___x_431_;
v_isShared_472_ = v_isSharedCheck_476_;
goto v_resetjp_470_;
}
else
{
lean_inc(v_a_469_);
lean_dec(v___x_431_);
v___x_471_ = lean_box(0);
v_isShared_472_ = v_isSharedCheck_476_;
goto v_resetjp_470_;
}
v_resetjp_470_:
{
lean_object* v___x_474_; 
if (v_isShared_472_ == 0)
{
v___x_474_ = v___x_471_;
goto v_reusejp_473_;
}
else
{
lean_object* v_reuseFailAlloc_475_; 
v_reuseFailAlloc_475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_475_, 0, v_a_469_);
v___x_474_ = v_reuseFailAlloc_475_;
goto v_reusejp_473_;
}
v_reusejp_473_:
{
return v___x_474_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___boxed(lean_object* v_ctx_615_, lean_object* v_e_616_, lean_object* v_a_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_){
_start:
{
lean_object* v_res_627_; 
v_res_627_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom(v_ctx_615_, v_e_616_, v_a_617_, v_a_618_, v_a_619_, v_a_620_, v_a_621_, v_a_622_, v_a_623_, v_a_624_, v_a_625_);
lean_dec(v_a_625_);
lean_dec_ref(v_a_624_);
lean_dec(v_a_623_);
lean_dec_ref(v_a_622_);
lean_dec(v_a_621_);
lean_dec_ref(v_a_620_);
lean_dec(v_a_619_);
lean_dec_ref(v_a_618_);
lean_dec(v_a_617_);
return v_res_627_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__0(lean_object* v_ctx_628_, uint8_t v___x_629_, lean_object* v_as_630_, size_t v_sz_631_, size_t v_i_632_, lean_object* v_b_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_){
_start:
{
lean_object* v___x_644_; 
v___x_644_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__0___redArg(v_ctx_628_, v___x_629_, v_as_630_, v_sz_631_, v_i_632_, v_b_633_);
return v___x_644_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__0___boxed(lean_object* v_ctx_645_, lean_object* v___x_646_, lean_object* v_as_647_, lean_object* v_sz_648_, lean_object* v_i_649_, lean_object* v_b_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_){
_start:
{
uint8_t v___x_21729__boxed_661_; size_t v_sz_boxed_662_; size_t v_i_boxed_663_; lean_object* v_res_664_; 
v___x_21729__boxed_661_ = lean_unbox(v___x_646_);
v_sz_boxed_662_ = lean_unbox_usize(v_sz_648_);
lean_dec(v_sz_648_);
v_i_boxed_663_ = lean_unbox_usize(v_i_649_);
lean_dec(v_i_649_);
v_res_664_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__0(v_ctx_645_, v___x_21729__boxed_661_, v_as_647_, v_sz_boxed_662_, v_i_boxed_663_, v_b_650_, v___y_651_, v___y_652_, v___y_653_, v___y_654_, v___y_655_, v___y_656_, v___y_657_, v___y_658_, v___y_659_);
lean_dec(v___y_659_);
lean_dec_ref(v___y_658_);
lean_dec(v___y_657_);
lean_dec_ref(v___y_656_);
lean_dec(v___y_655_);
lean_dec_ref(v___y_654_);
lean_dec(v___y_653_);
lean_dec_ref(v___y_652_);
lean_dec(v___y_651_);
lean_dec_ref(v_as_647_);
return v_res_664_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_665_; 
v___x_665_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_665_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_666_; lean_object* v___x_667_; 
v___x_666_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___closed__0, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___closed__0);
v___x_667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_667_, 0, v___x_666_);
return v___x_667_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg(lean_object* v_ctx_668_, lean_object* v_x_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_){
_start:
{
lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; 
v___x_677_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___closed__1);
v___x_678_ = lean_st_mk_ref(v___x_677_);
lean_inc(v_a_675_);
lean_inc_ref(v_a_674_);
lean_inc(v_a_673_);
lean_inc_ref(v_a_672_);
lean_inc(v_a_671_);
lean_inc_ref(v_a_670_);
lean_inc(v___x_678_);
v___x_679_ = lean_apply_9(v_x_669_, v_ctx_668_, v___x_678_, v_a_670_, v_a_671_, v_a_672_, v_a_673_, v_a_674_, v_a_675_, lean_box(0));
if (lean_obj_tag(v___x_679_) == 0)
{
lean_object* v_a_680_; lean_object* v___x_682_; uint8_t v_isShared_683_; uint8_t v_isSharedCheck_688_; 
v_a_680_ = lean_ctor_get(v___x_679_, 0);
v_isSharedCheck_688_ = !lean_is_exclusive(v___x_679_);
if (v_isSharedCheck_688_ == 0)
{
v___x_682_ = v___x_679_;
v_isShared_683_ = v_isSharedCheck_688_;
goto v_resetjp_681_;
}
else
{
lean_inc(v_a_680_);
lean_dec(v___x_679_);
v___x_682_ = lean_box(0);
v_isShared_683_ = v_isSharedCheck_688_;
goto v_resetjp_681_;
}
v_resetjp_681_:
{
lean_object* v___x_684_; lean_object* v___x_686_; 
v___x_684_ = lean_st_ref_get(v___x_678_);
lean_dec(v___x_678_);
lean_dec(v___x_684_);
if (v_isShared_683_ == 0)
{
v___x_686_ = v___x_682_;
goto v_reusejp_685_;
}
else
{
lean_object* v_reuseFailAlloc_687_; 
v_reuseFailAlloc_687_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_687_, 0, v_a_680_);
v___x_686_ = v_reuseFailAlloc_687_;
goto v_reusejp_685_;
}
v_reusejp_685_:
{
return v___x_686_;
}
}
}
else
{
lean_dec(v___x_678_);
return v___x_679_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___boxed(lean_object* v_ctx_689_, lean_object* v_x_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_){
_start:
{
lean_object* v_res_698_; 
v_res_698_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg(v_ctx_689_, v_x_690_, v_a_691_, v_a_692_, v_a_693_, v_a_694_, v_a_695_, v_a_696_);
lean_dec(v_a_696_);
lean_dec_ref(v_a_695_);
lean_dec(v_a_694_);
lean_dec_ref(v_a_693_);
lean_dec(v_a_692_);
lean_dec_ref(v_a_691_);
return v_res_698_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run(lean_object* v_00_u03b1_699_, lean_object* v_ctx_700_, lean_object* v_x_701_, lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_){
_start:
{
lean_object* v___x_709_; 
v___x_709_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg(v_ctx_700_, v_x_701_, v_a_702_, v_a_703_, v_a_704_, v_a_705_, v_a_706_, v_a_707_);
return v___x_709_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___boxed(lean_object* v_00_u03b1_710_, lean_object* v_ctx_711_, lean_object* v_x_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_){
_start:
{
lean_object* v_res_720_; 
v_res_720_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run(v_00_u03b1_710_, v_ctx_711_, v_x_712_, v_a_713_, v_a_714_, v_a_715_, v_a_716_, v_a_717_, v_a_718_);
lean_dec(v_a_718_);
lean_dec_ref(v_a_717_);
lean_dec(v_a_716_);
lean_dec_ref(v_a_715_);
lean_dec(v_a_714_);
lean_dec_ref(v_a_713_);
return v_res_720_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_withVarMap___redArg(lean_object* v_varMap_721_, lean_object* v_x_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_){
_start:
{
lean_object* v_predInfo_732_; lean_object* v_sortInfo_733_; lean_object* v_sortMap_734_; lean_object* v___x_735_; lean_object* v___x_736_; 
v_predInfo_732_ = lean_ctor_get(v_a_723_, 0);
v_sortInfo_733_ = lean_ctor_get(v_a_723_, 1);
v_sortMap_734_ = lean_ctor_get(v_a_723_, 2);
lean_inc_ref(v_sortMap_734_);
lean_inc_ref(v_sortInfo_733_);
lean_inc_ref(v_predInfo_732_);
v___x_735_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_735_, 0, v_predInfo_732_);
lean_ctor_set(v___x_735_, 1, v_sortInfo_733_);
lean_ctor_set(v___x_735_, 2, v_sortMap_734_);
lean_ctor_set(v___x_735_, 3, v_varMap_721_);
lean_inc(v_a_730_);
lean_inc_ref(v_a_729_);
lean_inc(v_a_728_);
lean_inc_ref(v_a_727_);
lean_inc(v_a_726_);
lean_inc_ref(v_a_725_);
lean_inc(v_a_724_);
v___x_736_ = lean_apply_9(v_x_722_, v___x_735_, v_a_724_, v_a_725_, v_a_726_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, lean_box(0));
return v___x_736_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_withVarMap___redArg___boxed(lean_object* v_varMap_737_, lean_object* v_x_738_, lean_object* v_a_739_, lean_object* v_a_740_, lean_object* v_a_741_, lean_object* v_a_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_){
_start:
{
lean_object* v_res_748_; 
v_res_748_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_withVarMap___redArg(v_varMap_737_, v_x_738_, v_a_739_, v_a_740_, v_a_741_, v_a_742_, v_a_743_, v_a_744_, v_a_745_, v_a_746_);
lean_dec(v_a_746_);
lean_dec_ref(v_a_745_);
lean_dec(v_a_744_);
lean_dec_ref(v_a_743_);
lean_dec(v_a_742_);
lean_dec_ref(v_a_741_);
lean_dec(v_a_740_);
lean_dec_ref(v_a_739_);
return v_res_748_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_withVarMap(lean_object* v_00_u03b1_749_, lean_object* v_varMap_750_, lean_object* v_x_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_){
_start:
{
lean_object* v_predInfo_761_; lean_object* v_sortInfo_762_; lean_object* v_sortMap_763_; lean_object* v___x_764_; lean_object* v___x_765_; 
v_predInfo_761_ = lean_ctor_get(v_a_752_, 0);
v_sortInfo_762_ = lean_ctor_get(v_a_752_, 1);
v_sortMap_763_ = lean_ctor_get(v_a_752_, 2);
lean_inc_ref(v_sortMap_763_);
lean_inc_ref(v_sortInfo_762_);
lean_inc_ref(v_predInfo_761_);
v___x_764_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_764_, 0, v_predInfo_761_);
lean_ctor_set(v___x_764_, 1, v_sortInfo_762_);
lean_ctor_set(v___x_764_, 2, v_sortMap_763_);
lean_ctor_set(v___x_764_, 3, v_varMap_750_);
lean_inc(v_a_759_);
lean_inc_ref(v_a_758_);
lean_inc(v_a_757_);
lean_inc_ref(v_a_756_);
lean_inc(v_a_755_);
lean_inc_ref(v_a_754_);
lean_inc(v_a_753_);
v___x_765_ = lean_apply_9(v_x_751_, v___x_764_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_, v_a_759_, lean_box(0));
return v___x_765_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_withVarMap___boxed(lean_object* v_00_u03b1_766_, lean_object* v_varMap_767_, lean_object* v_x_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_){
_start:
{
lean_object* v_res_778_; 
v_res_778_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_withVarMap(v_00_u03b1_766_, v_varMap_767_, v_x_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_);
lean_dec(v_a_776_);
lean_dec_ref(v_a_775_);
lean_dec(v_a_774_);
lean_dec_ref(v_a_773_);
lean_dec(v_a_772_);
lean_dec_ref(v_a_771_);
lean_dec(v_a_770_);
lean_dec_ref(v_a_769_);
return v_res_778_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg___closed__1(void){
_start:
{
lean_object* v___x_780_; lean_object* v___f_781_; 
v___x_780_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_EPR_instDecidableEqSortId___boxed), 2, 0);
v___f_781_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_781_, 0, v___x_780_);
return v___f_781_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg(lean_object* v_sort_782_, lean_object* v_a_783_){
_start:
{
lean_object* v_sortInfo_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___f_788_; lean_object* v___x_789_; lean_object* v___x_790_; 
v_sortInfo_785_ = lean_ctor_get(v_a_783_, 1);
v___x_786_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg___closed__0));
v___x_787_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default;
v___f_788_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg___closed__1);
v___x_789_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___redArg(v___f_788_, v___x_786_, v___x_787_, v_sortInfo_785_, v_sort_782_);
v___x_790_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_790_, 0, v___x_789_);
return v___x_790_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg___boxed(lean_object* v_sort_791_, lean_object* v_a_792_, lean_object* v_a_793_){
_start:
{
lean_object* v_res_794_; 
v_res_794_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg(v_sort_791_, v_a_792_);
lean_dec_ref(v_a_792_);
return v_res_794_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo(lean_object* v_sort_795_, lean_object* v_a_796_, lean_object* v_a_797_, lean_object* v_a_798_, lean_object* v_a_799_, lean_object* v_a_800_, lean_object* v_a_801_, lean_object* v_a_802_, lean_object* v_a_803_){
_start:
{
lean_object* v_sortInfo_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___f_808_; lean_object* v___x_809_; lean_object* v___x_810_; 
v_sortInfo_805_ = lean_ctor_get(v_a_796_, 1);
v___x_806_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg___closed__0));
v___x_807_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default;
v___f_808_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___redArg___closed__1);
v___x_809_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___redArg(v___f_808_, v___x_806_, v___x_807_, v_sortInfo_805_, v_sort_795_);
v___x_810_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_810_, 0, v___x_809_);
return v___x_810_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo___boxed(lean_object* v_sort_811_, lean_object* v_a_812_, lean_object* v_a_813_, lean_object* v_a_814_, lean_object* v_a_815_, lean_object* v_a_816_, lean_object* v_a_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_){
_start:
{
lean_object* v_res_821_; 
v_res_821_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_getSortInfo(v_sort_811_, v_a_812_, v_a_813_, v_a_814_, v_a_815_, v_a_816_, v_a_817_, v_a_818_, v_a_819_);
lean_dec(v_a_819_);
lean_dec_ref(v_a_818_);
lean_dec(v_a_817_);
lean_dec_ref(v_a_816_);
lean_dec(v_a_815_);
lean_dec_ref(v_a_814_);
lean_dec(v_a_813_);
lean_dec_ref(v_a_812_);
return v_res_821_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp_takeSimpCache___redArg(lean_object* v_a_822_){
_start:
{
lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; 
v___x_824_ = lean_st_ref_take(v_a_822_);
v___x_825_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___closed__1);
v___x_826_ = lean_st_ref_put(v_a_822_, v___x_825_);
v___x_827_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_827_, 0, v___x_824_);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp_takeSimpCache___redArg___boxed(lean_object* v_a_828_, lean_object* v_a_829_){
_start:
{
lean_object* v_res_830_; 
v_res_830_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp_takeSimpCache___redArg(v_a_828_);
lean_dec(v_a_828_);
return v_res_830_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp_takeSimpCache(lean_object* v_a_831_, lean_object* v_a_832_, lean_object* v_a_833_, lean_object* v_a_834_, lean_object* v_a_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v_a_838_){
_start:
{
lean_object* v___x_840_; 
v___x_840_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp_takeSimpCache___redArg(v_a_832_);
return v___x_840_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp_takeSimpCache___boxed(lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_){
_start:
{
lean_object* v_res_850_; 
v_res_850_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp_takeSimpCache(v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_);
lean_dec(v_a_848_);
lean_dec_ref(v_a_847_);
lean_dec(v_a_846_);
lean_dec_ref(v_a_845_);
lean_dec(v_a_844_);
lean_dec_ref(v_a_843_);
lean_dec(v_a_842_);
lean_dec_ref(v_a_841_);
return v_res_850_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___lam__0(lean_object* v_x_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_){
_start:
{
lean_object* v___x_864_; lean_object* v___x_865_; 
v___x_864_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___lam__0___closed__0));
v___x_865_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_865_, 0, v___x_864_);
return v___x_865_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___lam__0___boxed(lean_object* v_x_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_){
_start:
{
lean_object* v_res_877_; 
v_res_877_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___lam__0(v_x_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_, v___y_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_);
lean_dec(v___y_875_);
lean_dec_ref(v___y_874_);
lean_dec(v___y_873_);
lean_dec_ref(v___y_872_);
lean_dec(v___y_871_);
lean_dec_ref(v___y_870_);
lean_dec(v___y_869_);
lean_dec_ref(v___y_868_);
lean_dec(v___y_867_);
lean_dec_ref(v_x_866_);
return v_res_877_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__4(void){
_start:
{
lean_object* v___x_886_; lean_object* v___x_887_; 
v___x_886_ = lean_unsigned_to_nat(0u);
v___x_887_ = l_Lean_Level_ofNat(v___x_886_);
return v___x_887_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__5(void){
_start:
{
lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; 
v___x_888_ = lean_box(0);
v___x_889_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__4, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__4_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__4);
v___x_890_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_890_, 0, v___x_889_);
lean_ctor_set(v___x_890_, 1, v___x_888_);
return v___x_890_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__6(void){
_start:
{
lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; 
v___x_891_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__5, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__5_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__5);
v___x_892_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__3));
v___x_893_ = l_Lean_mkConst(v___x_892_, v___x_891_);
return v___x_893_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp(lean_object* v_type_894_, lean_object* v_value_895_, lean_object* v_a_896_, lean_object* v_a_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_){
_start:
{
lean_object* v___f_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v_a_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; 
v___f_905_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__0));
lean_inc_ref(v_a_896_);
v___x_906_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___boxed), 12, 1);
lean_closure_set(v___x_906_, 0, v_a_896_);
v___x_907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_907_, 0, v___x_906_);
lean_ctor_set(v___x_907_, 1, v___f_905_);
v___x_908_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp_takeSimpCache___redArg(v_a_897_);
v_a_909_ = lean_ctor_get(v___x_908_, 0);
lean_inc(v_a_909_);
lean_dec_ref(v___x_908_);
v___x_910_ = lean_unsigned_to_nat(0u);
v___x_911_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg___closed__1);
v___x_912_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_912_, 0, v___x_910_);
lean_ctor_set(v___x_912_, 1, v_a_909_);
lean_ctor_set(v___x_912_, 2, v___x_911_);
lean_ctor_set(v___x_912_, 3, v___x_911_);
lean_inc_ref(v_type_894_);
v___x_913_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_913_, 0, v_type_894_);
v___x_914_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__1));
v___x_915_ = l_Lean_Meta_Sym_Simp_SimpM_run___redArg(v___x_913_, v___x_907_, v___x_914_, v___x_912_, v_a_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_);
if (lean_obj_tag(v___x_915_) == 0)
{
lean_object* v_a_916_; lean_object* v___x_918_; uint8_t v_isShared_919_; uint8_t v_isSharedCheck_945_; 
v_a_916_ = lean_ctor_get(v___x_915_, 0);
v_isSharedCheck_945_ = !lean_is_exclusive(v___x_915_);
if (v_isSharedCheck_945_ == 0)
{
v___x_918_ = v___x_915_;
v_isShared_919_ = v_isSharedCheck_945_;
goto v_resetjp_917_;
}
else
{
lean_inc(v_a_916_);
lean_dec(v___x_915_);
v___x_918_ = lean_box(0);
v_isShared_919_ = v_isSharedCheck_945_;
goto v_resetjp_917_;
}
v_resetjp_917_:
{
lean_object* v_fst_920_; lean_object* v_snd_921_; lean_object* v___x_923_; uint8_t v_isShared_924_; uint8_t v_isSharedCheck_944_; 
v_fst_920_ = lean_ctor_get(v_a_916_, 0);
v_snd_921_ = lean_ctor_get(v_a_916_, 1);
v_isSharedCheck_944_ = !lean_is_exclusive(v_a_916_);
if (v_isSharedCheck_944_ == 0)
{
v___x_923_ = v_a_916_;
v_isShared_924_ = v_isSharedCheck_944_;
goto v_resetjp_922_;
}
else
{
lean_inc(v_snd_921_);
lean_inc(v_fst_920_);
lean_dec(v_a_916_);
v___x_923_ = lean_box(0);
v_isShared_924_ = v_isSharedCheck_944_;
goto v_resetjp_922_;
}
v_resetjp_922_:
{
lean_object* v___x_925_; lean_object* v_persistentCache_926_; lean_object* v___x_927_; 
v___x_925_ = lean_st_ref_take(v_a_897_);
lean_dec(v___x_925_);
v_persistentCache_926_ = lean_ctor_get(v_snd_921_, 1);
lean_inc_ref(v_persistentCache_926_);
lean_dec(v_snd_921_);
v___x_927_ = lean_st_ref_put(v_a_897_, v_persistentCache_926_);
if (lean_obj_tag(v_fst_920_) == 0)
{
lean_object* v___x_929_; 
lean_dec_ref_known(v_fst_920_, 0);
if (v_isShared_924_ == 0)
{
lean_ctor_set(v___x_923_, 1, v_value_895_);
lean_ctor_set(v___x_923_, 0, v_type_894_);
v___x_929_ = v___x_923_;
goto v_reusejp_928_;
}
else
{
lean_object* v_reuseFailAlloc_933_; 
v_reuseFailAlloc_933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_933_, 0, v_type_894_);
lean_ctor_set(v_reuseFailAlloc_933_, 1, v_value_895_);
v___x_929_ = v_reuseFailAlloc_933_;
goto v_reusejp_928_;
}
v_reusejp_928_:
{
lean_object* v___x_931_; 
if (v_isShared_919_ == 0)
{
lean_ctor_set(v___x_918_, 0, v___x_929_);
v___x_931_ = v___x_918_;
goto v_reusejp_930_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v___x_929_);
v___x_931_ = v_reuseFailAlloc_932_;
goto v_reusejp_930_;
}
v_reusejp_930_:
{
return v___x_931_;
}
}
}
else
{
lean_object* v_e_x27_934_; lean_object* v_proof_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_939_; 
v_e_x27_934_ = lean_ctor_get(v_fst_920_, 0);
lean_inc_ref_n(v_e_x27_934_, 2);
v_proof_935_ = lean_ctor_get(v_fst_920_, 1);
lean_inc_ref(v_proof_935_);
lean_dec_ref_known(v_fst_920_, 2);
v___x_936_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__6, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__6_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___closed__6);
v___x_937_ = l_Lean_mkApp4(v___x_936_, v_type_894_, v_e_x27_934_, v_proof_935_, v_value_895_);
if (v_isShared_924_ == 0)
{
lean_ctor_set(v___x_923_, 1, v___x_937_);
lean_ctor_set(v___x_923_, 0, v_e_x27_934_);
v___x_939_ = v___x_923_;
goto v_reusejp_938_;
}
else
{
lean_object* v_reuseFailAlloc_943_; 
v_reuseFailAlloc_943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_943_, 0, v_e_x27_934_);
lean_ctor_set(v_reuseFailAlloc_943_, 1, v___x_937_);
v___x_939_ = v_reuseFailAlloc_943_;
goto v_reusejp_938_;
}
v_reusejp_938_:
{
lean_object* v___x_941_; 
if (v_isShared_919_ == 0)
{
lean_ctor_set(v___x_918_, 0, v___x_939_);
v___x_941_ = v___x_918_;
goto v_reusejp_940_;
}
else
{
lean_object* v_reuseFailAlloc_942_; 
v_reuseFailAlloc_942_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_942_, 0, v___x_939_);
v___x_941_ = v_reuseFailAlloc_942_;
goto v_reusejp_940_;
}
v_reusejp_940_:
{
return v___x_941_;
}
}
}
}
}
}
else
{
lean_object* v_a_946_; lean_object* v___x_948_; uint8_t v_isShared_949_; uint8_t v_isSharedCheck_953_; 
lean_dec_ref(v_value_895_);
lean_dec_ref(v_type_894_);
v_a_946_ = lean_ctor_get(v___x_915_, 0);
v_isSharedCheck_953_ = !lean_is_exclusive(v___x_915_);
if (v_isSharedCheck_953_ == 0)
{
v___x_948_ = v___x_915_;
v_isShared_949_ = v_isSharedCheck_953_;
goto v_resetjp_947_;
}
else
{
lean_inc(v_a_946_);
lean_dec(v___x_915_);
v___x_948_ = lean_box(0);
v_isShared_949_ = v_isSharedCheck_953_;
goto v_resetjp_947_;
}
v_resetjp_947_:
{
lean_object* v___x_951_; 
if (v_isShared_949_ == 0)
{
v___x_951_ = v___x_948_;
goto v_reusejp_950_;
}
else
{
lean_object* v_reuseFailAlloc_952_; 
v_reuseFailAlloc_952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_952_, 0, v_a_946_);
v___x_951_ = v_reuseFailAlloc_952_;
goto v_reusejp_950_;
}
v_reusejp_950_:
{
return v___x_951_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp___boxed(lean_object* v_type_954_, lean_object* v_value_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_){
_start:
{
lean_object* v_res_965_; 
v_res_965_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp(v_type_954_, v_value_955_, v_a_956_, v_a_957_, v_a_958_, v_a_959_, v_a_960_, v_a_961_, v_a_962_, v_a_963_);
lean_dec(v_a_963_);
lean_dec_ref(v_a_962_);
lean_dec(v_a_961_);
lean_dec_ref(v_a_960_);
lean_dec(v_a_959_);
lean_dec_ref(v_a_958_);
lean_dec(v_a_957_);
lean_dec_ref(v_a_956_);
return v_res_965_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateGround(lean_object* v_hyp_966_, lean_object* v_a_967_, lean_object* v_a_968_, lean_object* v_a_969_, lean_object* v_a_970_, lean_object* v_a_971_, lean_object* v_a_972_, lean_object* v_a_973_, lean_object* v_a_974_){
_start:
{
lean_object* v_name_976_; lean_object* v_type_977_; lean_object* v_value_978_; lean_object* v_source_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_1005_; 
v_name_976_ = lean_ctor_get(v_hyp_966_, 0);
v_type_977_ = lean_ctor_get(v_hyp_966_, 1);
v_value_978_ = lean_ctor_get(v_hyp_966_, 2);
v_source_979_ = lean_ctor_get(v_hyp_966_, 3);
v_isSharedCheck_1005_ = !lean_is_exclusive(v_hyp_966_);
if (v_isSharedCheck_1005_ == 0)
{
v___x_981_ = v_hyp_966_;
v_isShared_982_ = v_isSharedCheck_1005_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_source_979_);
lean_inc(v_value_978_);
lean_inc(v_type_977_);
lean_inc(v_name_976_);
lean_dec(v_hyp_966_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_1005_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___x_983_; 
v___x_983_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp(v_type_977_, v_value_978_, v_a_967_, v_a_968_, v_a_969_, v_a_970_, v_a_971_, v_a_972_, v_a_973_, v_a_974_);
if (lean_obj_tag(v___x_983_) == 0)
{
lean_object* v_a_984_; lean_object* v___x_986_; uint8_t v_isShared_987_; uint8_t v_isSharedCheck_996_; 
v_a_984_ = lean_ctor_get(v___x_983_, 0);
v_isSharedCheck_996_ = !lean_is_exclusive(v___x_983_);
if (v_isSharedCheck_996_ == 0)
{
v___x_986_ = v___x_983_;
v_isShared_987_ = v_isSharedCheck_996_;
goto v_resetjp_985_;
}
else
{
lean_inc(v_a_984_);
lean_dec(v___x_983_);
v___x_986_ = lean_box(0);
v_isShared_987_ = v_isSharedCheck_996_;
goto v_resetjp_985_;
}
v_resetjp_985_:
{
lean_object* v_fst_988_; lean_object* v_snd_989_; lean_object* v___x_991_; 
v_fst_988_ = lean_ctor_get(v_a_984_, 0);
lean_inc(v_fst_988_);
v_snd_989_ = lean_ctor_get(v_a_984_, 1);
lean_inc(v_snd_989_);
lean_dec(v_a_984_);
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 2, v_snd_989_);
lean_ctor_set(v___x_981_, 1, v_fst_988_);
v___x_991_ = v___x_981_;
goto v_reusejp_990_;
}
else
{
lean_object* v_reuseFailAlloc_995_; 
v_reuseFailAlloc_995_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_995_, 0, v_name_976_);
lean_ctor_set(v_reuseFailAlloc_995_, 1, v_fst_988_);
lean_ctor_set(v_reuseFailAlloc_995_, 2, v_snd_989_);
lean_ctor_set(v_reuseFailAlloc_995_, 3, v_source_979_);
v___x_991_ = v_reuseFailAlloc_995_;
goto v_reusejp_990_;
}
v_reusejp_990_:
{
lean_object* v___x_993_; 
if (v_isShared_987_ == 0)
{
lean_ctor_set(v___x_986_, 0, v___x_991_);
v___x_993_ = v___x_986_;
goto v_reusejp_992_;
}
else
{
lean_object* v_reuseFailAlloc_994_; 
v_reuseFailAlloc_994_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_994_, 0, v___x_991_);
v___x_993_ = v_reuseFailAlloc_994_;
goto v_reusejp_992_;
}
v_reusejp_992_:
{
return v___x_993_;
}
}
}
}
else
{
lean_object* v_a_997_; lean_object* v___x_999_; uint8_t v_isShared_1000_; uint8_t v_isSharedCheck_1004_; 
lean_del_object(v___x_981_);
lean_dec(v_source_979_);
lean_dec(v_name_976_);
v_a_997_ = lean_ctor_get(v___x_983_, 0);
v_isSharedCheck_1004_ = !lean_is_exclusive(v___x_983_);
if (v_isSharedCheck_1004_ == 0)
{
v___x_999_ = v___x_983_;
v_isShared_1000_ = v_isSharedCheck_1004_;
goto v_resetjp_998_;
}
else
{
lean_inc(v_a_997_);
lean_dec(v___x_983_);
v___x_999_ = lean_box(0);
v_isShared_1000_ = v_isSharedCheck_1004_;
goto v_resetjp_998_;
}
v_resetjp_998_:
{
lean_object* v___x_1002_; 
if (v_isShared_1000_ == 0)
{
v___x_1002_ = v___x_999_;
goto v_reusejp_1001_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v_a_997_);
v___x_1002_ = v_reuseFailAlloc_1003_;
goto v_reusejp_1001_;
}
v_reusejp_1001_:
{
return v___x_1002_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateGround___boxed(lean_object* v_hyp_1006_, lean_object* v_a_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_){
_start:
{
lean_object* v_res_1016_; 
v_res_1016_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateGround(v_hyp_1006_, v_a_1007_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
lean_dec(v_a_1014_);
lean_dec_ref(v_a_1013_);
lean_dec(v_a_1012_);
lean_dec_ref(v_a_1011_);
lean_dec(v_a_1010_);
lean_dec_ref(v_a_1009_);
lean_dec(v_a_1008_);
lean_dec_ref(v_a_1007_);
return v_res_1016_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1017_; 
v___x_1017_ = l_instMonadEIO___redArg();
return v___x_1017_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1(lean_object* v_msg_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_){
_start:
{
lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v_toApplicative_1034_; lean_object* v___x_1036_; uint8_t v_isShared_1037_; uint8_t v_isSharedCheck_1099_; 
v___x_1032_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__0);
v___x_1033_ = l_StateRefT_x27_instMonad___redArg(v___x_1032_);
v_toApplicative_1034_ = lean_ctor_get(v___x_1033_, 0);
v_isSharedCheck_1099_ = !lean_is_exclusive(v___x_1033_);
if (v_isSharedCheck_1099_ == 0)
{
lean_object* v_unused_1100_; 
v_unused_1100_ = lean_ctor_get(v___x_1033_, 1);
lean_dec(v_unused_1100_);
v___x_1036_ = v___x_1033_;
v_isShared_1037_ = v_isSharedCheck_1099_;
goto v_resetjp_1035_;
}
else
{
lean_inc(v_toApplicative_1034_);
lean_dec(v___x_1033_);
v___x_1036_ = lean_box(0);
v_isShared_1037_ = v_isSharedCheck_1099_;
goto v_resetjp_1035_;
}
v_resetjp_1035_:
{
lean_object* v_toFunctor_1038_; lean_object* v_toSeq_1039_; lean_object* v_toSeqLeft_1040_; lean_object* v_toSeqRight_1041_; lean_object* v___x_1043_; uint8_t v_isShared_1044_; uint8_t v_isSharedCheck_1097_; 
v_toFunctor_1038_ = lean_ctor_get(v_toApplicative_1034_, 0);
v_toSeq_1039_ = lean_ctor_get(v_toApplicative_1034_, 2);
v_toSeqLeft_1040_ = lean_ctor_get(v_toApplicative_1034_, 3);
v_toSeqRight_1041_ = lean_ctor_get(v_toApplicative_1034_, 4);
v_isSharedCheck_1097_ = !lean_is_exclusive(v_toApplicative_1034_);
if (v_isSharedCheck_1097_ == 0)
{
lean_object* v_unused_1098_; 
v_unused_1098_ = lean_ctor_get(v_toApplicative_1034_, 1);
lean_dec(v_unused_1098_);
v___x_1043_ = v_toApplicative_1034_;
v_isShared_1044_ = v_isSharedCheck_1097_;
goto v_resetjp_1042_;
}
else
{
lean_inc(v_toSeqRight_1041_);
lean_inc(v_toSeqLeft_1040_);
lean_inc(v_toSeq_1039_);
lean_inc(v_toFunctor_1038_);
lean_dec(v_toApplicative_1034_);
v___x_1043_ = lean_box(0);
v_isShared_1044_ = v_isSharedCheck_1097_;
goto v_resetjp_1042_;
}
v_resetjp_1042_:
{
lean_object* v___f_1045_; lean_object* v___f_1046_; lean_object* v___f_1047_; lean_object* v___f_1048_; lean_object* v___x_1049_; lean_object* v___f_1050_; lean_object* v___f_1051_; lean_object* v___f_1052_; lean_object* v___x_1054_; 
v___f_1045_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__1));
v___f_1046_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__2));
lean_inc_ref(v_toFunctor_1038_);
v___f_1047_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1047_, 0, v_toFunctor_1038_);
v___f_1048_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1048_, 0, v_toFunctor_1038_);
v___x_1049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1049_, 0, v___f_1047_);
lean_ctor_set(v___x_1049_, 1, v___f_1048_);
v___f_1050_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1050_, 0, v_toSeqRight_1041_);
v___f_1051_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1051_, 0, v_toSeqLeft_1040_);
v___f_1052_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1052_, 0, v_toSeq_1039_);
if (v_isShared_1044_ == 0)
{
lean_ctor_set(v___x_1043_, 4, v___f_1050_);
lean_ctor_set(v___x_1043_, 3, v___f_1051_);
lean_ctor_set(v___x_1043_, 2, v___f_1052_);
lean_ctor_set(v___x_1043_, 1, v___f_1045_);
lean_ctor_set(v___x_1043_, 0, v___x_1049_);
v___x_1054_ = v___x_1043_;
goto v_reusejp_1053_;
}
else
{
lean_object* v_reuseFailAlloc_1096_; 
v_reuseFailAlloc_1096_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1096_, 0, v___x_1049_);
lean_ctor_set(v_reuseFailAlloc_1096_, 1, v___f_1045_);
lean_ctor_set(v_reuseFailAlloc_1096_, 2, v___f_1052_);
lean_ctor_set(v_reuseFailAlloc_1096_, 3, v___f_1051_);
lean_ctor_set(v_reuseFailAlloc_1096_, 4, v___f_1050_);
v___x_1054_ = v_reuseFailAlloc_1096_;
goto v_reusejp_1053_;
}
v_reusejp_1053_:
{
lean_object* v___x_1056_; 
if (v_isShared_1037_ == 0)
{
lean_ctor_set(v___x_1036_, 1, v___f_1046_);
lean_ctor_set(v___x_1036_, 0, v___x_1054_);
v___x_1056_ = v___x_1036_;
goto v_reusejp_1055_;
}
else
{
lean_object* v_reuseFailAlloc_1095_; 
v_reuseFailAlloc_1095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1095_, 0, v___x_1054_);
lean_ctor_set(v_reuseFailAlloc_1095_, 1, v___f_1046_);
v___x_1056_ = v_reuseFailAlloc_1095_;
goto v_reusejp_1055_;
}
v_reusejp_1055_:
{
lean_object* v___x_1057_; lean_object* v_toApplicative_1058_; lean_object* v___x_1060_; uint8_t v_isShared_1061_; uint8_t v_isSharedCheck_1093_; 
v___x_1057_ = l_StateRefT_x27_instMonad___redArg(v___x_1056_);
v_toApplicative_1058_ = lean_ctor_get(v___x_1057_, 0);
v_isSharedCheck_1093_ = !lean_is_exclusive(v___x_1057_);
if (v_isSharedCheck_1093_ == 0)
{
lean_object* v_unused_1094_; 
v_unused_1094_ = lean_ctor_get(v___x_1057_, 1);
lean_dec(v_unused_1094_);
v___x_1060_ = v___x_1057_;
v_isShared_1061_ = v_isSharedCheck_1093_;
goto v_resetjp_1059_;
}
else
{
lean_inc(v_toApplicative_1058_);
lean_dec(v___x_1057_);
v___x_1060_ = lean_box(0);
v_isShared_1061_ = v_isSharedCheck_1093_;
goto v_resetjp_1059_;
}
v_resetjp_1059_:
{
lean_object* v_toFunctor_1062_; lean_object* v_toSeq_1063_; lean_object* v_toSeqLeft_1064_; lean_object* v_toSeqRight_1065_; lean_object* v___x_1067_; uint8_t v_isShared_1068_; uint8_t v_isSharedCheck_1091_; 
v_toFunctor_1062_ = lean_ctor_get(v_toApplicative_1058_, 0);
v_toSeq_1063_ = lean_ctor_get(v_toApplicative_1058_, 2);
v_toSeqLeft_1064_ = lean_ctor_get(v_toApplicative_1058_, 3);
v_toSeqRight_1065_ = lean_ctor_get(v_toApplicative_1058_, 4);
v_isSharedCheck_1091_ = !lean_is_exclusive(v_toApplicative_1058_);
if (v_isSharedCheck_1091_ == 0)
{
lean_object* v_unused_1092_; 
v_unused_1092_ = lean_ctor_get(v_toApplicative_1058_, 1);
lean_dec(v_unused_1092_);
v___x_1067_ = v_toApplicative_1058_;
v_isShared_1068_ = v_isSharedCheck_1091_;
goto v_resetjp_1066_;
}
else
{
lean_inc(v_toSeqRight_1065_);
lean_inc(v_toSeqLeft_1064_);
lean_inc(v_toSeq_1063_);
lean_inc(v_toFunctor_1062_);
lean_dec(v_toApplicative_1058_);
v___x_1067_ = lean_box(0);
v_isShared_1068_ = v_isSharedCheck_1091_;
goto v_resetjp_1066_;
}
v_resetjp_1066_:
{
lean_object* v___f_1069_; lean_object* v___f_1070_; lean_object* v___f_1071_; lean_object* v___f_1072_; lean_object* v___x_1073_; lean_object* v___f_1074_; lean_object* v___f_1075_; lean_object* v___f_1076_; lean_object* v___x_1078_; 
v___f_1069_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__3));
v___f_1070_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__4));
lean_inc_ref(v_toFunctor_1062_);
v___f_1071_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1071_, 0, v_toFunctor_1062_);
v___f_1072_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1072_, 0, v_toFunctor_1062_);
v___x_1073_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1073_, 0, v___f_1071_);
lean_ctor_set(v___x_1073_, 1, v___f_1072_);
v___f_1074_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1074_, 0, v_toSeqRight_1065_);
v___f_1075_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1075_, 0, v_toSeqLeft_1064_);
v___f_1076_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1076_, 0, v_toSeq_1063_);
if (v_isShared_1068_ == 0)
{
lean_ctor_set(v___x_1067_, 4, v___f_1074_);
lean_ctor_set(v___x_1067_, 3, v___f_1075_);
lean_ctor_set(v___x_1067_, 2, v___f_1076_);
lean_ctor_set(v___x_1067_, 1, v___f_1069_);
lean_ctor_set(v___x_1067_, 0, v___x_1073_);
v___x_1078_ = v___x_1067_;
goto v_reusejp_1077_;
}
else
{
lean_object* v_reuseFailAlloc_1090_; 
v_reuseFailAlloc_1090_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1090_, 0, v___x_1073_);
lean_ctor_set(v_reuseFailAlloc_1090_, 1, v___f_1069_);
lean_ctor_set(v_reuseFailAlloc_1090_, 2, v___f_1076_);
lean_ctor_set(v_reuseFailAlloc_1090_, 3, v___f_1075_);
lean_ctor_set(v_reuseFailAlloc_1090_, 4, v___f_1074_);
v___x_1078_ = v_reuseFailAlloc_1090_;
goto v_reusejp_1077_;
}
v_reusejp_1077_:
{
lean_object* v___x_1080_; 
if (v_isShared_1061_ == 0)
{
lean_ctor_set(v___x_1060_, 1, v___f_1070_);
lean_ctor_set(v___x_1060_, 0, v___x_1078_);
v___x_1080_ = v___x_1060_;
goto v_reusejp_1079_;
}
else
{
lean_object* v_reuseFailAlloc_1089_; 
v_reuseFailAlloc_1089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1089_, 0, v___x_1078_);
lean_ctor_set(v_reuseFailAlloc_1089_, 1, v___f_1070_);
v___x_1080_ = v_reuseFailAlloc_1089_;
goto v_reusejp_1079_;
}
v_reusejp_1079_:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___f_1086_; lean_object* v___x_24368__overap_1087_; lean_object* v___x_1088_; 
v___x_1081_ = l_StateRefT_x27_instMonad___redArg(v___x_1080_);
v___x_1082_ = l_ReaderT_instMonad___redArg(v___x_1081_);
v___x_1083_ = l_StateRefT_x27_instMonad___redArg(v___x_1082_);
v___x_1084_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact_default;
v___x_1085_ = l_instInhabitedOfMonad___redArg(v___x_1083_, v___x_1084_);
v___f_1086_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1086_, 0, v___x_1085_);
v___x_24368__overap_1087_ = lean_panic_fn_borrowed(v___f_1086_, v_msg_1022_);
lean_dec_ref(v___f_1086_);
lean_inc(v___y_1030_);
lean_inc_ref(v___y_1029_);
lean_inc(v___y_1028_);
lean_inc_ref(v___y_1027_);
lean_inc(v___y_1026_);
lean_inc_ref(v___y_1025_);
lean_inc(v___y_1024_);
lean_inc_ref(v___y_1023_);
v___x_1088_ = lean_apply_9(v___x_24368__overap_1087_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_, lean_box(0));
return v___x_1088_;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___boxed(lean_object* v_msg_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_){
_start:
{
lean_object* v_res_1111_; 
v_res_1111_ = l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1(v_msg_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_, v___y_1109_);
lean_dec(v___y_1109_);
lean_dec_ref(v___y_1108_);
lean_dec(v___y_1107_);
lean_dec_ref(v___y_1106_);
lean_dec(v___y_1105_);
lean_dec_ref(v___y_1104_);
lean_dec(v___y_1103_);
lean_dec_ref(v___y_1102_);
return v_res_1111_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__7___redArg___lam__0(lean_object* v_k_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v_b_1117_, lean_object* v_c_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_){
_start:
{
lean_object* v___x_1124_; 
lean_inc(v___y_1122_);
lean_inc_ref(v___y_1121_);
lean_inc(v___y_1120_);
lean_inc_ref(v___y_1119_);
lean_inc(v___y_1116_);
lean_inc_ref(v___y_1115_);
lean_inc(v___y_1114_);
lean_inc_ref(v___y_1113_);
v___x_1124_ = lean_apply_11(v_k_1112_, v_b_1117_, v_c_1118_, v___y_1113_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_, lean_box(0));
return v___x_1124_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__7___redArg___lam__0___boxed(lean_object* v_k_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v_b_1130_, lean_object* v_c_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_){
_start:
{
lean_object* v_res_1137_; 
v_res_1137_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__7___redArg___lam__0(v_k_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v_b_1130_, v_c_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_);
lean_dec(v___y_1135_);
lean_dec_ref(v___y_1134_);
lean_dec(v___y_1133_);
lean_dec_ref(v___y_1132_);
lean_dec(v___y_1129_);
lean_dec_ref(v___y_1128_);
lean_dec(v___y_1127_);
lean_dec_ref(v___y_1126_);
return v_res_1137_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__7___redArg(lean_object* v_type_1138_, lean_object* v_maxFVars_x3f_1139_, lean_object* v_k_1140_, uint8_t v_cleanupAnnotations_1141_, uint8_t v_whnfType_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_){
_start:
{
lean_object* v___f_1152_; lean_object* v___x_1153_; 
lean_inc(v___y_1146_);
lean_inc_ref(v___y_1145_);
lean_inc(v___y_1144_);
lean_inc_ref(v___y_1143_);
v___f_1152_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__7___redArg___lam__0___boxed), 12, 5);
lean_closure_set(v___f_1152_, 0, v_k_1140_);
lean_closure_set(v___f_1152_, 1, v___y_1143_);
lean_closure_set(v___f_1152_, 2, v___y_1144_);
lean_closure_set(v___f_1152_, 3, v___y_1145_);
lean_closure_set(v___f_1152_, 4, v___y_1146_);
v___x_1153_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_1138_, v_maxFVars_x3f_1139_, v___f_1152_, v_cleanupAnnotations_1141_, v_whnfType_1142_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_);
if (lean_obj_tag(v___x_1153_) == 0)
{
return v___x_1153_;
}
else
{
lean_object* v_a_1154_; lean_object* v___x_1156_; uint8_t v_isShared_1157_; uint8_t v_isSharedCheck_1161_; 
v_a_1154_ = lean_ctor_get(v___x_1153_, 0);
v_isSharedCheck_1161_ = !lean_is_exclusive(v___x_1153_);
if (v_isSharedCheck_1161_ == 0)
{
v___x_1156_ = v___x_1153_;
v_isShared_1157_ = v_isSharedCheck_1161_;
goto v_resetjp_1155_;
}
else
{
lean_inc(v_a_1154_);
lean_dec(v___x_1153_);
v___x_1156_ = lean_box(0);
v_isShared_1157_ = v_isSharedCheck_1161_;
goto v_resetjp_1155_;
}
v_resetjp_1155_:
{
lean_object* v___x_1159_; 
if (v_isShared_1157_ == 0)
{
v___x_1159_ = v___x_1156_;
goto v_reusejp_1158_;
}
else
{
lean_object* v_reuseFailAlloc_1160_; 
v_reuseFailAlloc_1160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1160_, 0, v_a_1154_);
v___x_1159_ = v_reuseFailAlloc_1160_;
goto v_reusejp_1158_;
}
v_reusejp_1158_:
{
return v___x_1159_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__7___redArg___boxed(lean_object* v_type_1162_, lean_object* v_maxFVars_x3f_1163_, lean_object* v_k_1164_, lean_object* v_cleanupAnnotations_1165_, lean_object* v_whnfType_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1176_; uint8_t v_whnfType_boxed_1177_; lean_object* v_res_1178_; 
v_cleanupAnnotations_boxed_1176_ = lean_unbox(v_cleanupAnnotations_1165_);
v_whnfType_boxed_1177_ = lean_unbox(v_whnfType_1166_);
v_res_1178_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__7___redArg(v_type_1162_, v_maxFVars_x3f_1163_, v_k_1164_, v_cleanupAnnotations_boxed_1176_, v_whnfType_boxed_1177_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_);
lean_dec(v___y_1174_);
lean_dec_ref(v___y_1173_);
lean_dec(v___y_1172_);
lean_dec_ref(v___y_1171_);
lean_dec(v___y_1170_);
lean_dec_ref(v___y_1169_);
lean_dec(v___y_1168_);
lean_dec_ref(v___y_1167_);
return v_res_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__7(lean_object* v_00_u03b1_1179_, lean_object* v_type_1180_, lean_object* v_maxFVars_x3f_1181_, lean_object* v_k_1182_, uint8_t v_cleanupAnnotations_1183_, uint8_t v_whnfType_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_){
_start:
{
lean_object* v___x_1194_; 
v___x_1194_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__7___redArg(v_type_1180_, v_maxFVars_x3f_1181_, v_k_1182_, v_cleanupAnnotations_1183_, v_whnfType_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_);
return v___x_1194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__7___boxed(lean_object* v_00_u03b1_1195_, lean_object* v_type_1196_, lean_object* v_maxFVars_x3f_1197_, lean_object* v_k_1198_, lean_object* v_cleanupAnnotations_1199_, lean_object* v_whnfType_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1210_; uint8_t v_whnfType_boxed_1211_; lean_object* v_res_1212_; 
v_cleanupAnnotations_boxed_1210_ = lean_unbox(v_cleanupAnnotations_1199_);
v_whnfType_boxed_1211_ = lean_unbox(v_whnfType_1200_);
v_res_1212_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__7(v_00_u03b1_1195_, v_type_1196_, v_maxFVars_x3f_1197_, v_k_1198_, v_cleanupAnnotations_boxed_1210_, v_whnfType_boxed_1211_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_);
lean_dec(v___y_1208_);
lean_dec_ref(v___y_1207_);
lean_dec(v___y_1206_);
lean_dec_ref(v___y_1205_);
lean_dec(v___y_1204_);
lean_dec_ref(v___y_1203_);
lean_dec(v___y_1202_);
lean_dec_ref(v___y_1201_);
return v_res_1212_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__1_spec__4_spec__10___redArg(lean_object* v_x_1213_, lean_object* v_x_1214_){
_start:
{
if (lean_obj_tag(v_x_1214_) == 0)
{
return v_x_1213_;
}
else
{
lean_object* v_key_1215_; lean_object* v_value_1216_; lean_object* v_tail_1217_; lean_object* v___x_1219_; uint8_t v_isShared_1220_; uint8_t v_isSharedCheck_1240_; 
v_key_1215_ = lean_ctor_get(v_x_1214_, 0);
v_value_1216_ = lean_ctor_get(v_x_1214_, 1);
v_tail_1217_ = lean_ctor_get(v_x_1214_, 2);
v_isSharedCheck_1240_ = !lean_is_exclusive(v_x_1214_);
if (v_isSharedCheck_1240_ == 0)
{
v___x_1219_ = v_x_1214_;
v_isShared_1220_ = v_isSharedCheck_1240_;
goto v_resetjp_1218_;
}
else
{
lean_inc(v_tail_1217_);
lean_inc(v_value_1216_);
lean_inc(v_key_1215_);
lean_dec(v_x_1214_);
v___x_1219_ = lean_box(0);
v_isShared_1220_ = v_isSharedCheck_1240_;
goto v_resetjp_1218_;
}
v_resetjp_1218_:
{
lean_object* v___x_1221_; uint64_t v___x_1222_; uint64_t v___x_1223_; uint64_t v___x_1224_; uint64_t v_fold_1225_; uint64_t v___x_1226_; uint64_t v___x_1227_; uint64_t v___x_1228_; size_t v___x_1229_; size_t v___x_1230_; size_t v___x_1231_; size_t v___x_1232_; size_t v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1236_; 
v___x_1221_ = lean_array_get_size(v_x_1213_);
v___x_1222_ = l_Lean_Expr_hash(v_key_1215_);
v___x_1223_ = 32ULL;
v___x_1224_ = lean_uint64_shift_right(v___x_1222_, v___x_1223_);
v_fold_1225_ = lean_uint64_xor(v___x_1222_, v___x_1224_);
v___x_1226_ = 16ULL;
v___x_1227_ = lean_uint64_shift_right(v_fold_1225_, v___x_1226_);
v___x_1228_ = lean_uint64_xor(v_fold_1225_, v___x_1227_);
v___x_1229_ = lean_uint64_to_usize(v___x_1228_);
v___x_1230_ = lean_usize_of_nat(v___x_1221_);
v___x_1231_ = ((size_t)1ULL);
v___x_1232_ = lean_usize_sub(v___x_1230_, v___x_1231_);
v___x_1233_ = lean_usize_land(v___x_1229_, v___x_1232_);
v___x_1234_ = lean_array_uget_borrowed(v_x_1213_, v___x_1233_);
lean_inc(v___x_1234_);
if (v_isShared_1220_ == 0)
{
lean_ctor_set(v___x_1219_, 2, v___x_1234_);
v___x_1236_ = v___x_1219_;
goto v_reusejp_1235_;
}
else
{
lean_object* v_reuseFailAlloc_1239_; 
v_reuseFailAlloc_1239_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1239_, 0, v_key_1215_);
lean_ctor_set(v_reuseFailAlloc_1239_, 1, v_value_1216_);
lean_ctor_set(v_reuseFailAlloc_1239_, 2, v___x_1234_);
v___x_1236_ = v_reuseFailAlloc_1239_;
goto v_reusejp_1235_;
}
v_reusejp_1235_:
{
lean_object* v___x_1237_; 
v___x_1237_ = lean_array_uset(v_x_1213_, v___x_1233_, v___x_1236_);
v_x_1213_ = v___x_1237_;
v_x_1214_ = v_tail_1217_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__1_spec__4___redArg(lean_object* v_i_1241_, lean_object* v_source_1242_, lean_object* v_target_1243_){
_start:
{
lean_object* v___x_1244_; uint8_t v___x_1245_; 
v___x_1244_ = lean_array_get_size(v_source_1242_);
v___x_1245_ = lean_nat_dec_lt(v_i_1241_, v___x_1244_);
if (v___x_1245_ == 0)
{
lean_dec_ref(v_source_1242_);
lean_dec(v_i_1241_);
return v_target_1243_;
}
else
{
lean_object* v_es_1246_; lean_object* v___x_1247_; lean_object* v_source_1248_; lean_object* v_target_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; 
v_es_1246_ = lean_array_fget(v_source_1242_, v_i_1241_);
v___x_1247_ = lean_box(0);
v_source_1248_ = lean_array_fset(v_source_1242_, v_i_1241_, v___x_1247_);
v_target_1249_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__1_spec__4_spec__10___redArg(v_target_1243_, v_es_1246_);
v___x_1250_ = lean_unsigned_to_nat(1u);
v___x_1251_ = lean_nat_add(v_i_1241_, v___x_1250_);
lean_dec(v_i_1241_);
v_i_1241_ = v___x_1251_;
v_source_1242_ = v_source_1248_;
v_target_1243_ = v_target_1249_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__1___redArg(lean_object* v_data_1253_){
_start:
{
lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v_nbuckets_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; 
v___x_1254_ = lean_array_get_size(v_data_1253_);
v___x_1255_ = lean_unsigned_to_nat(2u);
v_nbuckets_1256_ = lean_nat_mul(v___x_1254_, v___x_1255_);
v___x_1257_ = lean_unsigned_to_nat(0u);
v___x_1258_ = lean_box(0);
v___x_1259_ = lean_mk_array(v_nbuckets_1256_, v___x_1258_);
v___x_1260_ = lean_array_propagate_mark(v_data_1253_, v___x_1259_);
v___x_1261_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__1_spec__4___redArg(v___x_1257_, v_data_1253_, v___x_1260_);
return v___x_1261_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__0___redArg(lean_object* v_a_1262_, lean_object* v_x_1263_){
_start:
{
if (lean_obj_tag(v_x_1263_) == 0)
{
uint8_t v___x_1264_; 
v___x_1264_ = 0;
return v___x_1264_;
}
else
{
lean_object* v_key_1265_; lean_object* v_tail_1266_; uint8_t v___x_1267_; 
v_key_1265_ = lean_ctor_get(v_x_1263_, 0);
v_tail_1266_ = lean_ctor_get(v_x_1263_, 2);
v___x_1267_ = lean_expr_eqv(v_key_1265_, v_a_1262_);
if (v___x_1267_ == 0)
{
v_x_1263_ = v_tail_1266_;
goto _start;
}
else
{
return v___x_1267_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__0___redArg___boxed(lean_object* v_a_1269_, lean_object* v_x_1270_){
_start:
{
uint8_t v_res_1271_; lean_object* v_r_1272_; 
v_res_1271_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__0___redArg(v_a_1269_, v_x_1270_);
lean_dec(v_x_1270_);
lean_dec_ref(v_a_1269_);
v_r_1272_ = lean_box(v_res_1271_);
return v_r_1272_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__2___redArg(lean_object* v_a_1273_, lean_object* v_b_1274_, lean_object* v_x_1275_){
_start:
{
if (lean_obj_tag(v_x_1275_) == 0)
{
lean_dec(v_b_1274_);
lean_dec_ref(v_a_1273_);
return v_x_1275_;
}
else
{
lean_object* v_key_1276_; lean_object* v_value_1277_; lean_object* v_tail_1278_; lean_object* v___x_1280_; uint8_t v_isShared_1281_; uint8_t v_isSharedCheck_1290_; 
v_key_1276_ = lean_ctor_get(v_x_1275_, 0);
v_value_1277_ = lean_ctor_get(v_x_1275_, 1);
v_tail_1278_ = lean_ctor_get(v_x_1275_, 2);
v_isSharedCheck_1290_ = !lean_is_exclusive(v_x_1275_);
if (v_isSharedCheck_1290_ == 0)
{
v___x_1280_ = v_x_1275_;
v_isShared_1281_ = v_isSharedCheck_1290_;
goto v_resetjp_1279_;
}
else
{
lean_inc(v_tail_1278_);
lean_inc(v_value_1277_);
lean_inc(v_key_1276_);
lean_dec(v_x_1275_);
v___x_1280_ = lean_box(0);
v_isShared_1281_ = v_isSharedCheck_1290_;
goto v_resetjp_1279_;
}
v_resetjp_1279_:
{
uint8_t v___x_1282_; 
v___x_1282_ = lean_expr_eqv(v_key_1276_, v_a_1273_);
if (v___x_1282_ == 0)
{
lean_object* v___x_1283_; lean_object* v___x_1285_; 
v___x_1283_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__2___redArg(v_a_1273_, v_b_1274_, v_tail_1278_);
if (v_isShared_1281_ == 0)
{
lean_ctor_set(v___x_1280_, 2, v___x_1283_);
v___x_1285_ = v___x_1280_;
goto v_reusejp_1284_;
}
else
{
lean_object* v_reuseFailAlloc_1286_; 
v_reuseFailAlloc_1286_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1286_, 0, v_key_1276_);
lean_ctor_set(v_reuseFailAlloc_1286_, 1, v_value_1277_);
lean_ctor_set(v_reuseFailAlloc_1286_, 2, v___x_1283_);
v___x_1285_ = v_reuseFailAlloc_1286_;
goto v_reusejp_1284_;
}
v_reusejp_1284_:
{
return v___x_1285_;
}
}
else
{
lean_object* v___x_1288_; 
lean_dec(v_value_1277_);
lean_dec(v_key_1276_);
if (v_isShared_1281_ == 0)
{
lean_ctor_set(v___x_1280_, 1, v_b_1274_);
lean_ctor_set(v___x_1280_, 0, v_a_1273_);
v___x_1288_ = v___x_1280_;
goto v_reusejp_1287_;
}
else
{
lean_object* v_reuseFailAlloc_1289_; 
v_reuseFailAlloc_1289_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1289_, 0, v_a_1273_);
lean_ctor_set(v_reuseFailAlloc_1289_, 1, v_b_1274_);
lean_ctor_set(v_reuseFailAlloc_1289_, 2, v_tail_1278_);
v___x_1288_ = v_reuseFailAlloc_1289_;
goto v_reusejp_1287_;
}
v_reusejp_1287_:
{
return v___x_1288_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0___redArg(lean_object* v_m_1291_, lean_object* v_a_1292_, lean_object* v_b_1293_){
_start:
{
lean_object* v_size_1294_; lean_object* v_buckets_1295_; lean_object* v___x_1297_; uint8_t v_isShared_1298_; uint8_t v_isSharedCheck_1338_; 
v_size_1294_ = lean_ctor_get(v_m_1291_, 0);
v_buckets_1295_ = lean_ctor_get(v_m_1291_, 1);
v_isSharedCheck_1338_ = !lean_is_exclusive(v_m_1291_);
if (v_isSharedCheck_1338_ == 0)
{
v___x_1297_ = v_m_1291_;
v_isShared_1298_ = v_isSharedCheck_1338_;
goto v_resetjp_1296_;
}
else
{
lean_inc(v_buckets_1295_);
lean_inc(v_size_1294_);
lean_dec(v_m_1291_);
v___x_1297_ = lean_box(0);
v_isShared_1298_ = v_isSharedCheck_1338_;
goto v_resetjp_1296_;
}
v_resetjp_1296_:
{
lean_object* v___x_1299_; uint64_t v___x_1300_; uint64_t v___x_1301_; uint64_t v___x_1302_; uint64_t v_fold_1303_; uint64_t v___x_1304_; uint64_t v___x_1305_; uint64_t v___x_1306_; size_t v___x_1307_; size_t v___x_1308_; size_t v___x_1309_; size_t v___x_1310_; size_t v___x_1311_; lean_object* v_bkt_1312_; uint8_t v___x_1313_; 
v___x_1299_ = lean_array_get_size(v_buckets_1295_);
v___x_1300_ = l_Lean_Expr_hash(v_a_1292_);
v___x_1301_ = 32ULL;
v___x_1302_ = lean_uint64_shift_right(v___x_1300_, v___x_1301_);
v_fold_1303_ = lean_uint64_xor(v___x_1300_, v___x_1302_);
v___x_1304_ = 16ULL;
v___x_1305_ = lean_uint64_shift_right(v_fold_1303_, v___x_1304_);
v___x_1306_ = lean_uint64_xor(v_fold_1303_, v___x_1305_);
v___x_1307_ = lean_uint64_to_usize(v___x_1306_);
v___x_1308_ = lean_usize_of_nat(v___x_1299_);
v___x_1309_ = ((size_t)1ULL);
v___x_1310_ = lean_usize_sub(v___x_1308_, v___x_1309_);
v___x_1311_ = lean_usize_land(v___x_1307_, v___x_1310_);
v_bkt_1312_ = lean_array_uget_borrowed(v_buckets_1295_, v___x_1311_);
v___x_1313_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__0___redArg(v_a_1292_, v_bkt_1312_);
if (v___x_1313_ == 0)
{
lean_object* v___x_1314_; lean_object* v_size_x27_1315_; lean_object* v___x_1316_; lean_object* v_buckets_x27_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; uint8_t v___x_1323_; 
v___x_1314_ = lean_unsigned_to_nat(1u);
v_size_x27_1315_ = lean_nat_add(v_size_1294_, v___x_1314_);
lean_dec(v_size_1294_);
lean_inc(v_bkt_1312_);
v___x_1316_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1316_, 0, v_a_1292_);
lean_ctor_set(v___x_1316_, 1, v_b_1293_);
lean_ctor_set(v___x_1316_, 2, v_bkt_1312_);
v_buckets_x27_1317_ = lean_array_uset(v_buckets_1295_, v___x_1311_, v___x_1316_);
v___x_1318_ = lean_unsigned_to_nat(4u);
v___x_1319_ = lean_nat_mul(v_size_x27_1315_, v___x_1318_);
v___x_1320_ = lean_unsigned_to_nat(3u);
v___x_1321_ = lean_nat_div(v___x_1319_, v___x_1320_);
lean_dec(v___x_1319_);
v___x_1322_ = lean_array_get_size(v_buckets_x27_1317_);
v___x_1323_ = lean_nat_dec_le(v___x_1321_, v___x_1322_);
lean_dec(v___x_1321_);
if (v___x_1323_ == 0)
{
lean_object* v_val_1324_; lean_object* v___x_1326_; 
v_val_1324_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__1___redArg(v_buckets_x27_1317_);
if (v_isShared_1298_ == 0)
{
lean_ctor_set(v___x_1297_, 1, v_val_1324_);
lean_ctor_set(v___x_1297_, 0, v_size_x27_1315_);
v___x_1326_ = v___x_1297_;
goto v_reusejp_1325_;
}
else
{
lean_object* v_reuseFailAlloc_1327_; 
v_reuseFailAlloc_1327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1327_, 0, v_size_x27_1315_);
lean_ctor_set(v_reuseFailAlloc_1327_, 1, v_val_1324_);
v___x_1326_ = v_reuseFailAlloc_1327_;
goto v_reusejp_1325_;
}
v_reusejp_1325_:
{
return v___x_1326_;
}
}
else
{
lean_object* v___x_1329_; 
if (v_isShared_1298_ == 0)
{
lean_ctor_set(v___x_1297_, 1, v_buckets_x27_1317_);
lean_ctor_set(v___x_1297_, 0, v_size_x27_1315_);
v___x_1329_ = v___x_1297_;
goto v_reusejp_1328_;
}
else
{
lean_object* v_reuseFailAlloc_1330_; 
v_reuseFailAlloc_1330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1330_, 0, v_size_x27_1315_);
lean_ctor_set(v_reuseFailAlloc_1330_, 1, v_buckets_x27_1317_);
v___x_1329_ = v_reuseFailAlloc_1330_;
goto v_reusejp_1328_;
}
v_reusejp_1328_:
{
return v___x_1329_;
}
}
}
else
{
lean_object* v___x_1331_; lean_object* v_buckets_x27_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1336_; 
lean_inc(v_bkt_1312_);
v___x_1331_ = lean_box(0);
v_buckets_x27_1332_ = lean_array_uset(v_buckets_1295_, v___x_1311_, v___x_1331_);
v___x_1333_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__2___redArg(v_a_1292_, v_b_1293_, v_bkt_1312_);
v___x_1334_ = lean_array_uset(v_buckets_x27_1332_, v___x_1311_, v___x_1333_);
if (v_isShared_1298_ == 0)
{
lean_ctor_set(v___x_1297_, 1, v___x_1334_);
v___x_1336_ = v___x_1297_;
goto v_reusejp_1335_;
}
else
{
lean_object* v_reuseFailAlloc_1337_; 
v_reuseFailAlloc_1337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1337_, 0, v_size_1294_);
lean_ctor_set(v_reuseFailAlloc_1337_, 1, v___x_1334_);
v___x_1336_ = v_reuseFailAlloc_1337_;
goto v_reusejp_1335_;
}
v_reusejp_1335_:
{
return v___x_1336_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___redArg(lean_object* v_as_1343_, size_t v_sz_1344_, size_t v_i_1345_, lean_object* v_b_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_){
_start:
{
uint8_t v___x_1354_; 
v___x_1354_ = lean_usize_dec_lt(v_i_1345_, v_sz_1344_);
if (v___x_1354_ == 0)
{
lean_object* v___x_1355_; 
v___x_1355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1355_, 0, v_b_1346_);
return v___x_1355_;
}
else
{
lean_object* v_snd_1356_; lean_object* v_snd_1357_; lean_object* v_snd_1358_; lean_object* v_snd_1359_; lean_object* v_fst_1360_; lean_object* v___x_1362_; uint8_t v_isShared_1363_; uint8_t v_isSharedCheck_1510_; 
v_snd_1356_ = lean_ctor_get(v_b_1346_, 1);
lean_inc(v_snd_1356_);
v_snd_1357_ = lean_ctor_get(v_snd_1356_, 1);
lean_inc(v_snd_1357_);
v_snd_1358_ = lean_ctor_get(v_snd_1357_, 1);
lean_inc(v_snd_1358_);
v_snd_1359_ = lean_ctor_get(v_snd_1358_, 1);
lean_inc(v_snd_1359_);
v_fst_1360_ = lean_ctor_get(v_b_1346_, 0);
v_isSharedCheck_1510_ = !lean_is_exclusive(v_b_1346_);
if (v_isSharedCheck_1510_ == 0)
{
lean_object* v_unused_1511_; 
v_unused_1511_ = lean_ctor_get(v_b_1346_, 1);
lean_dec(v_unused_1511_);
v___x_1362_ = v_b_1346_;
v_isShared_1363_ = v_isSharedCheck_1510_;
goto v_resetjp_1361_;
}
else
{
lean_inc(v_fst_1360_);
lean_dec(v_b_1346_);
v___x_1362_ = lean_box(0);
v_isShared_1363_ = v_isSharedCheck_1510_;
goto v_resetjp_1361_;
}
v_resetjp_1361_:
{
lean_object* v_fst_1364_; lean_object* v___x_1366_; uint8_t v_isShared_1367_; uint8_t v_isSharedCheck_1508_; 
v_fst_1364_ = lean_ctor_get(v_snd_1356_, 0);
v_isSharedCheck_1508_ = !lean_is_exclusive(v_snd_1356_);
if (v_isSharedCheck_1508_ == 0)
{
lean_object* v_unused_1509_; 
v_unused_1509_ = lean_ctor_get(v_snd_1356_, 1);
lean_dec(v_unused_1509_);
v___x_1366_ = v_snd_1356_;
v_isShared_1367_ = v_isSharedCheck_1508_;
goto v_resetjp_1365_;
}
else
{
lean_inc(v_fst_1364_);
lean_dec(v_snd_1356_);
v___x_1366_ = lean_box(0);
v_isShared_1367_ = v_isSharedCheck_1508_;
goto v_resetjp_1365_;
}
v_resetjp_1365_:
{
lean_object* v_fst_1368_; lean_object* v___x_1370_; uint8_t v_isShared_1371_; uint8_t v_isSharedCheck_1506_; 
v_fst_1368_ = lean_ctor_get(v_snd_1357_, 0);
v_isSharedCheck_1506_ = !lean_is_exclusive(v_snd_1357_);
if (v_isSharedCheck_1506_ == 0)
{
lean_object* v_unused_1507_; 
v_unused_1507_ = lean_ctor_get(v_snd_1357_, 1);
lean_dec(v_unused_1507_);
v___x_1370_ = v_snd_1357_;
v_isShared_1371_ = v_isSharedCheck_1506_;
goto v_resetjp_1369_;
}
else
{
lean_inc(v_fst_1368_);
lean_dec(v_snd_1357_);
v___x_1370_ = lean_box(0);
v_isShared_1371_ = v_isSharedCheck_1506_;
goto v_resetjp_1369_;
}
v_resetjp_1369_:
{
lean_object* v_fst_1372_; lean_object* v___x_1374_; uint8_t v_isShared_1375_; uint8_t v_isSharedCheck_1504_; 
v_fst_1372_ = lean_ctor_get(v_snd_1358_, 0);
v_isSharedCheck_1504_ = !lean_is_exclusive(v_snd_1358_);
if (v_isSharedCheck_1504_ == 0)
{
lean_object* v_unused_1505_; 
v_unused_1505_ = lean_ctor_get(v_snd_1358_, 1);
lean_dec(v_unused_1505_);
v___x_1374_ = v_snd_1358_;
v_isShared_1375_ = v_isSharedCheck_1504_;
goto v_resetjp_1373_;
}
else
{
lean_inc(v_fst_1372_);
lean_dec(v_snd_1358_);
v___x_1374_ = lean_box(0);
v_isShared_1375_ = v_isSharedCheck_1504_;
goto v_resetjp_1373_;
}
v_resetjp_1373_:
{
lean_object* v_array_1376_; lean_object* v_start_1377_; lean_object* v_stop_1378_; uint8_t v___x_1379_; 
v_array_1376_ = lean_ctor_get(v_snd_1359_, 0);
v_start_1377_ = lean_ctor_get(v_snd_1359_, 1);
v_stop_1378_ = lean_ctor_get(v_snd_1359_, 2);
v___x_1379_ = lean_nat_dec_lt(v_start_1377_, v_stop_1378_);
if (v___x_1379_ == 0)
{
lean_object* v___x_1381_; 
if (v_isShared_1375_ == 0)
{
v___x_1381_ = v___x_1374_;
goto v_reusejp_1380_;
}
else
{
lean_object* v_reuseFailAlloc_1392_; 
v_reuseFailAlloc_1392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1392_, 0, v_fst_1372_);
lean_ctor_set(v_reuseFailAlloc_1392_, 1, v_snd_1359_);
v___x_1381_ = v_reuseFailAlloc_1392_;
goto v_reusejp_1380_;
}
v_reusejp_1380_:
{
lean_object* v___x_1383_; 
if (v_isShared_1371_ == 0)
{
lean_ctor_set(v___x_1370_, 1, v___x_1381_);
v___x_1383_ = v___x_1370_;
goto v_reusejp_1382_;
}
else
{
lean_object* v_reuseFailAlloc_1391_; 
v_reuseFailAlloc_1391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1391_, 0, v_fst_1368_);
lean_ctor_set(v_reuseFailAlloc_1391_, 1, v___x_1381_);
v___x_1383_ = v_reuseFailAlloc_1391_;
goto v_reusejp_1382_;
}
v_reusejp_1382_:
{
lean_object* v___x_1385_; 
if (v_isShared_1367_ == 0)
{
lean_ctor_set(v___x_1366_, 1, v___x_1383_);
v___x_1385_ = v___x_1366_;
goto v_reusejp_1384_;
}
else
{
lean_object* v_reuseFailAlloc_1390_; 
v_reuseFailAlloc_1390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1390_, 0, v_fst_1364_);
lean_ctor_set(v_reuseFailAlloc_1390_, 1, v___x_1383_);
v___x_1385_ = v_reuseFailAlloc_1390_;
goto v_reusejp_1384_;
}
v_reusejp_1384_:
{
lean_object* v___x_1387_; 
if (v_isShared_1363_ == 0)
{
lean_ctor_set(v___x_1362_, 1, v___x_1385_);
v___x_1387_ = v___x_1362_;
goto v_reusejp_1386_;
}
else
{
lean_object* v_reuseFailAlloc_1389_; 
v_reuseFailAlloc_1389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1389_, 0, v_fst_1360_);
lean_ctor_set(v_reuseFailAlloc_1389_, 1, v___x_1385_);
v___x_1387_ = v_reuseFailAlloc_1389_;
goto v_reusejp_1386_;
}
v_reusejp_1386_:
{
lean_object* v___x_1388_; 
v___x_1388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1388_, 0, v___x_1387_);
return v___x_1388_;
}
}
}
}
}
else
{
lean_object* v___x_1394_; uint8_t v_isShared_1395_; uint8_t v_isSharedCheck_1500_; 
lean_inc(v_stop_1378_);
lean_inc(v_start_1377_);
lean_inc_ref(v_array_1376_);
v_isSharedCheck_1500_ = !lean_is_exclusive(v_snd_1359_);
if (v_isSharedCheck_1500_ == 0)
{
lean_object* v_unused_1501_; lean_object* v_unused_1502_; lean_object* v_unused_1503_; 
v_unused_1501_ = lean_ctor_get(v_snd_1359_, 2);
lean_dec(v_unused_1501_);
v_unused_1502_ = lean_ctor_get(v_snd_1359_, 1);
lean_dec(v_unused_1502_);
v_unused_1503_ = lean_ctor_get(v_snd_1359_, 0);
lean_dec(v_unused_1503_);
v___x_1394_ = v_snd_1359_;
v_isShared_1395_ = v_isSharedCheck_1500_;
goto v_resetjp_1393_;
}
else
{
lean_dec(v_snd_1359_);
v___x_1394_ = lean_box(0);
v_isShared_1395_ = v_isSharedCheck_1500_;
goto v_resetjp_1393_;
}
v_resetjp_1393_:
{
lean_object* v_array_1396_; lean_object* v_start_1397_; lean_object* v_stop_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1403_; 
v_array_1396_ = lean_ctor_get(v_fst_1372_, 0);
v_start_1397_ = lean_ctor_get(v_fst_1372_, 1);
v_stop_1398_ = lean_ctor_get(v_fst_1372_, 2);
v___x_1399_ = lean_array_fget(v_array_1376_, v_start_1377_);
v___x_1400_ = lean_unsigned_to_nat(1u);
v___x_1401_ = lean_nat_add(v_start_1377_, v___x_1400_);
lean_dec(v_start_1377_);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 1, v___x_1401_);
v___x_1403_ = v___x_1394_;
goto v_reusejp_1402_;
}
else
{
lean_object* v_reuseFailAlloc_1499_; 
v_reuseFailAlloc_1499_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1499_, 0, v_array_1376_);
lean_ctor_set(v_reuseFailAlloc_1499_, 1, v___x_1401_);
lean_ctor_set(v_reuseFailAlloc_1499_, 2, v_stop_1378_);
v___x_1403_ = v_reuseFailAlloc_1499_;
goto v_reusejp_1402_;
}
v_reusejp_1402_:
{
uint8_t v___x_1404_; 
v___x_1404_ = lean_nat_dec_lt(v_start_1397_, v_stop_1398_);
if (v___x_1404_ == 0)
{
lean_object* v___x_1406_; 
lean_dec(v___x_1399_);
if (v_isShared_1375_ == 0)
{
lean_ctor_set(v___x_1374_, 1, v___x_1403_);
v___x_1406_ = v___x_1374_;
goto v_reusejp_1405_;
}
else
{
lean_object* v_reuseFailAlloc_1417_; 
v_reuseFailAlloc_1417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1417_, 0, v_fst_1372_);
lean_ctor_set(v_reuseFailAlloc_1417_, 1, v___x_1403_);
v___x_1406_ = v_reuseFailAlloc_1417_;
goto v_reusejp_1405_;
}
v_reusejp_1405_:
{
lean_object* v___x_1408_; 
if (v_isShared_1371_ == 0)
{
lean_ctor_set(v___x_1370_, 1, v___x_1406_);
v___x_1408_ = v___x_1370_;
goto v_reusejp_1407_;
}
else
{
lean_object* v_reuseFailAlloc_1416_; 
v_reuseFailAlloc_1416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1416_, 0, v_fst_1368_);
lean_ctor_set(v_reuseFailAlloc_1416_, 1, v___x_1406_);
v___x_1408_ = v_reuseFailAlloc_1416_;
goto v_reusejp_1407_;
}
v_reusejp_1407_:
{
lean_object* v___x_1410_; 
if (v_isShared_1367_ == 0)
{
lean_ctor_set(v___x_1366_, 1, v___x_1408_);
v___x_1410_ = v___x_1366_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v_fst_1364_);
lean_ctor_set(v_reuseFailAlloc_1415_, 1, v___x_1408_);
v___x_1410_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
lean_object* v___x_1412_; 
if (v_isShared_1363_ == 0)
{
lean_ctor_set(v___x_1362_, 1, v___x_1410_);
v___x_1412_ = v___x_1362_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v_fst_1360_);
lean_ctor_set(v_reuseFailAlloc_1414_, 1, v___x_1410_);
v___x_1412_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
lean_object* v___x_1413_; 
v___x_1413_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1413_, 0, v___x_1412_);
return v___x_1413_;
}
}
}
}
}
else
{
lean_object* v___x_1419_; uint8_t v_isShared_1420_; uint8_t v_isSharedCheck_1495_; 
lean_inc(v_stop_1398_);
lean_inc(v_start_1397_);
lean_inc_ref(v_array_1396_);
v_isSharedCheck_1495_ = !lean_is_exclusive(v_fst_1372_);
if (v_isSharedCheck_1495_ == 0)
{
lean_object* v_unused_1496_; lean_object* v_unused_1497_; lean_object* v_unused_1498_; 
v_unused_1496_ = lean_ctor_get(v_fst_1372_, 2);
lean_dec(v_unused_1496_);
v_unused_1497_ = lean_ctor_get(v_fst_1372_, 1);
lean_dec(v_unused_1497_);
v_unused_1498_ = lean_ctor_get(v_fst_1372_, 0);
lean_dec(v_unused_1498_);
v___x_1419_ = v_fst_1372_;
v_isShared_1420_ = v_isSharedCheck_1495_;
goto v_resetjp_1418_;
}
else
{
lean_dec(v_fst_1372_);
v___x_1419_ = lean_box(0);
v_isShared_1420_ = v_isSharedCheck_1495_;
goto v_resetjp_1418_;
}
v_resetjp_1418_:
{
lean_object* v_array_1421_; lean_object* v_start_1422_; lean_object* v_stop_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1427_; 
v_array_1421_ = lean_ctor_get(v_fst_1368_, 0);
v_start_1422_ = lean_ctor_get(v_fst_1368_, 1);
v_stop_1423_ = lean_ctor_get(v_fst_1368_, 2);
v___x_1424_ = lean_array_fget(v_array_1396_, v_start_1397_);
v___x_1425_ = lean_nat_add(v_start_1397_, v___x_1400_);
lean_dec(v_start_1397_);
if (v_isShared_1420_ == 0)
{
lean_ctor_set(v___x_1419_, 1, v___x_1425_);
v___x_1427_ = v___x_1419_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1494_; 
v_reuseFailAlloc_1494_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1494_, 0, v_array_1396_);
lean_ctor_set(v_reuseFailAlloc_1494_, 1, v___x_1425_);
lean_ctor_set(v_reuseFailAlloc_1494_, 2, v_stop_1398_);
v___x_1427_ = v_reuseFailAlloc_1494_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
uint8_t v___x_1428_; 
v___x_1428_ = lean_nat_dec_lt(v_start_1422_, v_stop_1423_);
if (v___x_1428_ == 0)
{
lean_object* v___x_1430_; 
lean_dec(v___x_1424_);
lean_dec(v___x_1399_);
if (v_isShared_1375_ == 0)
{
lean_ctor_set(v___x_1374_, 1, v___x_1403_);
lean_ctor_set(v___x_1374_, 0, v___x_1427_);
v___x_1430_ = v___x_1374_;
goto v_reusejp_1429_;
}
else
{
lean_object* v_reuseFailAlloc_1441_; 
v_reuseFailAlloc_1441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1441_, 0, v___x_1427_);
lean_ctor_set(v_reuseFailAlloc_1441_, 1, v___x_1403_);
v___x_1430_ = v_reuseFailAlloc_1441_;
goto v_reusejp_1429_;
}
v_reusejp_1429_:
{
lean_object* v___x_1432_; 
if (v_isShared_1371_ == 0)
{
lean_ctor_set(v___x_1370_, 1, v___x_1430_);
v___x_1432_ = v___x_1370_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1440_; 
v_reuseFailAlloc_1440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1440_, 0, v_fst_1368_);
lean_ctor_set(v_reuseFailAlloc_1440_, 1, v___x_1430_);
v___x_1432_ = v_reuseFailAlloc_1440_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
lean_object* v___x_1434_; 
if (v_isShared_1367_ == 0)
{
lean_ctor_set(v___x_1366_, 1, v___x_1432_);
v___x_1434_ = v___x_1366_;
goto v_reusejp_1433_;
}
else
{
lean_object* v_reuseFailAlloc_1439_; 
v_reuseFailAlloc_1439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1439_, 0, v_fst_1364_);
lean_ctor_set(v_reuseFailAlloc_1439_, 1, v___x_1432_);
v___x_1434_ = v_reuseFailAlloc_1439_;
goto v_reusejp_1433_;
}
v_reusejp_1433_:
{
lean_object* v___x_1436_; 
if (v_isShared_1363_ == 0)
{
lean_ctor_set(v___x_1362_, 1, v___x_1434_);
v___x_1436_ = v___x_1362_;
goto v_reusejp_1435_;
}
else
{
lean_object* v_reuseFailAlloc_1438_; 
v_reuseFailAlloc_1438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1438_, 0, v_fst_1360_);
lean_ctor_set(v_reuseFailAlloc_1438_, 1, v___x_1434_);
v___x_1436_ = v_reuseFailAlloc_1438_;
goto v_reusejp_1435_;
}
v_reusejp_1435_:
{
lean_object* v___x_1437_; 
v___x_1437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1437_, 0, v___x_1436_);
return v___x_1437_;
}
}
}
}
}
else
{
lean_object* v___x_1443_; uint8_t v_isShared_1444_; uint8_t v_isSharedCheck_1490_; 
lean_inc(v_stop_1423_);
lean_inc(v_start_1422_);
lean_inc_ref(v_array_1421_);
v_isSharedCheck_1490_ = !lean_is_exclusive(v_fst_1368_);
if (v_isSharedCheck_1490_ == 0)
{
lean_object* v_unused_1491_; lean_object* v_unused_1492_; lean_object* v_unused_1493_; 
v_unused_1491_ = lean_ctor_get(v_fst_1368_, 2);
lean_dec(v_unused_1491_);
v_unused_1492_ = lean_ctor_get(v_fst_1368_, 1);
lean_dec(v_unused_1492_);
v_unused_1493_ = lean_ctor_get(v_fst_1368_, 0);
lean_dec(v_unused_1493_);
v___x_1443_ = v_fst_1368_;
v_isShared_1444_ = v_isSharedCheck_1490_;
goto v_resetjp_1442_;
}
else
{
lean_dec(v_fst_1368_);
v___x_1443_ = lean_box(0);
v_isShared_1444_ = v_isSharedCheck_1490_;
goto v_resetjp_1442_;
}
v_resetjp_1442_:
{
lean_object* v_toSortInfo_1445_; lean_object* v_toSort_1446_; lean_object* v___x_1447_; lean_object* v_a_1448_; lean_object* v___x_1449_; lean_object* v___x_1451_; 
v_toSortInfo_1445_ = lean_ctor_get(v___x_1424_, 0);
lean_inc_ref(v_toSortInfo_1445_);
v_toSort_1446_ = lean_ctor_get(v___x_1424_, 3);
lean_inc_ref(v_toSort_1446_);
lean_dec(v___x_1424_);
v___x_1447_ = lean_array_fget(v_array_1421_, v_start_1422_);
v_a_1448_ = lean_array_uget_borrowed(v_as_1343_, v_i_1345_);
v___x_1449_ = lean_nat_add(v_start_1422_, v___x_1400_);
lean_dec(v_start_1422_);
if (v_isShared_1444_ == 0)
{
lean_ctor_set(v___x_1443_, 1, v___x_1449_);
v___x_1451_ = v___x_1443_;
goto v_reusejp_1450_;
}
else
{
lean_object* v_reuseFailAlloc_1489_; 
v_reuseFailAlloc_1489_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1489_, 0, v_array_1421_);
lean_ctor_set(v_reuseFailAlloc_1489_, 1, v___x_1449_);
lean_ctor_set(v_reuseFailAlloc_1489_, 2, v_stop_1423_);
v___x_1451_ = v_reuseFailAlloc_1489_;
goto v_reusejp_1450_;
}
v_reusejp_1450_:
{
lean_object* v___x_1452_; lean_object* v___x_1453_; 
lean_inc(v_a_1448_);
v___x_1452_ = l_Lean_Expr_app___override(v_toSort_1446_, v_a_1448_);
v___x_1453_ = l_Lean_Meta_Sym_shareCommonInc(v___x_1452_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_);
if (lean_obj_tag(v___x_1453_) == 0)
{
lean_object* v_a_1454_; lean_object* v_type_1455_; lean_object* v_level_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1467_; 
v_a_1454_ = lean_ctor_get(v___x_1453_, 0);
lean_inc_n(v_a_1454_, 3);
lean_dec_ref_known(v___x_1453_, 1);
v_type_1455_ = lean_ctor_get(v_toSortInfo_1445_, 0);
lean_inc_ref(v_type_1455_);
v_level_1456_ = lean_ctor_get(v_toSortInfo_1445_, 1);
lean_inc(v_level_1456_);
lean_dec_ref(v_toSortInfo_1445_);
v___x_1457_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___redArg___closed__1));
v___x_1458_ = l_Lean_Level_succ___override(v_level_1456_);
v___x_1459_ = lean_box(0);
v___x_1460_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1460_, 0, v___x_1458_);
lean_ctor_set(v___x_1460_, 1, v___x_1459_);
v___x_1461_ = l_Lean_mkConst(v___x_1457_, v___x_1460_);
v___x_1462_ = l_Lean_mkAppB(v___x_1461_, v_type_1455_, v_a_1454_);
v___x_1463_ = lean_array_push(v_fst_1360_, v_a_1454_);
lean_inc(v_a_1448_);
v___x_1464_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1464_, 0, v___x_1399_);
lean_ctor_set(v___x_1464_, 1, v_a_1448_);
lean_ctor_set(v___x_1464_, 2, v___x_1462_);
lean_ctor_set(v___x_1464_, 3, v___x_1447_);
v___x_1465_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0___redArg(v_fst_1364_, v_a_1454_, v___x_1464_);
if (v_isShared_1375_ == 0)
{
lean_ctor_set(v___x_1374_, 1, v___x_1403_);
lean_ctor_set(v___x_1374_, 0, v___x_1427_);
v___x_1467_ = v___x_1374_;
goto v_reusejp_1466_;
}
else
{
lean_object* v_reuseFailAlloc_1480_; 
v_reuseFailAlloc_1480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1480_, 0, v___x_1427_);
lean_ctor_set(v_reuseFailAlloc_1480_, 1, v___x_1403_);
v___x_1467_ = v_reuseFailAlloc_1480_;
goto v_reusejp_1466_;
}
v_reusejp_1466_:
{
lean_object* v___x_1469_; 
if (v_isShared_1371_ == 0)
{
lean_ctor_set(v___x_1370_, 1, v___x_1467_);
lean_ctor_set(v___x_1370_, 0, v___x_1451_);
v___x_1469_ = v___x_1370_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1479_; 
v_reuseFailAlloc_1479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1479_, 0, v___x_1451_);
lean_ctor_set(v_reuseFailAlloc_1479_, 1, v___x_1467_);
v___x_1469_ = v_reuseFailAlloc_1479_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
lean_object* v___x_1471_; 
if (v_isShared_1367_ == 0)
{
lean_ctor_set(v___x_1366_, 1, v___x_1469_);
lean_ctor_set(v___x_1366_, 0, v___x_1465_);
v___x_1471_ = v___x_1366_;
goto v_reusejp_1470_;
}
else
{
lean_object* v_reuseFailAlloc_1478_; 
v_reuseFailAlloc_1478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1478_, 0, v___x_1465_);
lean_ctor_set(v_reuseFailAlloc_1478_, 1, v___x_1469_);
v___x_1471_ = v_reuseFailAlloc_1478_;
goto v_reusejp_1470_;
}
v_reusejp_1470_:
{
lean_object* v___x_1473_; 
if (v_isShared_1363_ == 0)
{
lean_ctor_set(v___x_1362_, 1, v___x_1471_);
lean_ctor_set(v___x_1362_, 0, v___x_1463_);
v___x_1473_ = v___x_1362_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v___x_1463_);
lean_ctor_set(v_reuseFailAlloc_1477_, 1, v___x_1471_);
v___x_1473_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
size_t v___x_1474_; size_t v___x_1475_; 
v___x_1474_ = ((size_t)1ULL);
v___x_1475_ = lean_usize_add(v_i_1345_, v___x_1474_);
v_i_1345_ = v___x_1475_;
v_b_1346_ = v___x_1473_;
goto _start;
}
}
}
}
}
else
{
lean_object* v_a_1481_; lean_object* v___x_1483_; uint8_t v_isShared_1484_; uint8_t v_isSharedCheck_1488_; 
lean_dec_ref(v___x_1451_);
lean_dec(v___x_1447_);
lean_dec_ref(v_toSortInfo_1445_);
lean_dec_ref(v___x_1427_);
lean_dec_ref(v___x_1403_);
lean_dec(v___x_1399_);
lean_del_object(v___x_1374_);
lean_del_object(v___x_1370_);
lean_del_object(v___x_1366_);
lean_dec(v_fst_1364_);
lean_del_object(v___x_1362_);
lean_dec(v_fst_1360_);
v_a_1481_ = lean_ctor_get(v___x_1453_, 0);
v_isSharedCheck_1488_ = !lean_is_exclusive(v___x_1453_);
if (v_isSharedCheck_1488_ == 0)
{
v___x_1483_ = v___x_1453_;
v_isShared_1484_ = v_isSharedCheck_1488_;
goto v_resetjp_1482_;
}
else
{
lean_inc(v_a_1481_);
lean_dec(v___x_1453_);
v___x_1483_ = lean_box(0);
v_isShared_1484_ = v_isSharedCheck_1488_;
goto v_resetjp_1482_;
}
v_resetjp_1482_:
{
lean_object* v___x_1486_; 
if (v_isShared_1484_ == 0)
{
v___x_1486_ = v___x_1483_;
goto v_reusejp_1485_;
}
else
{
lean_object* v_reuseFailAlloc_1487_; 
v_reuseFailAlloc_1487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1487_, 0, v_a_1481_);
v___x_1486_ = v_reuseFailAlloc_1487_;
goto v_reusejp_1485_;
}
v_reusejp_1485_:
{
return v___x_1486_;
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
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___redArg___boxed(lean_object* v_as_1512_, lean_object* v_sz_1513_, lean_object* v_i_1514_, lean_object* v_b_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_){
_start:
{
size_t v_sz_boxed_1523_; size_t v_i_boxed_1524_; lean_object* v_res_1525_; 
v_sz_boxed_1523_ = lean_unbox_usize(v_sz_1513_);
lean_dec(v_sz_1513_);
v_i_boxed_1524_ = lean_unbox_usize(v_i_1514_);
lean_dec(v_i_1514_);
v_res_1525_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___redArg(v_as_1512_, v_sz_boxed_1523_, v_i_boxed_1524_, v_b_1515_, v___y_1516_, v___y_1517_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
lean_dec(v___y_1521_);
lean_dec_ref(v___y_1520_);
lean_dec(v___y_1519_);
lean_dec_ref(v___y_1518_);
lean_dec(v___y_1517_);
lean_dec_ref(v___y_1516_);
lean_dec_ref(v_as_1512_);
return v_res_1525_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; 
v___x_1526_ = lean_box(0);
v___x_1527_ = lean_unsigned_to_nat(16u);
v___x_1528_ = lean_mk_array(v___x_1527_, v___x_1526_);
return v___x_1528_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__0(lean_object* v_vs_1529_, lean_object* v___x_1530_, lean_object* v_boundSorts_1531_, lean_object* v___x_1532_, lean_object* v___x_1533_, size_t v___x_1534_, lean_object* v_body_1535_, lean_object* v_xs_1536_, lean_object* v_value_1537_, uint8_t v___x_1538_, lean_object* v_name_1539_, lean_object* v_source_1540_, lean_object* v_imgs_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_){
_start:
{
lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; size_t v_sz_1562_; lean_object* v___x_1563_; 
v___x_1551_ = lean_array_get_size(v_vs_1529_);
v___x_1552_ = lean_mk_empty_array_with_capacity(v___x_1551_);
v___x_1553_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__0___closed__0, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__0___closed__0);
lean_inc_n(v___x_1530_, 2);
v___x_1554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1554_, 0, v___x_1530_);
lean_ctor_set(v___x_1554_, 1, v___x_1553_);
v___x_1555_ = lean_array_get_size(v_imgs_1541_);
lean_inc_ref(v_imgs_1541_);
v___x_1556_ = l_Array_toSubarray___redArg(v_imgs_1541_, v___x_1530_, v___x_1555_);
lean_inc_ref(v_boundSorts_1531_);
v___x_1557_ = l_Array_toSubarray___redArg(v_boundSorts_1531_, v___x_1530_, v___x_1532_);
v___x_1558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1558_, 0, v___x_1533_);
lean_ctor_set(v___x_1558_, 1, v___x_1557_);
v___x_1559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1559_, 0, v___x_1556_);
lean_ctor_set(v___x_1559_, 1, v___x_1558_);
v___x_1560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1560_, 0, v___x_1554_);
lean_ctor_set(v___x_1560_, 1, v___x_1559_);
v___x_1561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1561_, 0, v___x_1552_);
lean_ctor_set(v___x_1561_, 1, v___x_1560_);
v_sz_1562_ = lean_array_size(v_vs_1529_);
v___x_1563_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___redArg(v_vs_1529_, v_sz_1562_, v___x_1534_, v___x_1561_, v___y_1544_, v___y_1545_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_);
if (lean_obj_tag(v___x_1563_) == 0)
{
lean_object* v_a_1564_; lean_object* v_snd_1565_; lean_object* v_fst_1566_; lean_object* v_fst_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; 
v_a_1564_ = lean_ctor_get(v___x_1563_, 0);
lean_inc(v_a_1564_);
lean_dec_ref_known(v___x_1563_, 1);
v_snd_1565_ = lean_ctor_get(v_a_1564_, 1);
lean_inc(v_snd_1565_);
v_fst_1566_ = lean_ctor_get(v_a_1564_, 0);
lean_inc(v_fst_1566_);
lean_dec(v_a_1564_);
v_fst_1567_ = lean_ctor_get(v_snd_1565_, 0);
lean_inc(v_fst_1567_);
lean_dec(v_snd_1565_);
v___x_1568_ = l_Lean_Expr_replaceFVars(v_body_1535_, v_xs_1536_, v_fst_1566_);
v___x_1569_ = l_Lean_Meta_Sym_shareCommon(v___x_1568_, v___y_1544_, v___y_1545_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_);
if (lean_obj_tag(v___x_1569_) == 0)
{
lean_object* v_a_1570_; lean_object* v_predInfo_1571_; lean_object* v_sortInfo_1572_; lean_object* v_sortMap_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; 
v_a_1570_ = lean_ctor_get(v___x_1569_, 0);
lean_inc(v_a_1570_);
lean_dec_ref_known(v___x_1569_, 1);
v_predInfo_1571_ = lean_ctor_get(v___y_1542_, 0);
v_sortInfo_1572_ = lean_ctor_get(v___y_1542_, 1);
v_sortMap_1573_ = lean_ctor_get(v___y_1542_, 2);
v___x_1574_ = l_Lean_mkAppN(v_value_1537_, v_fst_1566_);
lean_dec(v_fst_1566_);
lean_inc_ref(v_sortMap_1573_);
lean_inc_ref(v_sortInfo_1572_);
lean_inc_ref(v_predInfo_1571_);
v___x_1575_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1575_, 0, v_predInfo_1571_);
lean_ctor_set(v___x_1575_, 1, v_sortInfo_1572_);
lean_ctor_set(v___x_1575_, 2, v_sortMap_1573_);
lean_ctor_set(v___x_1575_, 3, v_fst_1567_);
v___x_1576_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_translateProp(v_a_1570_, v___x_1574_, v___x_1575_, v___y_1543_, v___y_1544_, v___y_1545_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_);
lean_dec_ref_known(v___x_1575_, 4);
if (lean_obj_tag(v___x_1576_) == 0)
{
lean_object* v_a_1577_; lean_object* v_fst_1578_; lean_object* v_snd_1579_; lean_object* v___x_1581_; uint8_t v_isShared_1582_; uint8_t v_isSharedCheck_1617_; 
v_a_1577_ = lean_ctor_get(v___x_1576_, 0);
lean_inc(v_a_1577_);
lean_dec_ref_known(v___x_1576_, 1);
v_fst_1578_ = lean_ctor_get(v_a_1577_, 0);
v_snd_1579_ = lean_ctor_get(v_a_1577_, 1);
v_isSharedCheck_1617_ = !lean_is_exclusive(v_a_1577_);
if (v_isSharedCheck_1617_ == 0)
{
v___x_1581_ = v_a_1577_;
v_isShared_1582_ = v_isSharedCheck_1617_;
goto v_resetjp_1580_;
}
else
{
lean_inc(v_snd_1579_);
lean_inc(v_fst_1578_);
lean_dec(v_a_1577_);
v___x_1581_ = lean_box(0);
v_isShared_1582_ = v_isSharedCheck_1617_;
goto v_resetjp_1580_;
}
v_resetjp_1580_:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; 
v___x_1583_ = l_Array_append___redArg(v_vs_1529_, v_imgs_1541_);
lean_dec_ref(v_imgs_1541_);
lean_inc_ref(v___x_1583_);
v___x_1584_ = l_Lean_Meta_Sym_mkForallFVarsS(v___x_1583_, v_fst_1578_, v___y_1544_, v___y_1545_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_);
if (lean_obj_tag(v___x_1584_) == 0)
{
lean_object* v_a_1585_; uint8_t v___x_1586_; uint8_t v___x_1587_; lean_object* v___x_1588_; 
v_a_1585_ = lean_ctor_get(v___x_1584_, 0);
lean_inc(v_a_1585_);
lean_dec_ref_known(v___x_1584_, 1);
v___x_1586_ = 0;
v___x_1587_ = 1;
v___x_1588_ = l_Lean_Meta_mkLambdaFVars(v___x_1583_, v_snd_1579_, v___x_1586_, v___x_1538_, v___x_1586_, v___x_1538_, v___x_1587_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_);
lean_dec_ref(v___x_1583_);
if (lean_obj_tag(v___x_1588_) == 0)
{
lean_object* v_a_1589_; lean_object* v___x_1591_; uint8_t v_isShared_1592_; uint8_t v_isSharedCheck_1600_; 
v_a_1589_ = lean_ctor_get(v___x_1588_, 0);
v_isSharedCheck_1600_ = !lean_is_exclusive(v___x_1588_);
if (v_isSharedCheck_1600_ == 0)
{
v___x_1591_ = v___x_1588_;
v_isShared_1592_ = v_isSharedCheck_1600_;
goto v_resetjp_1590_;
}
else
{
lean_inc(v_a_1589_);
lean_dec(v___x_1588_);
v___x_1591_ = lean_box(0);
v_isShared_1592_ = v_isSharedCheck_1600_;
goto v_resetjp_1590_;
}
v_resetjp_1590_:
{
lean_object* v___x_1593_; lean_object* v___x_1595_; 
v___x_1593_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1593_, 0, v_name_1539_);
lean_ctor_set(v___x_1593_, 1, v_a_1585_);
lean_ctor_set(v___x_1593_, 2, v_a_1589_);
lean_ctor_set(v___x_1593_, 3, v_source_1540_);
if (v_isShared_1582_ == 0)
{
lean_ctor_set(v___x_1581_, 1, v_boundSorts_1531_);
lean_ctor_set(v___x_1581_, 0, v___x_1593_);
v___x_1595_ = v___x_1581_;
goto v_reusejp_1594_;
}
else
{
lean_object* v_reuseFailAlloc_1599_; 
v_reuseFailAlloc_1599_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1599_, 0, v___x_1593_);
lean_ctor_set(v_reuseFailAlloc_1599_, 1, v_boundSorts_1531_);
v___x_1595_ = v_reuseFailAlloc_1599_;
goto v_reusejp_1594_;
}
v_reusejp_1594_:
{
lean_object* v___x_1597_; 
if (v_isShared_1592_ == 0)
{
lean_ctor_set(v___x_1591_, 0, v___x_1595_);
v___x_1597_ = v___x_1591_;
goto v_reusejp_1596_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v___x_1595_);
v___x_1597_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1596_;
}
v_reusejp_1596_:
{
return v___x_1597_;
}
}
}
}
else
{
lean_object* v_a_1601_; lean_object* v___x_1603_; uint8_t v_isShared_1604_; uint8_t v_isSharedCheck_1608_; 
lean_dec(v_a_1585_);
lean_del_object(v___x_1581_);
lean_dec(v_source_1540_);
lean_dec(v_name_1539_);
lean_dec_ref(v_boundSorts_1531_);
v_a_1601_ = lean_ctor_get(v___x_1588_, 0);
v_isSharedCheck_1608_ = !lean_is_exclusive(v___x_1588_);
if (v_isSharedCheck_1608_ == 0)
{
v___x_1603_ = v___x_1588_;
v_isShared_1604_ = v_isSharedCheck_1608_;
goto v_resetjp_1602_;
}
else
{
lean_inc(v_a_1601_);
lean_dec(v___x_1588_);
v___x_1603_ = lean_box(0);
v_isShared_1604_ = v_isSharedCheck_1608_;
goto v_resetjp_1602_;
}
v_resetjp_1602_:
{
lean_object* v___x_1606_; 
if (v_isShared_1604_ == 0)
{
v___x_1606_ = v___x_1603_;
goto v_reusejp_1605_;
}
else
{
lean_object* v_reuseFailAlloc_1607_; 
v_reuseFailAlloc_1607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1607_, 0, v_a_1601_);
v___x_1606_ = v_reuseFailAlloc_1607_;
goto v_reusejp_1605_;
}
v_reusejp_1605_:
{
return v___x_1606_;
}
}
}
}
else
{
lean_object* v_a_1609_; lean_object* v___x_1611_; uint8_t v_isShared_1612_; uint8_t v_isSharedCheck_1616_; 
lean_dec_ref(v___x_1583_);
lean_del_object(v___x_1581_);
lean_dec(v_snd_1579_);
lean_dec(v_source_1540_);
lean_dec(v_name_1539_);
lean_dec_ref(v_boundSorts_1531_);
v_a_1609_ = lean_ctor_get(v___x_1584_, 0);
v_isSharedCheck_1616_ = !lean_is_exclusive(v___x_1584_);
if (v_isSharedCheck_1616_ == 0)
{
v___x_1611_ = v___x_1584_;
v_isShared_1612_ = v_isSharedCheck_1616_;
goto v_resetjp_1610_;
}
else
{
lean_inc(v_a_1609_);
lean_dec(v___x_1584_);
v___x_1611_ = lean_box(0);
v_isShared_1612_ = v_isSharedCheck_1616_;
goto v_resetjp_1610_;
}
v_resetjp_1610_:
{
lean_object* v___x_1614_; 
if (v_isShared_1612_ == 0)
{
v___x_1614_ = v___x_1611_;
goto v_reusejp_1613_;
}
else
{
lean_object* v_reuseFailAlloc_1615_; 
v_reuseFailAlloc_1615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1615_, 0, v_a_1609_);
v___x_1614_ = v_reuseFailAlloc_1615_;
goto v_reusejp_1613_;
}
v_reusejp_1613_:
{
return v___x_1614_;
}
}
}
}
}
else
{
lean_object* v_a_1618_; lean_object* v___x_1620_; uint8_t v_isShared_1621_; uint8_t v_isSharedCheck_1625_; 
lean_dec_ref(v_imgs_1541_);
lean_dec(v_source_1540_);
lean_dec(v_name_1539_);
lean_dec_ref(v_boundSorts_1531_);
lean_dec_ref(v_vs_1529_);
v_a_1618_ = lean_ctor_get(v___x_1576_, 0);
v_isSharedCheck_1625_ = !lean_is_exclusive(v___x_1576_);
if (v_isSharedCheck_1625_ == 0)
{
v___x_1620_ = v___x_1576_;
v_isShared_1621_ = v_isSharedCheck_1625_;
goto v_resetjp_1619_;
}
else
{
lean_inc(v_a_1618_);
lean_dec(v___x_1576_);
v___x_1620_ = lean_box(0);
v_isShared_1621_ = v_isSharedCheck_1625_;
goto v_resetjp_1619_;
}
v_resetjp_1619_:
{
lean_object* v___x_1623_; 
if (v_isShared_1621_ == 0)
{
v___x_1623_ = v___x_1620_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1624_; 
v_reuseFailAlloc_1624_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1624_, 0, v_a_1618_);
v___x_1623_ = v_reuseFailAlloc_1624_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
return v___x_1623_;
}
}
}
}
else
{
lean_object* v_a_1626_; lean_object* v___x_1628_; uint8_t v_isShared_1629_; uint8_t v_isSharedCheck_1633_; 
lean_dec(v_fst_1567_);
lean_dec(v_fst_1566_);
lean_dec_ref(v_imgs_1541_);
lean_dec(v_source_1540_);
lean_dec(v_name_1539_);
lean_dec_ref(v_value_1537_);
lean_dec_ref(v_boundSorts_1531_);
lean_dec_ref(v_vs_1529_);
v_a_1626_ = lean_ctor_get(v___x_1569_, 0);
v_isSharedCheck_1633_ = !lean_is_exclusive(v___x_1569_);
if (v_isSharedCheck_1633_ == 0)
{
v___x_1628_ = v___x_1569_;
v_isShared_1629_ = v_isSharedCheck_1633_;
goto v_resetjp_1627_;
}
else
{
lean_inc(v_a_1626_);
lean_dec(v___x_1569_);
v___x_1628_ = lean_box(0);
v_isShared_1629_ = v_isSharedCheck_1633_;
goto v_resetjp_1627_;
}
v_resetjp_1627_:
{
lean_object* v___x_1631_; 
if (v_isShared_1629_ == 0)
{
v___x_1631_ = v___x_1628_;
goto v_reusejp_1630_;
}
else
{
lean_object* v_reuseFailAlloc_1632_; 
v_reuseFailAlloc_1632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1632_, 0, v_a_1626_);
v___x_1631_ = v_reuseFailAlloc_1632_;
goto v_reusejp_1630_;
}
v_reusejp_1630_:
{
return v___x_1631_;
}
}
}
}
else
{
lean_object* v_a_1634_; lean_object* v___x_1636_; uint8_t v_isShared_1637_; uint8_t v_isSharedCheck_1641_; 
lean_dec_ref(v_imgs_1541_);
lean_dec(v_source_1540_);
lean_dec(v_name_1539_);
lean_dec_ref(v_value_1537_);
lean_dec_ref(v_boundSorts_1531_);
lean_dec_ref(v_vs_1529_);
v_a_1634_ = lean_ctor_get(v___x_1563_, 0);
v_isSharedCheck_1641_ = !lean_is_exclusive(v___x_1563_);
if (v_isSharedCheck_1641_ == 0)
{
v___x_1636_ = v___x_1563_;
v_isShared_1637_ = v_isSharedCheck_1641_;
goto v_resetjp_1635_;
}
else
{
lean_inc(v_a_1634_);
lean_dec(v___x_1563_);
v___x_1636_ = lean_box(0);
v_isShared_1637_ = v_isSharedCheck_1641_;
goto v_resetjp_1635_;
}
v_resetjp_1635_:
{
lean_object* v___x_1639_; 
if (v_isShared_1637_ == 0)
{
v___x_1639_ = v___x_1636_;
goto v_reusejp_1638_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v_a_1634_);
v___x_1639_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1638_;
}
v_reusejp_1638_:
{
return v___x_1639_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__0___boxed(lean_object** _args){
lean_object* v_vs_1642_ = _args[0];
lean_object* v___x_1643_ = _args[1];
lean_object* v_boundSorts_1644_ = _args[2];
lean_object* v___x_1645_ = _args[3];
lean_object* v___x_1646_ = _args[4];
lean_object* v___x_1647_ = _args[5];
lean_object* v_body_1648_ = _args[6];
lean_object* v_xs_1649_ = _args[7];
lean_object* v_value_1650_ = _args[8];
lean_object* v___x_1651_ = _args[9];
lean_object* v_name_1652_ = _args[10];
lean_object* v_source_1653_ = _args[11];
lean_object* v_imgs_1654_ = _args[12];
lean_object* v___y_1655_ = _args[13];
lean_object* v___y_1656_ = _args[14];
lean_object* v___y_1657_ = _args[15];
lean_object* v___y_1658_ = _args[16];
lean_object* v___y_1659_ = _args[17];
lean_object* v___y_1660_ = _args[18];
lean_object* v___y_1661_ = _args[19];
lean_object* v___y_1662_ = _args[20];
lean_object* v___y_1663_ = _args[21];
_start:
{
size_t v___x_33078__boxed_1664_; uint8_t v___x_33079__boxed_1665_; lean_object* v_res_1666_; 
v___x_33078__boxed_1664_ = lean_unbox_usize(v___x_1647_);
lean_dec(v___x_1647_);
v___x_33079__boxed_1665_ = lean_unbox(v___x_1651_);
v_res_1666_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__0(v_vs_1642_, v___x_1643_, v_boundSorts_1644_, v___x_1645_, v___x_1646_, v___x_33078__boxed_1664_, v_body_1648_, v_xs_1649_, v_value_1650_, v___x_33079__boxed_1665_, v_name_1652_, v_source_1653_, v_imgs_1654_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_, v___y_1660_, v___y_1661_, v___y_1662_);
lean_dec(v___y_1662_);
lean_dec_ref(v___y_1661_);
lean_dec(v___y_1660_);
lean_dec_ref(v___y_1659_);
lean_dec(v___y_1658_);
lean_dec_ref(v___y_1657_);
lean_dec(v___y_1656_);
lean_dec_ref(v___y_1655_);
lean_dec_ref(v_xs_1649_);
lean_dec_ref(v_body_1648_);
return v_res_1666_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__4___redArg(lean_object* v_as_1667_, lean_object* v_bs_1668_, lean_object* v_i_1669_, lean_object* v_cs_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_){
_start:
{
lean_object* v___x_1678_; uint8_t v___x_1679_; 
v___x_1678_ = lean_array_get_size(v_as_1667_);
v___x_1679_ = lean_nat_dec_lt(v_i_1669_, v___x_1678_);
if (v___x_1679_ == 0)
{
lean_object* v___x_1680_; 
lean_dec(v_i_1669_);
v___x_1680_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1680_, 0, v_cs_1670_);
return v___x_1680_;
}
else
{
lean_object* v___x_1681_; uint8_t v___x_1682_; 
v___x_1681_ = lean_array_get_size(v_bs_1668_);
v___x_1682_ = lean_nat_dec_lt(v_i_1669_, v___x_1681_);
if (v___x_1682_ == 0)
{
lean_object* v___x_1683_; 
lean_dec(v_i_1669_);
v___x_1683_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1683_, 0, v_cs_1670_);
return v___x_1683_;
}
else
{
lean_object* v_b_1684_; lean_object* v_inImage_1685_; lean_object* v_a_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; 
v_b_1684_ = lean_array_fget_borrowed(v_bs_1668_, v_i_1669_);
v_inImage_1685_ = lean_ctor_get(v_b_1684_, 6);
v_a_1686_ = lean_array_fget_borrowed(v_as_1667_, v_i_1669_);
lean_inc(v_a_1686_);
lean_inc_ref(v_inImage_1685_);
v___x_1687_ = l_Lean_Expr_app___override(v_inImage_1685_, v_a_1686_);
v___x_1688_ = l_Lean_Meta_Sym_shareCommonInc(v___x_1687_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_);
if (lean_obj_tag(v___x_1688_) == 0)
{
lean_object* v_a_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; 
v_a_1689_ = lean_ctor_get(v___x_1688_, 0);
lean_inc(v_a_1689_);
lean_dec_ref_known(v___x_1688_, 1);
v___x_1690_ = lean_box(0);
v___x_1691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1691_, 0, v___x_1690_);
lean_ctor_set(v___x_1691_, 1, v_a_1689_);
v___x_1692_ = lean_unsigned_to_nat(1u);
v___x_1693_ = lean_nat_add(v_i_1669_, v___x_1692_);
lean_dec(v_i_1669_);
v___x_1694_ = lean_array_push(v_cs_1670_, v___x_1691_);
v_i_1669_ = v___x_1693_;
v_cs_1670_ = v___x_1694_;
goto _start;
}
else
{
lean_object* v_a_1696_; lean_object* v___x_1698_; uint8_t v_isShared_1699_; uint8_t v_isSharedCheck_1703_; 
lean_dec_ref(v_cs_1670_);
lean_dec(v_i_1669_);
v_a_1696_ = lean_ctor_get(v___x_1688_, 0);
v_isSharedCheck_1703_ = !lean_is_exclusive(v___x_1688_);
if (v_isSharedCheck_1703_ == 0)
{
v___x_1698_ = v___x_1688_;
v_isShared_1699_ = v_isSharedCheck_1703_;
goto v_resetjp_1697_;
}
else
{
lean_inc(v_a_1696_);
lean_dec(v___x_1688_);
v___x_1698_ = lean_box(0);
v_isShared_1699_ = v_isSharedCheck_1703_;
goto v_resetjp_1697_;
}
v_resetjp_1697_:
{
lean_object* v___x_1701_; 
if (v_isShared_1699_ == 0)
{
v___x_1701_ = v___x_1698_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v_a_1696_);
v___x_1701_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
return v___x_1701_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__4___redArg___boxed(lean_object* v_as_1704_, lean_object* v_bs_1705_, lean_object* v_i_1706_, lean_object* v_cs_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_){
_start:
{
lean_object* v_res_1715_; 
v_res_1715_ = l_Array_zipWithMAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__4___redArg(v_as_1704_, v_bs_1705_, v_i_1706_, v_cs_1707_, v___y_1708_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_, v___y_1713_);
lean_dec(v___y_1713_);
lean_dec_ref(v___y_1712_);
lean_dec(v___y_1711_);
lean_dec_ref(v___y_1710_);
lean_dec(v___y_1709_);
lean_dec_ref(v___y_1708_);
lean_dec_ref(v_bs_1705_);
lean_dec_ref(v_as_1704_);
return v_res_1715_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16___lam__0(lean_object* v___x_1716_, lean_object* v___x_1717_, lean_object* v_a_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_){
_start:
{
lean_object* v___x_32281__overap_1728_; lean_object* v___x_1729_; 
v___x_32281__overap_1728_ = l_instInhabitedOfMonad___redArg(v___x_1716_, v___x_1717_);
lean_inc(v___y_1726_);
lean_inc_ref(v___y_1725_);
lean_inc(v___y_1724_);
lean_inc_ref(v___y_1723_);
lean_inc(v___y_1722_);
lean_inc_ref(v___y_1721_);
lean_inc(v___y_1720_);
lean_inc_ref(v___y_1719_);
v___x_1729_ = lean_apply_9(v___x_32281__overap_1728_, v___y_1719_, v___y_1720_, v___y_1721_, v___y_1722_, v___y_1723_, v___y_1724_, v___y_1725_, v___y_1726_, lean_box(0));
return v___x_1729_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16___lam__0___boxed(lean_object* v___x_1730_, lean_object* v___x_1731_, lean_object* v_a_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_){
_start:
{
lean_object* v_res_1742_; 
v_res_1742_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16___lam__0(v___x_1730_, v___x_1731_, v_a_1732_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_);
lean_dec(v___y_1740_);
lean_dec_ref(v___y_1739_);
lean_dec(v___y_1738_);
lean_dec_ref(v___y_1737_);
lean_dec(v___y_1736_);
lean_dec_ref(v___y_1735_);
lean_dec(v___y_1734_);
lean_dec_ref(v___y_1733_);
lean_dec_ref(v_a_1732_);
return v_res_1742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16_spec__17___redArg___lam__0(lean_object* v_k_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v_b_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_){
_start:
{
lean_object* v___x_1754_; 
lean_inc(v___y_1752_);
lean_inc_ref(v___y_1751_);
lean_inc(v___y_1750_);
lean_inc_ref(v___y_1749_);
lean_inc(v___y_1747_);
lean_inc_ref(v___y_1746_);
lean_inc(v___y_1745_);
lean_inc_ref(v___y_1744_);
v___x_1754_ = lean_apply_10(v_k_1743_, v_b_1748_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1749_, v___y_1750_, v___y_1751_, v___y_1752_, lean_box(0));
return v___x_1754_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16_spec__17___redArg___lam__0___boxed(lean_object* v_k_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v_b_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_){
_start:
{
lean_object* v_res_1766_; 
v_res_1766_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16_spec__17___redArg___lam__0(v_k_1755_, v___y_1756_, v___y_1757_, v___y_1758_, v___y_1759_, v_b_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_);
lean_dec(v___y_1764_);
lean_dec_ref(v___y_1763_);
lean_dec(v___y_1762_);
lean_dec_ref(v___y_1761_);
lean_dec(v___y_1759_);
lean_dec_ref(v___y_1758_);
lean_dec(v___y_1757_);
lean_dec_ref(v___y_1756_);
return v_res_1766_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16_spec__17___redArg(lean_object* v_name_1767_, uint8_t v_bi_1768_, lean_object* v_type_1769_, lean_object* v_k_1770_, uint8_t v_kind_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_){
_start:
{
lean_object* v___f_1781_; lean_object* v___x_1782_; 
lean_inc(v___y_1775_);
lean_inc_ref(v___y_1774_);
lean_inc(v___y_1773_);
lean_inc_ref(v___y_1772_);
v___f_1781_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16_spec__17___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_1781_, 0, v_k_1770_);
lean_closure_set(v___f_1781_, 1, v___y_1772_);
lean_closure_set(v___f_1781_, 2, v___y_1773_);
lean_closure_set(v___f_1781_, 3, v___y_1774_);
lean_closure_set(v___f_1781_, 4, v___y_1775_);
v___x_1782_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1767_, v_bi_1768_, v_type_1769_, v___f_1781_, v_kind_1771_, v___y_1776_, v___y_1777_, v___y_1778_, v___y_1779_);
if (lean_obj_tag(v___x_1782_) == 0)
{
return v___x_1782_;
}
else
{
lean_object* v_a_1783_; lean_object* v___x_1785_; uint8_t v_isShared_1786_; uint8_t v_isSharedCheck_1790_; 
v_a_1783_ = lean_ctor_get(v___x_1782_, 0);
v_isSharedCheck_1790_ = !lean_is_exclusive(v___x_1782_);
if (v_isSharedCheck_1790_ == 0)
{
v___x_1785_ = v___x_1782_;
v_isShared_1786_ = v_isSharedCheck_1790_;
goto v_resetjp_1784_;
}
else
{
lean_inc(v_a_1783_);
lean_dec(v___x_1782_);
v___x_1785_ = lean_box(0);
v_isShared_1786_ = v_isSharedCheck_1790_;
goto v_resetjp_1784_;
}
v_resetjp_1784_:
{
lean_object* v___x_1788_; 
if (v_isShared_1786_ == 0)
{
v___x_1788_ = v___x_1785_;
goto v_reusejp_1787_;
}
else
{
lean_object* v_reuseFailAlloc_1789_; 
v_reuseFailAlloc_1789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1789_, 0, v_a_1783_);
v___x_1788_ = v_reuseFailAlloc_1789_;
goto v_reusejp_1787_;
}
v_reusejp_1787_:
{
return v___x_1788_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16_spec__17___redArg___boxed(lean_object* v_name_1791_, lean_object* v_bi_1792_, lean_object* v_type_1793_, lean_object* v_k_1794_, lean_object* v_kind_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_){
_start:
{
uint8_t v_bi_boxed_1805_; uint8_t v_kind_boxed_1806_; lean_object* v_res_1807_; 
v_bi_boxed_1805_ = lean_unbox(v_bi_1792_);
v_kind_boxed_1806_ = lean_unbox(v_kind_1795_);
v_res_1807_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16_spec__17___redArg(v_name_1791_, v_bi_boxed_1805_, v_type_1793_, v_k_1794_, v_kind_boxed_1806_, v___y_1796_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_);
lean_dec(v___y_1803_);
lean_dec_ref(v___y_1802_);
lean_dec(v___y_1801_);
lean_dec_ref(v___y_1800_);
lean_dec(v___y_1799_);
lean_dec_ref(v___y_1798_);
lean_dec(v___y_1797_);
lean_dec_ref(v___y_1796_);
return v_res_1807_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16___lam__1___boxed(lean_object* v_acc_1808_, lean_object* v_declInfos_1809_, lean_object* v_k_1810_, lean_object* v_kind_1811_, lean_object* v_x_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_){
_start:
{
uint8_t v_kind_boxed_1822_; lean_object* v_res_1823_; 
v_kind_boxed_1822_ = lean_unbox(v_kind_1811_);
v_res_1823_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16___lam__1(v_acc_1808_, v_declInfos_1809_, v_k_1810_, v_kind_boxed_1822_, v_x_1812_, v___y_1813_, v___y_1814_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_, v___y_1820_);
lean_dec(v___y_1820_);
lean_dec_ref(v___y_1819_);
lean_dec(v___y_1818_);
lean_dec_ref(v___y_1817_);
lean_dec(v___y_1816_);
lean_dec_ref(v___y_1815_);
lean_dec(v___y_1814_);
lean_dec_ref(v___y_1813_);
return v_res_1823_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16(lean_object* v_declInfos_1824_, lean_object* v_k_1825_, uint8_t v_kind_1826_, lean_object* v_acc_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_){
_start:
{
lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v_toApplicative_1839_; lean_object* v___x_1841_; uint8_t v_isShared_1842_; uint8_t v_isSharedCheck_1931_; 
v___x_1837_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__0);
v___x_1838_ = l_StateRefT_x27_instMonad___redArg(v___x_1837_);
v_toApplicative_1839_ = lean_ctor_get(v___x_1838_, 0);
v_isSharedCheck_1931_ = !lean_is_exclusive(v___x_1838_);
if (v_isSharedCheck_1931_ == 0)
{
lean_object* v_unused_1932_; 
v_unused_1932_ = lean_ctor_get(v___x_1838_, 1);
lean_dec(v_unused_1932_);
v___x_1841_ = v___x_1838_;
v_isShared_1842_ = v_isSharedCheck_1931_;
goto v_resetjp_1840_;
}
else
{
lean_inc(v_toApplicative_1839_);
lean_dec(v___x_1838_);
v___x_1841_ = lean_box(0);
v_isShared_1842_ = v_isSharedCheck_1931_;
goto v_resetjp_1840_;
}
v_resetjp_1840_:
{
lean_object* v_toFunctor_1843_; lean_object* v_toSeq_1844_; lean_object* v_toSeqLeft_1845_; lean_object* v_toSeqRight_1846_; lean_object* v___x_1848_; uint8_t v_isShared_1849_; uint8_t v_isSharedCheck_1929_; 
v_toFunctor_1843_ = lean_ctor_get(v_toApplicative_1839_, 0);
v_toSeq_1844_ = lean_ctor_get(v_toApplicative_1839_, 2);
v_toSeqLeft_1845_ = lean_ctor_get(v_toApplicative_1839_, 3);
v_toSeqRight_1846_ = lean_ctor_get(v_toApplicative_1839_, 4);
v_isSharedCheck_1929_ = !lean_is_exclusive(v_toApplicative_1839_);
if (v_isSharedCheck_1929_ == 0)
{
lean_object* v_unused_1930_; 
v_unused_1930_ = lean_ctor_get(v_toApplicative_1839_, 1);
lean_dec(v_unused_1930_);
v___x_1848_ = v_toApplicative_1839_;
v_isShared_1849_ = v_isSharedCheck_1929_;
goto v_resetjp_1847_;
}
else
{
lean_inc(v_toSeqRight_1846_);
lean_inc(v_toSeqLeft_1845_);
lean_inc(v_toSeq_1844_);
lean_inc(v_toFunctor_1843_);
lean_dec(v_toApplicative_1839_);
v___x_1848_ = lean_box(0);
v_isShared_1849_ = v_isSharedCheck_1929_;
goto v_resetjp_1847_;
}
v_resetjp_1847_:
{
lean_object* v___f_1850_; lean_object* v___f_1851_; lean_object* v___f_1852_; lean_object* v___f_1853_; lean_object* v___x_1854_; lean_object* v___f_1855_; lean_object* v___f_1856_; lean_object* v___f_1857_; lean_object* v___x_1859_; 
v___f_1850_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__1));
v___f_1851_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__2));
lean_inc_ref(v_toFunctor_1843_);
v___f_1852_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1852_, 0, v_toFunctor_1843_);
v___f_1853_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1853_, 0, v_toFunctor_1843_);
v___x_1854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1854_, 0, v___f_1852_);
lean_ctor_set(v___x_1854_, 1, v___f_1853_);
v___f_1855_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1855_, 0, v_toSeqRight_1846_);
v___f_1856_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1856_, 0, v_toSeqLeft_1845_);
v___f_1857_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1857_, 0, v_toSeq_1844_);
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 4, v___f_1855_);
lean_ctor_set(v___x_1848_, 3, v___f_1856_);
lean_ctor_set(v___x_1848_, 2, v___f_1857_);
lean_ctor_set(v___x_1848_, 1, v___f_1850_);
lean_ctor_set(v___x_1848_, 0, v___x_1854_);
v___x_1859_ = v___x_1848_;
goto v_reusejp_1858_;
}
else
{
lean_object* v_reuseFailAlloc_1928_; 
v_reuseFailAlloc_1928_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1928_, 0, v___x_1854_);
lean_ctor_set(v_reuseFailAlloc_1928_, 1, v___f_1850_);
lean_ctor_set(v_reuseFailAlloc_1928_, 2, v___f_1857_);
lean_ctor_set(v_reuseFailAlloc_1928_, 3, v___f_1856_);
lean_ctor_set(v_reuseFailAlloc_1928_, 4, v___f_1855_);
v___x_1859_ = v_reuseFailAlloc_1928_;
goto v_reusejp_1858_;
}
v_reusejp_1858_:
{
lean_object* v___x_1861_; 
if (v_isShared_1842_ == 0)
{
lean_ctor_set(v___x_1841_, 1, v___f_1851_);
lean_ctor_set(v___x_1841_, 0, v___x_1859_);
v___x_1861_ = v___x_1841_;
goto v_reusejp_1860_;
}
else
{
lean_object* v_reuseFailAlloc_1927_; 
v_reuseFailAlloc_1927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1927_, 0, v___x_1859_);
lean_ctor_set(v_reuseFailAlloc_1927_, 1, v___f_1851_);
v___x_1861_ = v_reuseFailAlloc_1927_;
goto v_reusejp_1860_;
}
v_reusejp_1860_:
{
lean_object* v___x_1862_; lean_object* v_toApplicative_1863_; lean_object* v___x_1865_; uint8_t v_isShared_1866_; uint8_t v_isSharedCheck_1925_; 
v___x_1862_ = l_StateRefT_x27_instMonad___redArg(v___x_1861_);
v_toApplicative_1863_ = lean_ctor_get(v___x_1862_, 0);
v_isSharedCheck_1925_ = !lean_is_exclusive(v___x_1862_);
if (v_isSharedCheck_1925_ == 0)
{
lean_object* v_unused_1926_; 
v_unused_1926_ = lean_ctor_get(v___x_1862_, 1);
lean_dec(v_unused_1926_);
v___x_1865_ = v___x_1862_;
v_isShared_1866_ = v_isSharedCheck_1925_;
goto v_resetjp_1864_;
}
else
{
lean_inc(v_toApplicative_1863_);
lean_dec(v___x_1862_);
v___x_1865_ = lean_box(0);
v_isShared_1866_ = v_isSharedCheck_1925_;
goto v_resetjp_1864_;
}
v_resetjp_1864_:
{
lean_object* v_toFunctor_1867_; lean_object* v_toSeq_1868_; lean_object* v_toSeqLeft_1869_; lean_object* v_toSeqRight_1870_; lean_object* v___x_1872_; uint8_t v_isShared_1873_; uint8_t v_isSharedCheck_1923_; 
v_toFunctor_1867_ = lean_ctor_get(v_toApplicative_1863_, 0);
v_toSeq_1868_ = lean_ctor_get(v_toApplicative_1863_, 2);
v_toSeqLeft_1869_ = lean_ctor_get(v_toApplicative_1863_, 3);
v_toSeqRight_1870_ = lean_ctor_get(v_toApplicative_1863_, 4);
v_isSharedCheck_1923_ = !lean_is_exclusive(v_toApplicative_1863_);
if (v_isSharedCheck_1923_ == 0)
{
lean_object* v_unused_1924_; 
v_unused_1924_ = lean_ctor_get(v_toApplicative_1863_, 1);
lean_dec(v_unused_1924_);
v___x_1872_ = v_toApplicative_1863_;
v_isShared_1873_ = v_isSharedCheck_1923_;
goto v_resetjp_1871_;
}
else
{
lean_inc(v_toSeqRight_1870_);
lean_inc(v_toSeqLeft_1869_);
lean_inc(v_toSeq_1868_);
lean_inc(v_toFunctor_1867_);
lean_dec(v_toApplicative_1863_);
v___x_1872_ = lean_box(0);
v_isShared_1873_ = v_isSharedCheck_1923_;
goto v_resetjp_1871_;
}
v_resetjp_1871_:
{
lean_object* v___f_1874_; lean_object* v___f_1875_; lean_object* v___f_1876_; lean_object* v___f_1877_; lean_object* v___x_1878_; lean_object* v___f_1879_; lean_object* v___f_1880_; lean_object* v___f_1881_; lean_object* v___x_1883_; 
v___f_1874_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__3));
v___f_1875_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1___closed__4));
lean_inc_ref(v_toFunctor_1867_);
v___f_1876_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1876_, 0, v_toFunctor_1867_);
v___f_1877_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1877_, 0, v_toFunctor_1867_);
v___x_1878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1878_, 0, v___f_1876_);
lean_ctor_set(v___x_1878_, 1, v___f_1877_);
v___f_1879_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1879_, 0, v_toSeqRight_1870_);
v___f_1880_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1880_, 0, v_toSeqLeft_1869_);
v___f_1881_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1881_, 0, v_toSeq_1868_);
if (v_isShared_1873_ == 0)
{
lean_ctor_set(v___x_1872_, 4, v___f_1879_);
lean_ctor_set(v___x_1872_, 3, v___f_1880_);
lean_ctor_set(v___x_1872_, 2, v___f_1881_);
lean_ctor_set(v___x_1872_, 1, v___f_1874_);
lean_ctor_set(v___x_1872_, 0, v___x_1878_);
v___x_1883_ = v___x_1872_;
goto v_reusejp_1882_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v___x_1878_);
lean_ctor_set(v_reuseFailAlloc_1922_, 1, v___f_1874_);
lean_ctor_set(v_reuseFailAlloc_1922_, 2, v___f_1881_);
lean_ctor_set(v_reuseFailAlloc_1922_, 3, v___f_1880_);
lean_ctor_set(v_reuseFailAlloc_1922_, 4, v___f_1879_);
v___x_1883_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1882_;
}
v_reusejp_1882_:
{
lean_object* v___x_1885_; 
if (v_isShared_1866_ == 0)
{
lean_ctor_set(v___x_1865_, 1, v___f_1875_);
lean_ctor_set(v___x_1865_, 0, v___x_1883_);
v___x_1885_ = v___x_1865_;
goto v_reusejp_1884_;
}
else
{
lean_object* v_reuseFailAlloc_1921_; 
v_reuseFailAlloc_1921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1921_, 0, v___x_1883_);
lean_ctor_set(v_reuseFailAlloc_1921_, 1, v___f_1875_);
v___x_1885_ = v_reuseFailAlloc_1921_;
goto v_reusejp_1884_;
}
v_reusejp_1884_:
{
lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; uint8_t v___x_1892_; 
v___x_1886_ = l_StateRefT_x27_instMonad___redArg(v___x_1885_);
v___x_1887_ = l_ReaderT_instMonad___redArg(v___x_1886_);
v___x_1888_ = l_StateRefT_x27_instMonad___redArg(v___x_1887_);
v___x_1889_ = l_ReaderT_instMonad___redArg(v___x_1888_);
v___x_1890_ = lean_array_get_size(v_acc_1827_);
v___x_1891_ = lean_array_get_size(v_declInfos_1824_);
v___x_1892_ = lean_nat_dec_lt(v___x_1890_, v___x_1891_);
if (v___x_1892_ == 0)
{
lean_object* v___x_1893_; 
lean_dec_ref(v___x_1889_);
lean_dec_ref(v_declInfos_1824_);
lean_inc(v___y_1835_);
lean_inc_ref(v___y_1834_);
lean_inc(v___y_1833_);
lean_inc_ref(v___y_1832_);
lean_inc(v___y_1831_);
lean_inc_ref(v___y_1830_);
lean_inc(v___y_1829_);
lean_inc_ref(v___y_1828_);
v___x_1893_ = lean_apply_10(v_k_1825_, v_acc_1827_, v___y_1828_, v___y_1829_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_, lean_box(0));
return v___x_1893_;
}
else
{
lean_object* v___x_1894_; uint8_t v___x_1895_; lean_object* v___x_1896_; lean_object* v___f_1897_; lean_object* v___f_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v_snd_1903_; lean_object* v_fst_1904_; lean_object* v_fst_1905_; lean_object* v_snd_1906_; lean_object* v___x_1907_; lean_object* v___f_1908_; lean_object* v___x_1909_; 
v___x_1894_ = lean_box(0);
v___x_1895_ = 0;
v___x_1896_ = l_Lean_instInhabitedExpr;
v___f_1897_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16___lam__0___boxed), 12, 2);
lean_closure_set(v___f_1897_, 0, v___x_1889_);
lean_closure_set(v___f_1897_, 1, v___x_1896_);
v___f_1898_ = lean_alloc_closure((void*)(l_Pi_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1898_, 0, v___f_1897_);
v___x_1899_ = lean_box(v___x_1895_);
v___x_1900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1900_, 0, v___x_1899_);
lean_ctor_set(v___x_1900_, 1, v___f_1898_);
v___x_1901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1901_, 0, v___x_1894_);
lean_ctor_set(v___x_1901_, 1, v___x_1900_);
v___x_1902_ = lean_array_get(v___x_1901_, v_declInfos_1824_, v___x_1890_);
lean_dec_ref_known(v___x_1901_, 2);
v_snd_1903_ = lean_ctor_get(v___x_1902_, 1);
lean_inc(v_snd_1903_);
v_fst_1904_ = lean_ctor_get(v___x_1902_, 0);
lean_inc(v_fst_1904_);
lean_dec(v___x_1902_);
v_fst_1905_ = lean_ctor_get(v_snd_1903_, 0);
lean_inc(v_fst_1905_);
v_snd_1906_ = lean_ctor_get(v_snd_1903_, 1);
lean_inc(v_snd_1906_);
lean_dec(v_snd_1903_);
v___x_1907_ = lean_box(v_kind_1826_);
lean_inc_ref(v_acc_1827_);
v___f_1908_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16___lam__1___boxed), 14, 4);
lean_closure_set(v___f_1908_, 0, v_acc_1827_);
lean_closure_set(v___f_1908_, 1, v_declInfos_1824_);
lean_closure_set(v___f_1908_, 2, v_k_1825_);
lean_closure_set(v___f_1908_, 3, v___x_1907_);
lean_inc(v___y_1835_);
lean_inc_ref(v___y_1834_);
lean_inc(v___y_1833_);
lean_inc_ref(v___y_1832_);
lean_inc(v___y_1831_);
lean_inc_ref(v___y_1830_);
lean_inc(v___y_1829_);
lean_inc_ref(v___y_1828_);
v___x_1909_ = lean_apply_10(v_snd_1906_, v_acc_1827_, v___y_1828_, v___y_1829_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_, lean_box(0));
if (lean_obj_tag(v___x_1909_) == 0)
{
lean_object* v_a_1910_; uint8_t v___x_1911_; lean_object* v___x_1912_; 
v_a_1910_ = lean_ctor_get(v___x_1909_, 0);
lean_inc(v_a_1910_);
lean_dec_ref_known(v___x_1909_, 1);
v___x_1911_ = lean_unbox(v_fst_1905_);
lean_dec(v_fst_1905_);
v___x_1912_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16_spec__17___redArg(v_fst_1904_, v___x_1911_, v_a_1910_, v___f_1908_, v_kind_1826_, v___y_1828_, v___y_1829_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_);
return v___x_1912_;
}
else
{
lean_object* v_a_1913_; lean_object* v___x_1915_; uint8_t v_isShared_1916_; uint8_t v_isSharedCheck_1920_; 
lean_dec_ref(v___f_1908_);
lean_dec(v_fst_1905_);
lean_dec(v_fst_1904_);
v_a_1913_ = lean_ctor_get(v___x_1909_, 0);
v_isSharedCheck_1920_ = !lean_is_exclusive(v___x_1909_);
if (v_isSharedCheck_1920_ == 0)
{
v___x_1915_ = v___x_1909_;
v_isShared_1916_ = v_isSharedCheck_1920_;
goto v_resetjp_1914_;
}
else
{
lean_inc(v_a_1913_);
lean_dec(v___x_1909_);
v___x_1915_ = lean_box(0);
v_isShared_1916_ = v_isSharedCheck_1920_;
goto v_resetjp_1914_;
}
v_resetjp_1914_:
{
lean_object* v___x_1918_; 
if (v_isShared_1916_ == 0)
{
v___x_1918_ = v___x_1915_;
goto v_reusejp_1917_;
}
else
{
lean_object* v_reuseFailAlloc_1919_; 
v_reuseFailAlloc_1919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1919_, 0, v_a_1913_);
v___x_1918_ = v_reuseFailAlloc_1919_;
goto v_reusejp_1917_;
}
v_reusejp_1917_:
{
return v___x_1918_;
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
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16___lam__1(lean_object* v_acc_1933_, lean_object* v_declInfos_1934_, lean_object* v_k_1935_, uint8_t v_kind_1936_, lean_object* v_x_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_){
_start:
{
lean_object* v___x_1947_; lean_object* v___x_1948_; 
v___x_1947_ = lean_array_push(v_acc_1933_, v_x_1937_);
v___x_1948_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16(v_declInfos_1934_, v_k_1935_, v_kind_1936_, v___x_1947_, v___y_1938_, v___y_1939_, v___y_1940_, v___y_1941_, v___y_1942_, v___y_1943_, v___y_1944_, v___y_1945_);
return v___x_1948_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16___boxed(lean_object* v_declInfos_1949_, lean_object* v_k_1950_, lean_object* v_kind_1951_, lean_object* v_acc_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_){
_start:
{
uint8_t v_kind_boxed_1962_; lean_object* v_res_1963_; 
v_kind_boxed_1962_ = lean_unbox(v_kind_1951_);
v_res_1963_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16(v_declInfos_1949_, v_k_1950_, v_kind_boxed_1962_, v_acc_1952_, v___y_1953_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_);
lean_dec(v___y_1960_);
lean_dec_ref(v___y_1959_);
lean_dec(v___y_1958_);
lean_dec_ref(v___y_1957_);
lean_dec(v___y_1956_);
lean_dec_ref(v___y_1955_);
lean_dec(v___y_1954_);
lean_dec_ref(v___y_1953_);
return v_res_1963_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13(lean_object* v_declInfos_1966_, lean_object* v_k_1967_, uint8_t v_kind_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_){
_start:
{
lean_object* v___x_1978_; lean_object* v___x_1979_; 
v___x_1978_ = ((lean_object*)(l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13___closed__0));
v___x_1979_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16(v_declInfos_1966_, v_k_1967_, v_kind_1968_, v___x_1978_, v___y_1969_, v___y_1970_, v___y_1971_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_, v___y_1976_);
return v___x_1979_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13___boxed(lean_object* v_declInfos_1980_, lean_object* v_k_1981_, lean_object* v_kind_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_){
_start:
{
uint8_t v_kind_boxed_1992_; lean_object* v_res_1993_; 
v_kind_boxed_1992_ = lean_unbox(v_kind_1982_);
v_res_1993_ = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13(v_declInfos_1980_, v_k_1981_, v_kind_boxed_1992_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_, v___y_1988_, v___y_1989_, v___y_1990_);
lean_dec(v___y_1990_);
lean_dec_ref(v___y_1989_);
lean_dec(v___y_1988_);
lean_dec_ref(v___y_1987_);
lean_dec(v___y_1986_);
lean_dec_ref(v___y_1985_);
lean_dec(v___y_1984_);
lean_dec_ref(v___y_1983_);
return v_res_1993_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__12(size_t v_sz_1994_, size_t v_i_1995_, lean_object* v_bs_1996_){
_start:
{
uint8_t v___x_1997_; 
v___x_1997_ = lean_usize_dec_lt(v_i_1995_, v_sz_1994_);
if (v___x_1997_ == 0)
{
return v_bs_1996_;
}
else
{
lean_object* v_v_1998_; lean_object* v_fst_1999_; lean_object* v_snd_2000_; lean_object* v___x_2002_; uint8_t v_isShared_2003_; uint8_t v_isSharedCheck_2016_; 
v_v_1998_ = lean_array_uget(v_bs_1996_, v_i_1995_);
v_fst_1999_ = lean_ctor_get(v_v_1998_, 0);
v_snd_2000_ = lean_ctor_get(v_v_1998_, 1);
v_isSharedCheck_2016_ = !lean_is_exclusive(v_v_1998_);
if (v_isSharedCheck_2016_ == 0)
{
v___x_2002_ = v_v_1998_;
v_isShared_2003_ = v_isSharedCheck_2016_;
goto v_resetjp_2001_;
}
else
{
lean_inc(v_snd_2000_);
lean_inc(v_fst_1999_);
lean_dec(v_v_1998_);
v___x_2002_ = lean_box(0);
v_isShared_2003_ = v_isSharedCheck_2016_;
goto v_resetjp_2001_;
}
v_resetjp_2001_:
{
lean_object* v___x_2004_; lean_object* v_bs_x27_2005_; uint8_t v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2009_; 
v___x_2004_ = lean_unsigned_to_nat(0u);
v_bs_x27_2005_ = lean_array_uset(v_bs_1996_, v_i_1995_, v___x_2004_);
v___x_2006_ = 0;
v___x_2007_ = lean_box(v___x_2006_);
if (v_isShared_2003_ == 0)
{
lean_ctor_set(v___x_2002_, 0, v___x_2007_);
v___x_2009_ = v___x_2002_;
goto v_reusejp_2008_;
}
else
{
lean_object* v_reuseFailAlloc_2015_; 
v_reuseFailAlloc_2015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2015_, 0, v___x_2007_);
lean_ctor_set(v_reuseFailAlloc_2015_, 1, v_snd_2000_);
v___x_2009_ = v_reuseFailAlloc_2015_;
goto v_reusejp_2008_;
}
v_reusejp_2008_:
{
lean_object* v___x_2010_; size_t v___x_2011_; size_t v___x_2012_; lean_object* v___x_2013_; 
v___x_2010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2010_, 0, v_fst_1999_);
lean_ctor_set(v___x_2010_, 1, v___x_2009_);
v___x_2011_ = ((size_t)1ULL);
v___x_2012_ = lean_usize_add(v_i_1995_, v___x_2011_);
v___x_2013_ = lean_array_uset(v_bs_x27_2005_, v_i_1995_, v___x_2010_);
v_i_1995_ = v___x_2012_;
v_bs_1996_ = v___x_2013_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__12___boxed(lean_object* v_sz_2017_, lean_object* v_i_2018_, lean_object* v_bs_2019_){
_start:
{
size_t v_sz_boxed_2020_; size_t v_i_boxed_2021_; lean_object* v_res_2022_; 
v_sz_boxed_2020_ = lean_unbox_usize(v_sz_2017_);
lean_dec(v_sz_2017_);
v_i_boxed_2021_ = lean_unbox_usize(v_i_2018_);
lean_dec(v_i_2018_);
v_res_2022_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__12(v_sz_boxed_2020_, v_i_boxed_2021_, v_bs_2019_);
return v_res_2022_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9(lean_object* v_declInfos_2023_, lean_object* v_k_2024_, uint8_t v_kind_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_){
_start:
{
size_t v_sz_2035_; size_t v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; 
v_sz_2035_ = lean_array_size(v_declInfos_2023_);
v___x_2036_ = ((size_t)0ULL);
v___x_2037_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__12(v_sz_2035_, v___x_2036_, v_declInfos_2023_);
v___x_2038_ = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13(v___x_2037_, v_k_2024_, v_kind_2025_, v___y_2026_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_);
return v___x_2038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9___boxed(lean_object* v_declInfos_2039_, lean_object* v_k_2040_, lean_object* v_kind_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_){
_start:
{
uint8_t v_kind_boxed_2051_; lean_object* v_res_2052_; 
v_kind_boxed_2051_ = lean_unbox(v_kind_2041_);
v_res_2052_ = l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9(v_declInfos_2039_, v_k_2040_, v_kind_boxed_2051_, v___y_2042_, v___y_2043_, v___y_2044_, v___y_2045_, v___y_2046_, v___y_2047_, v___y_2048_, v___y_2049_);
lean_dec(v___y_2049_);
lean_dec_ref(v___y_2048_);
lean_dec(v___y_2047_);
lean_dec_ref(v___y_2046_);
lean_dec(v___y_2045_);
lean_dec_ref(v___y_2044_);
lean_dec(v___y_2043_);
lean_dec_ref(v___y_2042_);
return v_res_2052_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__8___lam__0(lean_object* v_snd_2053_, lean_object* v_x_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_, lean_object* v___y_2059_, lean_object* v___y_2060_, lean_object* v___y_2061_, lean_object* v___y_2062_){
_start:
{
lean_object* v___x_2064_; 
v___x_2064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2064_, 0, v_snd_2053_);
return v___x_2064_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__8___lam__0___boxed(lean_object* v_snd_2065_, lean_object* v_x_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_){
_start:
{
lean_object* v_res_2076_; 
v_res_2076_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__8___lam__0(v_snd_2065_, v_x_2066_, v___y_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_, v___y_2072_, v___y_2073_, v___y_2074_);
lean_dec(v___y_2074_);
lean_dec_ref(v___y_2073_);
lean_dec(v___y_2072_);
lean_dec_ref(v___y_2071_);
lean_dec(v___y_2070_);
lean_dec_ref(v___y_2069_);
lean_dec(v___y_2068_);
lean_dec_ref(v___y_2067_);
lean_dec_ref(v_x_2066_);
return v_res_2076_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__8(size_t v_sz_2077_, size_t v_i_2078_, lean_object* v_bs_2079_){
_start:
{
uint8_t v___x_2080_; 
v___x_2080_ = lean_usize_dec_lt(v_i_2078_, v_sz_2077_);
if (v___x_2080_ == 0)
{
return v_bs_2079_;
}
else
{
lean_object* v_v_2081_; lean_object* v_fst_2082_; lean_object* v_snd_2083_; lean_object* v___x_2085_; uint8_t v_isShared_2086_; uint8_t v_isSharedCheck_2097_; 
v_v_2081_ = lean_array_uget(v_bs_2079_, v_i_2078_);
v_fst_2082_ = lean_ctor_get(v_v_2081_, 0);
v_snd_2083_ = lean_ctor_get(v_v_2081_, 1);
v_isSharedCheck_2097_ = !lean_is_exclusive(v_v_2081_);
if (v_isSharedCheck_2097_ == 0)
{
v___x_2085_ = v_v_2081_;
v_isShared_2086_ = v_isSharedCheck_2097_;
goto v_resetjp_2084_;
}
else
{
lean_inc(v_snd_2083_);
lean_inc(v_fst_2082_);
lean_dec(v_v_2081_);
v___x_2085_ = lean_box(0);
v_isShared_2086_ = v_isSharedCheck_2097_;
goto v_resetjp_2084_;
}
v_resetjp_2084_:
{
lean_object* v___x_2087_; lean_object* v_bs_x27_2088_; lean_object* v___f_2089_; lean_object* v___x_2091_; 
v___x_2087_ = lean_unsigned_to_nat(0u);
v_bs_x27_2088_ = lean_array_uset(v_bs_2079_, v_i_2078_, v___x_2087_);
v___f_2089_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__8___lam__0___boxed), 11, 1);
lean_closure_set(v___f_2089_, 0, v_snd_2083_);
if (v_isShared_2086_ == 0)
{
lean_ctor_set(v___x_2085_, 1, v___f_2089_);
v___x_2091_ = v___x_2085_;
goto v_reusejp_2090_;
}
else
{
lean_object* v_reuseFailAlloc_2096_; 
v_reuseFailAlloc_2096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2096_, 0, v_fst_2082_);
lean_ctor_set(v_reuseFailAlloc_2096_, 1, v___f_2089_);
v___x_2091_ = v_reuseFailAlloc_2096_;
goto v_reusejp_2090_;
}
v_reusejp_2090_:
{
size_t v___x_2092_; size_t v___x_2093_; lean_object* v___x_2094_; 
v___x_2092_ = ((size_t)1ULL);
v___x_2093_ = lean_usize_add(v_i_2078_, v___x_2092_);
v___x_2094_ = lean_array_uset(v_bs_x27_2088_, v_i_2078_, v___x_2091_);
v_i_2078_ = v___x_2093_;
v_bs_2079_ = v___x_2094_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__8___boxed(lean_object* v_sz_2098_, lean_object* v_i_2099_, lean_object* v_bs_2100_){
_start:
{
size_t v_sz_boxed_2101_; size_t v_i_boxed_2102_; lean_object* v_res_2103_; 
v_sz_boxed_2101_ = lean_unbox_usize(v_sz_2098_);
lean_dec(v_sz_2098_);
v_i_boxed_2102_ = lean_unbox_usize(v_i_2099_);
lean_dec(v_i_2099_);
v_res_2103_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__8(v_sz_boxed_2101_, v_i_boxed_2102_, v_bs_2100_);
return v_res_2103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5(lean_object* v_declInfos_2104_, lean_object* v_k_2105_, uint8_t v_kind_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_){
_start:
{
size_t v_sz_2116_; size_t v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; 
v_sz_2116_ = lean_array_size(v_declInfos_2104_);
v___x_2117_ = ((size_t)0ULL);
v___x_2118_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__8(v_sz_2116_, v___x_2117_, v_declInfos_2104_);
v___x_2119_ = l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9(v___x_2118_, v_k_2105_, v_kind_2106_, v___y_2107_, v___y_2108_, v___y_2109_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_);
return v___x_2119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5___boxed(lean_object* v_declInfos_2120_, lean_object* v_k_2121_, lean_object* v_kind_2122_, lean_object* v___y_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_){
_start:
{
uint8_t v_kind_boxed_2132_; lean_object* v_res_2133_; 
v_kind_boxed_2132_ = lean_unbox(v_kind_2122_);
v_res_2133_ = l_Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5(v_declInfos_2120_, v_k_2121_, v_kind_boxed_2132_, v___y_2123_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_);
lean_dec(v___y_2130_);
lean_dec_ref(v___y_2129_);
lean_dec(v___y_2128_);
lean_dec_ref(v___y_2127_);
lean_dec(v___y_2126_);
lean_dec_ref(v___y_2125_);
lean_dec(v___y_2124_);
lean_dec_ref(v___y_2123_);
return v_res_2133_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__1(lean_object* v___x_2134_, lean_object* v_boundSorts_2135_, lean_object* v___x_2136_, lean_object* v___x_2137_, size_t v___x_2138_, lean_object* v_body_2139_, lean_object* v_xs_2140_, lean_object* v_value_2141_, uint8_t v___x_2142_, lean_object* v_name_2143_, lean_object* v_source_2144_, lean_object* v_a_2145_, lean_object* v___x_2146_, lean_object* v_vs_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_){
_start:
{
lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___f_2159_; lean_object* v___x_2160_; 
v___x_2157_ = lean_box_usize(v___x_2138_);
v___x_2158_ = lean_box(v___x_2142_);
lean_inc(v___x_2134_);
lean_inc_ref(v_vs_2147_);
v___f_2159_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__0___boxed), 22, 12);
lean_closure_set(v___f_2159_, 0, v_vs_2147_);
lean_closure_set(v___f_2159_, 1, v___x_2134_);
lean_closure_set(v___f_2159_, 2, v_boundSorts_2135_);
lean_closure_set(v___f_2159_, 3, v___x_2136_);
lean_closure_set(v___f_2159_, 4, v___x_2137_);
lean_closure_set(v___f_2159_, 5, v___x_2157_);
lean_closure_set(v___f_2159_, 6, v_body_2139_);
lean_closure_set(v___f_2159_, 7, v_xs_2140_);
lean_closure_set(v___f_2159_, 8, v_value_2141_);
lean_closure_set(v___f_2159_, 9, v___x_2158_);
lean_closure_set(v___f_2159_, 10, v_name_2143_);
lean_closure_set(v___f_2159_, 11, v_source_2144_);
v___x_2160_ = l_Array_zipWithMAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__4___redArg(v_vs_2147_, v_a_2145_, v___x_2134_, v___x_2146_, v___y_2150_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_);
lean_dec_ref(v_vs_2147_);
if (lean_obj_tag(v___x_2160_) == 0)
{
lean_object* v_a_2161_; uint8_t v___x_2162_; lean_object* v___x_2163_; 
v_a_2161_ = lean_ctor_get(v___x_2160_, 0);
lean_inc(v_a_2161_);
lean_dec_ref_known(v___x_2160_, 1);
v___x_2162_ = 0;
v___x_2163_ = l_Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5(v_a_2161_, v___f_2159_, v___x_2162_, v___y_2148_, v___y_2149_, v___y_2150_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_);
return v___x_2163_;
}
else
{
lean_object* v_a_2164_; lean_object* v___x_2166_; uint8_t v_isShared_2167_; uint8_t v_isSharedCheck_2171_; 
lean_dec_ref(v___f_2159_);
v_a_2164_ = lean_ctor_get(v___x_2160_, 0);
v_isSharedCheck_2171_ = !lean_is_exclusive(v___x_2160_);
if (v_isSharedCheck_2171_ == 0)
{
v___x_2166_ = v___x_2160_;
v_isShared_2167_ = v_isSharedCheck_2171_;
goto v_resetjp_2165_;
}
else
{
lean_inc(v_a_2164_);
lean_dec(v___x_2160_);
v___x_2166_ = lean_box(0);
v_isShared_2167_ = v_isSharedCheck_2171_;
goto v_resetjp_2165_;
}
v_resetjp_2165_:
{
lean_object* v___x_2169_; 
if (v_isShared_2167_ == 0)
{
v___x_2169_ = v___x_2166_;
goto v_reusejp_2168_;
}
else
{
lean_object* v_reuseFailAlloc_2170_; 
v_reuseFailAlloc_2170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2170_, 0, v_a_2164_);
v___x_2169_ = v_reuseFailAlloc_2170_;
goto v_reusejp_2168_;
}
v_reusejp_2168_:
{
return v___x_2169_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__1___boxed(lean_object** _args){
lean_object* v___x_2172_ = _args[0];
lean_object* v_boundSorts_2173_ = _args[1];
lean_object* v___x_2174_ = _args[2];
lean_object* v___x_2175_ = _args[3];
lean_object* v___x_2176_ = _args[4];
lean_object* v_body_2177_ = _args[5];
lean_object* v_xs_2178_ = _args[6];
lean_object* v_value_2179_ = _args[7];
lean_object* v___x_2180_ = _args[8];
lean_object* v_name_2181_ = _args[9];
lean_object* v_source_2182_ = _args[10];
lean_object* v_a_2183_ = _args[11];
lean_object* v___x_2184_ = _args[12];
lean_object* v_vs_2185_ = _args[13];
lean_object* v___y_2186_ = _args[14];
lean_object* v___y_2187_ = _args[15];
lean_object* v___y_2188_ = _args[16];
lean_object* v___y_2189_ = _args[17];
lean_object* v___y_2190_ = _args[18];
lean_object* v___y_2191_ = _args[19];
lean_object* v___y_2192_ = _args[20];
lean_object* v___y_2193_ = _args[21];
lean_object* v___y_2194_ = _args[22];
_start:
{
size_t v___x_33911__boxed_2195_; uint8_t v___x_33912__boxed_2196_; lean_object* v_res_2197_; 
v___x_33911__boxed_2195_ = lean_unbox_usize(v___x_2176_);
lean_dec(v___x_2176_);
v___x_33912__boxed_2196_ = lean_unbox(v___x_2180_);
v_res_2197_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__1(v___x_2172_, v_boundSorts_2173_, v___x_2174_, v___x_2175_, v___x_33911__boxed_2195_, v_body_2177_, v_xs_2178_, v_value_2179_, v___x_33912__boxed_2196_, v_name_2181_, v_source_2182_, v_a_2183_, v___x_2184_, v_vs_2185_, v___y_2186_, v___y_2187_, v___y_2188_, v___y_2189_, v___y_2190_, v___y_2191_, v___y_2192_, v___y_2193_);
lean_dec(v___y_2193_);
lean_dec_ref(v___y_2192_);
lean_dec(v___y_2191_);
lean_dec_ref(v___y_2190_);
lean_dec(v___y_2189_);
lean_dec_ref(v___y_2188_);
lean_dec(v___y_2187_);
lean_dec_ref(v___y_2186_);
lean_dec_ref(v_a_2183_);
return v_res_2197_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__6___redArg(lean_object* v_as_2198_, size_t v_sz_2199_, size_t v_i_2200_, lean_object* v_b_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_, lean_object* v___y_2207_){
_start:
{
uint8_t v___x_2209_; 
v___x_2209_ = lean_usize_dec_lt(v_i_2200_, v_sz_2199_);
if (v___x_2209_ == 0)
{
lean_object* v___x_2210_; 
v___x_2210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2210_, 0, v_b_2201_);
return v___x_2210_;
}
else
{
lean_object* v_snd_2211_; lean_object* v_fst_2212_; lean_object* v___x_2214_; uint8_t v_isShared_2215_; uint8_t v_isSharedCheck_2271_; 
v_snd_2211_ = lean_ctor_get(v_b_2201_, 1);
v_fst_2212_ = lean_ctor_get(v_b_2201_, 0);
v_isSharedCheck_2271_ = !lean_is_exclusive(v_b_2201_);
if (v_isSharedCheck_2271_ == 0)
{
v___x_2214_ = v_b_2201_;
v_isShared_2215_ = v_isSharedCheck_2271_;
goto v_resetjp_2213_;
}
else
{
lean_inc(v_snd_2211_);
lean_inc(v_fst_2212_);
lean_dec(v_b_2201_);
v___x_2214_ = lean_box(0);
v_isShared_2215_ = v_isSharedCheck_2271_;
goto v_resetjp_2213_;
}
v_resetjp_2213_:
{
lean_object* v_array_2216_; lean_object* v_start_2217_; lean_object* v_stop_2218_; uint8_t v___x_2219_; 
v_array_2216_ = lean_ctor_get(v_snd_2211_, 0);
v_start_2217_ = lean_ctor_get(v_snd_2211_, 1);
v_stop_2218_ = lean_ctor_get(v_snd_2211_, 2);
v___x_2219_ = lean_nat_dec_lt(v_start_2217_, v_stop_2218_);
if (v___x_2219_ == 0)
{
lean_object* v___x_2221_; 
if (v_isShared_2215_ == 0)
{
v___x_2221_ = v___x_2214_;
goto v_reusejp_2220_;
}
else
{
lean_object* v_reuseFailAlloc_2223_; 
v_reuseFailAlloc_2223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2223_, 0, v_fst_2212_);
lean_ctor_set(v_reuseFailAlloc_2223_, 1, v_snd_2211_);
v___x_2221_ = v_reuseFailAlloc_2223_;
goto v_reusejp_2220_;
}
v_reusejp_2220_:
{
lean_object* v___x_2222_; 
v___x_2222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2222_, 0, v___x_2221_);
return v___x_2222_;
}
}
else
{
lean_object* v___x_2225_; uint8_t v_isShared_2226_; uint8_t v_isSharedCheck_2267_; 
lean_inc(v_stop_2218_);
lean_inc(v_start_2217_);
lean_inc_ref(v_array_2216_);
v_isSharedCheck_2267_ = !lean_is_exclusive(v_snd_2211_);
if (v_isSharedCheck_2267_ == 0)
{
lean_object* v_unused_2268_; lean_object* v_unused_2269_; lean_object* v_unused_2270_; 
v_unused_2268_ = lean_ctor_get(v_snd_2211_, 2);
lean_dec(v_unused_2268_);
v_unused_2269_ = lean_ctor_get(v_snd_2211_, 1);
lean_dec(v_unused_2269_);
v_unused_2270_ = lean_ctor_get(v_snd_2211_, 0);
lean_dec(v_unused_2270_);
v___x_2225_ = v_snd_2211_;
v_isShared_2226_ = v_isSharedCheck_2267_;
goto v_resetjp_2224_;
}
else
{
lean_dec(v_snd_2211_);
v___x_2225_ = lean_box(0);
v_isShared_2226_ = v_isSharedCheck_2267_;
goto v_resetjp_2224_;
}
v_resetjp_2224_:
{
lean_object* v_a_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2232_; 
v_a_2227_ = lean_array_uget_borrowed(v_as_2198_, v_i_2200_);
v___x_2228_ = lean_array_fget(v_array_2216_, v_start_2217_);
v___x_2229_ = lean_unsigned_to_nat(1u);
v___x_2230_ = lean_nat_add(v_start_2217_, v___x_2229_);
lean_dec(v_start_2217_);
if (v_isShared_2226_ == 0)
{
lean_ctor_set(v___x_2225_, 1, v___x_2230_);
v___x_2232_ = v___x_2225_;
goto v_reusejp_2231_;
}
else
{
lean_object* v_reuseFailAlloc_2266_; 
v_reuseFailAlloc_2266_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2266_, 0, v_array_2216_);
lean_ctor_set(v_reuseFailAlloc_2266_, 1, v___x_2230_);
lean_ctor_set(v_reuseFailAlloc_2266_, 2, v_stop_2218_);
v___x_2232_ = v_reuseFailAlloc_2266_;
goto v_reusejp_2231_;
}
v_reusejp_2231_:
{
lean_object* v___x_2233_; lean_object* v___x_2234_; 
v___x_2233_ = l_Lean_Expr_fvarId_x21(v_a_2227_);
v___x_2234_ = l_Lean_FVarId_getUserName___redArg(v___x_2233_, v___y_2204_, v___y_2206_, v___y_2207_);
if (lean_obj_tag(v___x_2234_) == 0)
{
lean_object* v_a_2235_; lean_object* v_width_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; 
v_a_2235_ = lean_ctor_get(v___x_2234_, 0);
lean_inc(v_a_2235_);
lean_dec_ref_known(v___x_2234_, 1);
v_width_2236_ = lean_ctor_get(v___x_2228_, 1);
lean_inc(v_width_2236_);
lean_dec(v___x_2228_);
v___x_2237_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__15, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__15_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__15);
v___x_2238_ = l_Lean_mkNatLit(v_width_2236_);
v___x_2239_ = l_Lean_Expr_app___override(v___x_2237_, v___x_2238_);
v___x_2240_ = l_Lean_Meta_Sym_shareCommonInc(v___x_2239_, v___y_2202_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_);
if (lean_obj_tag(v___x_2240_) == 0)
{
lean_object* v_a_2241_; lean_object* v___x_2243_; 
v_a_2241_ = lean_ctor_get(v___x_2240_, 0);
lean_inc(v_a_2241_);
lean_dec_ref_known(v___x_2240_, 1);
if (v_isShared_2215_ == 0)
{
lean_ctor_set(v___x_2214_, 1, v_a_2241_);
lean_ctor_set(v___x_2214_, 0, v_a_2235_);
v___x_2243_ = v___x_2214_;
goto v_reusejp_2242_;
}
else
{
lean_object* v_reuseFailAlloc_2249_; 
v_reuseFailAlloc_2249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2249_, 0, v_a_2235_);
lean_ctor_set(v_reuseFailAlloc_2249_, 1, v_a_2241_);
v___x_2243_ = v_reuseFailAlloc_2249_;
goto v_reusejp_2242_;
}
v_reusejp_2242_:
{
lean_object* v___x_2244_; lean_object* v___x_2245_; size_t v___x_2246_; size_t v___x_2247_; 
v___x_2244_ = lean_array_push(v_fst_2212_, v___x_2243_);
v___x_2245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2245_, 0, v___x_2244_);
lean_ctor_set(v___x_2245_, 1, v___x_2232_);
v___x_2246_ = ((size_t)1ULL);
v___x_2247_ = lean_usize_add(v_i_2200_, v___x_2246_);
v_i_2200_ = v___x_2247_;
v_b_2201_ = v___x_2245_;
goto _start;
}
}
else
{
lean_object* v_a_2250_; lean_object* v___x_2252_; uint8_t v_isShared_2253_; uint8_t v_isSharedCheck_2257_; 
lean_dec(v_a_2235_);
lean_dec_ref(v___x_2232_);
lean_del_object(v___x_2214_);
lean_dec(v_fst_2212_);
v_a_2250_ = lean_ctor_get(v___x_2240_, 0);
v_isSharedCheck_2257_ = !lean_is_exclusive(v___x_2240_);
if (v_isSharedCheck_2257_ == 0)
{
v___x_2252_ = v___x_2240_;
v_isShared_2253_ = v_isSharedCheck_2257_;
goto v_resetjp_2251_;
}
else
{
lean_inc(v_a_2250_);
lean_dec(v___x_2240_);
v___x_2252_ = lean_box(0);
v_isShared_2253_ = v_isSharedCheck_2257_;
goto v_resetjp_2251_;
}
v_resetjp_2251_:
{
lean_object* v___x_2255_; 
if (v_isShared_2253_ == 0)
{
v___x_2255_ = v___x_2252_;
goto v_reusejp_2254_;
}
else
{
lean_object* v_reuseFailAlloc_2256_; 
v_reuseFailAlloc_2256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2256_, 0, v_a_2250_);
v___x_2255_ = v_reuseFailAlloc_2256_;
goto v_reusejp_2254_;
}
v_reusejp_2254_:
{
return v___x_2255_;
}
}
}
}
else
{
lean_object* v_a_2258_; lean_object* v___x_2260_; uint8_t v_isShared_2261_; uint8_t v_isSharedCheck_2265_; 
lean_dec_ref(v___x_2232_);
lean_dec(v___x_2228_);
lean_del_object(v___x_2214_);
lean_dec(v_fst_2212_);
v_a_2258_ = lean_ctor_get(v___x_2234_, 0);
v_isSharedCheck_2265_ = !lean_is_exclusive(v___x_2234_);
if (v_isSharedCheck_2265_ == 0)
{
v___x_2260_ = v___x_2234_;
v_isShared_2261_ = v_isSharedCheck_2265_;
goto v_resetjp_2259_;
}
else
{
lean_inc(v_a_2258_);
lean_dec(v___x_2234_);
v___x_2260_ = lean_box(0);
v_isShared_2261_ = v_isSharedCheck_2265_;
goto v_resetjp_2259_;
}
v_resetjp_2259_:
{
lean_object* v___x_2263_; 
if (v_isShared_2261_ == 0)
{
v___x_2263_ = v___x_2260_;
goto v_reusejp_2262_;
}
else
{
lean_object* v_reuseFailAlloc_2264_; 
v_reuseFailAlloc_2264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2264_, 0, v_a_2258_);
v___x_2263_ = v_reuseFailAlloc_2264_;
goto v_reusejp_2262_;
}
v_reusejp_2262_:
{
return v___x_2263_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__6___redArg___boxed(lean_object* v_as_2272_, lean_object* v_sz_2273_, lean_object* v_i_2274_, lean_object* v_b_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_){
_start:
{
size_t v_sz_boxed_2283_; size_t v_i_boxed_2284_; lean_object* v_res_2285_; 
v_sz_boxed_2283_ = lean_unbox_usize(v_sz_2273_);
lean_dec(v_sz_2273_);
v_i_boxed_2284_ = lean_unbox_usize(v_i_2274_);
lean_dec(v_i_2274_);
v_res_2285_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__6___redArg(v_as_2272_, v_sz_boxed_2283_, v_i_boxed_2284_, v_b_2275_, v___y_2276_, v___y_2277_, v___y_2278_, v___y_2279_, v___y_2280_, v___y_2281_);
lean_dec(v___y_2281_);
lean_dec_ref(v___y_2280_);
lean_dec(v___y_2279_);
lean_dec_ref(v___y_2278_);
lean_dec(v___y_2277_);
lean_dec_ref(v___y_2276_);
lean_dec_ref(v_as_2272_);
return v_res_2285_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__2___redArg(size_t v_sz_2286_, size_t v_i_2287_, lean_object* v_bs_2288_, lean_object* v___y_2289_){
_start:
{
uint8_t v___x_2291_; 
v___x_2291_ = lean_usize_dec_lt(v_i_2287_, v_sz_2286_);
if (v___x_2291_ == 0)
{
lean_object* v___x_2292_; 
v___x_2292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2292_, 0, v_bs_2288_);
return v___x_2292_;
}
else
{
lean_object* v_sortInfo_2293_; lean_object* v_v_2294_; lean_object* v___x_2295_; lean_object* v_bs_x27_2296_; lean_object* v___x_2297_; size_t v___x_2298_; size_t v___x_2299_; lean_object* v___x_2300_; 
v_sortInfo_2293_ = lean_ctor_get(v___y_2289_, 1);
v_v_2294_ = lean_array_uget(v_bs_2288_, v_i_2287_);
v___x_2295_ = lean_unsigned_to_nat(0u);
v_bs_x27_2296_ = lean_array_uset(v_bs_2288_, v_i_2287_, v___x_2295_);
v___x_2297_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1(v_sortInfo_2293_, v_v_2294_);
lean_dec(v_v_2294_);
v___x_2298_ = ((size_t)1ULL);
v___x_2299_ = lean_usize_add(v_i_2287_, v___x_2298_);
v___x_2300_ = lean_array_uset(v_bs_x27_2296_, v_i_2287_, v___x_2297_);
v_i_2287_ = v___x_2299_;
v_bs_2288_ = v___x_2300_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__2___redArg___boxed(lean_object* v_sz_2302_, lean_object* v_i_2303_, lean_object* v_bs_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_){
_start:
{
size_t v_sz_boxed_2307_; size_t v_i_boxed_2308_; lean_object* v_res_2309_; 
v_sz_boxed_2307_ = lean_unbox_usize(v_sz_2302_);
lean_dec(v_sz_2302_);
v_i_boxed_2308_ = lean_unbox_usize(v_i_2303_);
lean_dec(v_i_2303_);
v_res_2309_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__2___redArg(v_sz_boxed_2307_, v_i_boxed_2308_, v_bs_2304_, v___y_2305_);
lean_dec_ref(v___y_2305_);
return v_res_2309_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__3(void){
_start:
{
lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; 
v___x_2313_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__2));
v___x_2314_ = lean_unsigned_to_nat(4u);
v___x_2315_ = lean_unsigned_to_nat(191u);
v___x_2316_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__1));
v___x_2317_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__0));
v___x_2318_ = l_mkPanicMessageWithDecl(v___x_2317_, v___x_2316_, v___x_2315_, v___x_2314_, v___x_2313_);
return v___x_2318_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2(lean_object* v___x_2323_, lean_object* v_boundSorts_2324_, lean_object* v_value_2325_, lean_object* v_name_2326_, lean_object* v_source_2327_, lean_object* v_xs_2328_, lean_object* v_body_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_){
_start:
{
lean_object* v___x_2339_; uint8_t v___x_2340_; 
v___x_2339_ = lean_array_get_size(v_xs_2328_);
v___x_2340_ = lean_nat_dec_eq(v___x_2339_, v___x_2323_);
if (v___x_2340_ == 0)
{
lean_object* v___x_2341_; lean_object* v___x_2342_; 
lean_dec_ref(v_body_2329_);
lean_dec_ref(v_xs_2328_);
lean_dec(v_source_2327_);
lean_dec(v_name_2326_);
lean_dec_ref(v_value_2325_);
lean_dec_ref(v_boundSorts_2324_);
lean_dec(v___x_2323_);
v___x_2341_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__3, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__3_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__3);
v___x_2342_ = l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__1(v___x_2341_, v___y_2330_, v___y_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_);
return v___x_2342_;
}
else
{
size_t v_sz_2343_; size_t v___x_2344_; lean_object* v___x_2345_; 
v_sz_2343_ = lean_array_size(v_boundSorts_2324_);
v___x_2344_ = ((size_t)0ULL);
lean_inc_ref(v_boundSorts_2324_);
v___x_2345_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__2___redArg(v_sz_2343_, v___x_2344_, v_boundSorts_2324_, v___y_2330_);
if (lean_obj_tag(v___x_2345_) == 0)
{
lean_object* v_a_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___f_2353_; lean_object* v___x_2354_; size_t v_sz_2355_; lean_object* v___x_2356_; 
v_a_2346_ = lean_ctor_get(v___x_2345_, 0);
lean_inc_n(v_a_2346_, 2);
lean_dec_ref_known(v___x_2345_, 1);
v___x_2347_ = lean_unsigned_to_nat(0u);
v___x_2348_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___closed__4));
v___x_2349_ = lean_array_get_size(v_a_2346_);
v___x_2350_ = l_Array_toSubarray___redArg(v_a_2346_, v___x_2347_, v___x_2349_);
v___x_2351_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___boxed__const__1));
v___x_2352_ = lean_box(v___x_2340_);
lean_inc_ref(v_xs_2328_);
lean_inc_ref(v___x_2350_);
v___f_2353_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__1___boxed), 23, 13);
lean_closure_set(v___f_2353_, 0, v___x_2347_);
lean_closure_set(v___f_2353_, 1, v_boundSorts_2324_);
lean_closure_set(v___f_2353_, 2, v___x_2323_);
lean_closure_set(v___f_2353_, 3, v___x_2350_);
lean_closure_set(v___f_2353_, 4, v___x_2351_);
lean_closure_set(v___f_2353_, 5, v_body_2329_);
lean_closure_set(v___f_2353_, 6, v_xs_2328_);
lean_closure_set(v___f_2353_, 7, v_value_2325_);
lean_closure_set(v___f_2353_, 8, v___x_2352_);
lean_closure_set(v___f_2353_, 9, v_name_2326_);
lean_closure_set(v___f_2353_, 10, v_source_2327_);
lean_closure_set(v___f_2353_, 11, v_a_2346_);
lean_closure_set(v___f_2353_, 12, v___x_2348_);
v___x_2354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2354_, 0, v___x_2348_);
lean_ctor_set(v___x_2354_, 1, v___x_2350_);
v_sz_2355_ = lean_array_size(v_xs_2328_);
v___x_2356_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__6___redArg(v_xs_2328_, v_sz_2355_, v___x_2344_, v___x_2354_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_);
lean_dec_ref(v_xs_2328_);
if (lean_obj_tag(v___x_2356_) == 0)
{
lean_object* v_a_2357_; lean_object* v_fst_2358_; uint8_t v___x_2359_; lean_object* v___x_2360_; 
v_a_2357_ = lean_ctor_get(v___x_2356_, 0);
lean_inc(v_a_2357_);
lean_dec_ref_known(v___x_2356_, 1);
v_fst_2358_ = lean_ctor_get(v_a_2357_, 0);
lean_inc(v_fst_2358_);
lean_dec(v_a_2357_);
v___x_2359_ = 0;
v___x_2360_ = l_Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5(v_fst_2358_, v___f_2353_, v___x_2359_, v___y_2330_, v___y_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_);
return v___x_2360_;
}
else
{
lean_object* v_a_2361_; lean_object* v___x_2363_; uint8_t v_isShared_2364_; uint8_t v_isSharedCheck_2368_; 
lean_dec_ref(v___f_2353_);
v_a_2361_ = lean_ctor_get(v___x_2356_, 0);
v_isSharedCheck_2368_ = !lean_is_exclusive(v___x_2356_);
if (v_isSharedCheck_2368_ == 0)
{
v___x_2363_ = v___x_2356_;
v_isShared_2364_ = v_isSharedCheck_2368_;
goto v_resetjp_2362_;
}
else
{
lean_inc(v_a_2361_);
lean_dec(v___x_2356_);
v___x_2363_ = lean_box(0);
v_isShared_2364_ = v_isSharedCheck_2368_;
goto v_resetjp_2362_;
}
v_resetjp_2362_:
{
lean_object* v___x_2366_; 
if (v_isShared_2364_ == 0)
{
v___x_2366_ = v___x_2363_;
goto v_reusejp_2365_;
}
else
{
lean_object* v_reuseFailAlloc_2367_; 
v_reuseFailAlloc_2367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2367_, 0, v_a_2361_);
v___x_2366_ = v_reuseFailAlloc_2367_;
goto v_reusejp_2365_;
}
v_reusejp_2365_:
{
return v___x_2366_;
}
}
}
}
else
{
lean_object* v_a_2369_; lean_object* v___x_2371_; uint8_t v_isShared_2372_; uint8_t v_isSharedCheck_2376_; 
lean_dec_ref(v_body_2329_);
lean_dec_ref(v_xs_2328_);
lean_dec(v_source_2327_);
lean_dec(v_name_2326_);
lean_dec_ref(v_value_2325_);
lean_dec_ref(v_boundSorts_2324_);
lean_dec(v___x_2323_);
v_a_2369_ = lean_ctor_get(v___x_2345_, 0);
v_isSharedCheck_2376_ = !lean_is_exclusive(v___x_2345_);
if (v_isSharedCheck_2376_ == 0)
{
v___x_2371_ = v___x_2345_;
v_isShared_2372_ = v_isSharedCheck_2376_;
goto v_resetjp_2370_;
}
else
{
lean_inc(v_a_2369_);
lean_dec(v___x_2345_);
v___x_2371_ = lean_box(0);
v_isShared_2372_ = v_isSharedCheck_2376_;
goto v_resetjp_2370_;
}
v_resetjp_2370_:
{
lean_object* v___x_2374_; 
if (v_isShared_2372_ == 0)
{
v___x_2374_ = v___x_2371_;
goto v_reusejp_2373_;
}
else
{
lean_object* v_reuseFailAlloc_2375_; 
v_reuseFailAlloc_2375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2375_, 0, v_a_2369_);
v___x_2374_ = v_reuseFailAlloc_2375_;
goto v_reusejp_2373_;
}
v_reusejp_2373_:
{
return v___x_2374_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___boxed(lean_object* v___x_2377_, lean_object* v_boundSorts_2378_, lean_object* v_value_2379_, lean_object* v_name_2380_, lean_object* v_source_2381_, lean_object* v_xs_2382_, lean_object* v_body_2383_, lean_object* v___y_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_, lean_object* v___y_2387_, lean_object* v___y_2388_, lean_object* v___y_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_){
_start:
{
lean_object* v_res_2393_; 
v_res_2393_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2(v___x_2377_, v_boundSorts_2378_, v_value_2379_, v_name_2380_, v_source_2381_, v_xs_2382_, v_body_2383_, v___y_2384_, v___y_2385_, v___y_2386_, v___y_2387_, v___y_2388_, v___y_2389_, v___y_2390_, v___y_2391_);
lean_dec(v___y_2391_);
lean_dec_ref(v___y_2390_);
lean_dec(v___y_2389_);
lean_dec_ref(v___y_2388_);
lean_dec(v___y_2387_);
lean_dec_ref(v___y_2386_);
lean_dec(v___y_2385_);
lean_dec_ref(v___y_2384_);
return v_res_2393_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified(lean_object* v_hyp_2394_, lean_object* v_a_2395_, lean_object* v_a_2396_, lean_object* v_a_2397_, lean_object* v_a_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_){
_start:
{
lean_object* v_hyp_2404_; lean_object* v_boundSorts_2405_; lean_object* v_name_2406_; lean_object* v_type_2407_; lean_object* v_value_2408_; lean_object* v_source_2409_; lean_object* v___x_2410_; lean_object* v___f_2411_; lean_object* v___x_2412_; uint8_t v___x_2413_; lean_object* v___x_2414_; 
v_hyp_2404_ = lean_ctor_get(v_hyp_2394_, 0);
lean_inc_ref(v_hyp_2404_);
v_boundSorts_2405_ = lean_ctor_get(v_hyp_2394_, 1);
lean_inc_ref(v_boundSorts_2405_);
lean_dec_ref(v_hyp_2394_);
v_name_2406_ = lean_ctor_get(v_hyp_2404_, 0);
lean_inc(v_name_2406_);
v_type_2407_ = lean_ctor_get(v_hyp_2404_, 1);
lean_inc_ref(v_type_2407_);
v_value_2408_ = lean_ctor_get(v_hyp_2404_, 2);
lean_inc_ref(v_value_2408_);
v_source_2409_ = lean_ctor_get(v_hyp_2404_, 3);
lean_inc(v_source_2409_);
lean_dec_ref(v_hyp_2404_);
v___x_2410_ = lean_array_get_size(v_boundSorts_2405_);
v___f_2411_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___boxed), 16, 5);
lean_closure_set(v___f_2411_, 0, v___x_2410_);
lean_closure_set(v___f_2411_, 1, v_boundSorts_2405_);
lean_closure_set(v___f_2411_, 2, v_value_2408_);
lean_closure_set(v___f_2411_, 3, v_name_2406_);
lean_closure_set(v___f_2411_, 4, v_source_2409_);
v___x_2412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2412_, 0, v___x_2410_);
v___x_2413_ = 0;
v___x_2414_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__7___redArg(v_type_2407_, v___x_2412_, v___f_2411_, v___x_2413_, v___x_2413_, v_a_2395_, v_a_2396_, v_a_2397_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_, v_a_2402_);
return v___x_2414_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___boxed(lean_object* v_hyp_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_, lean_object* v_a_2419_, lean_object* v_a_2420_, lean_object* v_a_2421_, lean_object* v_a_2422_, lean_object* v_a_2423_, lean_object* v_a_2424_){
_start:
{
lean_object* v_res_2425_; 
v_res_2425_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified(v_hyp_2415_, v_a_2416_, v_a_2417_, v_a_2418_, v_a_2419_, v_a_2420_, v_a_2421_, v_a_2422_, v_a_2423_);
lean_dec(v_a_2423_);
lean_dec_ref(v_a_2422_);
lean_dec(v_a_2421_);
lean_dec_ref(v_a_2420_);
lean_dec(v_a_2419_);
lean_dec_ref(v_a_2418_);
lean_dec(v_a_2417_);
lean_dec_ref(v_a_2416_);
return v_res_2425_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0(lean_object* v_00_u03b2_2426_, lean_object* v_m_2427_, lean_object* v_a_2428_, lean_object* v_b_2429_){
_start:
{
lean_object* v___x_2430_; 
v___x_2430_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0___redArg(v_m_2427_, v_a_2428_, v_b_2429_);
return v___x_2430_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__2(size_t v_sz_2431_, size_t v_i_2432_, lean_object* v_bs_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_, lean_object* v___y_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_, lean_object* v___y_2439_, lean_object* v___y_2440_, lean_object* v___y_2441_){
_start:
{
lean_object* v___x_2443_; 
v___x_2443_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__2___redArg(v_sz_2431_, v_i_2432_, v_bs_2433_, v___y_2434_);
return v___x_2443_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__2___boxed(lean_object* v_sz_2444_, lean_object* v_i_2445_, lean_object* v_bs_2446_, lean_object* v___y_2447_, lean_object* v___y_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_){
_start:
{
size_t v_sz_boxed_2456_; size_t v_i_boxed_2457_; lean_object* v_res_2458_; 
v_sz_boxed_2456_ = lean_unbox_usize(v_sz_2444_);
lean_dec(v_sz_2444_);
v_i_boxed_2457_ = lean_unbox_usize(v_i_2445_);
lean_dec(v_i_2445_);
v_res_2458_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__2(v_sz_boxed_2456_, v_i_boxed_2457_, v_bs_2446_, v___y_2447_, v___y_2448_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_, v___y_2454_);
lean_dec(v___y_2454_);
lean_dec_ref(v___y_2453_);
lean_dec(v___y_2452_);
lean_dec_ref(v___y_2451_);
lean_dec(v___y_2450_);
lean_dec_ref(v___y_2449_);
lean_dec(v___y_2448_);
lean_dec_ref(v___y_2447_);
return v_res_2458_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3(lean_object* v_as_2459_, size_t v_sz_2460_, size_t v_i_2461_, lean_object* v_b_2462_, lean_object* v___y_2463_, lean_object* v___y_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_){
_start:
{
lean_object* v___x_2472_; 
v___x_2472_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___redArg(v_as_2459_, v_sz_2460_, v_i_2461_, v_b_2462_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_, v___y_2470_);
return v___x_2472_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3___boxed(lean_object* v_as_2473_, lean_object* v_sz_2474_, lean_object* v_i_2475_, lean_object* v_b_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_, lean_object* v___y_2482_, lean_object* v___y_2483_, lean_object* v___y_2484_, lean_object* v___y_2485_){
_start:
{
size_t v_sz_boxed_2486_; size_t v_i_boxed_2487_; lean_object* v_res_2488_; 
v_sz_boxed_2486_ = lean_unbox_usize(v_sz_2474_);
lean_dec(v_sz_2474_);
v_i_boxed_2487_ = lean_unbox_usize(v_i_2475_);
lean_dec(v_i_2475_);
v_res_2488_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__3(v_as_2473_, v_sz_boxed_2486_, v_i_boxed_2487_, v_b_2476_, v___y_2477_, v___y_2478_, v___y_2479_, v___y_2480_, v___y_2481_, v___y_2482_, v___y_2483_, v___y_2484_);
lean_dec(v___y_2484_);
lean_dec_ref(v___y_2483_);
lean_dec(v___y_2482_);
lean_dec_ref(v___y_2481_);
lean_dec(v___y_2480_);
lean_dec_ref(v___y_2479_);
lean_dec(v___y_2478_);
lean_dec_ref(v___y_2477_);
lean_dec_ref(v_as_2473_);
return v_res_2488_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__4(lean_object* v_as_2489_, lean_object* v_bs_2490_, lean_object* v_i_2491_, lean_object* v_cs_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_){
_start:
{
lean_object* v___x_2502_; 
v___x_2502_ = l_Array_zipWithMAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__4___redArg(v_as_2489_, v_bs_2490_, v_i_2491_, v_cs_2492_, v___y_2495_, v___y_2496_, v___y_2497_, v___y_2498_, v___y_2499_, v___y_2500_);
return v___x_2502_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__4___boxed(lean_object* v_as_2503_, lean_object* v_bs_2504_, lean_object* v_i_2505_, lean_object* v_cs_2506_, lean_object* v___y_2507_, lean_object* v___y_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_){
_start:
{
lean_object* v_res_2516_; 
v_res_2516_ = l_Array_zipWithMAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__4(v_as_2503_, v_bs_2504_, v_i_2505_, v_cs_2506_, v___y_2507_, v___y_2508_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_);
lean_dec(v___y_2514_);
lean_dec_ref(v___y_2513_);
lean_dec(v___y_2512_);
lean_dec_ref(v___y_2511_);
lean_dec(v___y_2510_);
lean_dec_ref(v___y_2509_);
lean_dec(v___y_2508_);
lean_dec_ref(v___y_2507_);
lean_dec_ref(v_bs_2504_);
lean_dec_ref(v_as_2503_);
return v_res_2516_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__6(lean_object* v_as_2517_, size_t v_sz_2518_, size_t v_i_2519_, lean_object* v_b_2520_, lean_object* v___y_2521_, lean_object* v___y_2522_, lean_object* v___y_2523_, lean_object* v___y_2524_, lean_object* v___y_2525_, lean_object* v___y_2526_, lean_object* v___y_2527_, lean_object* v___y_2528_){
_start:
{
lean_object* v___x_2530_; 
v___x_2530_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__6___redArg(v_as_2517_, v_sz_2518_, v_i_2519_, v_b_2520_, v___y_2523_, v___y_2524_, v___y_2525_, v___y_2526_, v___y_2527_, v___y_2528_);
return v___x_2530_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__6___boxed(lean_object* v_as_2531_, lean_object* v_sz_2532_, lean_object* v_i_2533_, lean_object* v_b_2534_, lean_object* v___y_2535_, lean_object* v___y_2536_, lean_object* v___y_2537_, lean_object* v___y_2538_, lean_object* v___y_2539_, lean_object* v___y_2540_, lean_object* v___y_2541_, lean_object* v___y_2542_, lean_object* v___y_2543_){
_start:
{
size_t v_sz_boxed_2544_; size_t v_i_boxed_2545_; lean_object* v_res_2546_; 
v_sz_boxed_2544_ = lean_unbox_usize(v_sz_2532_);
lean_dec(v_sz_2532_);
v_i_boxed_2545_ = lean_unbox_usize(v_i_2533_);
lean_dec(v_i_2533_);
v_res_2546_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__6(v_as_2531_, v_sz_boxed_2544_, v_i_boxed_2545_, v_b_2534_, v___y_2535_, v___y_2536_, v___y_2537_, v___y_2538_, v___y_2539_, v___y_2540_, v___y_2541_, v___y_2542_);
lean_dec(v___y_2542_);
lean_dec_ref(v___y_2541_);
lean_dec(v___y_2540_);
lean_dec_ref(v___y_2539_);
lean_dec(v___y_2538_);
lean_dec_ref(v___y_2537_);
lean_dec(v___y_2536_);
lean_dec_ref(v___y_2535_);
lean_dec_ref(v_as_2531_);
return v_res_2546_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__0(lean_object* v_00_u03b2_2547_, lean_object* v_a_2548_, lean_object* v_x_2549_){
_start:
{
uint8_t v___x_2550_; 
v___x_2550_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__0___redArg(v_a_2548_, v_x_2549_);
return v___x_2550_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2551_, lean_object* v_a_2552_, lean_object* v_x_2553_){
_start:
{
uint8_t v_res_2554_; lean_object* v_r_2555_; 
v_res_2554_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__0(v_00_u03b2_2551_, v_a_2552_, v_x_2553_);
lean_dec(v_x_2553_);
lean_dec_ref(v_a_2552_);
v_r_2555_ = lean_box(v_res_2554_);
return v_r_2555_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__1(lean_object* v_00_u03b2_2556_, lean_object* v_data_2557_){
_start:
{
lean_object* v___x_2558_; 
v___x_2558_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__1___redArg(v_data_2557_);
return v___x_2558_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__2(lean_object* v_00_u03b2_2559_, lean_object* v_a_2560_, lean_object* v_b_2561_, lean_object* v_x_2562_){
_start:
{
lean_object* v___x_2563_; 
v___x_2563_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__2___redArg(v_a_2560_, v_b_2561_, v_x_2562_);
return v___x_2563_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_2564_, lean_object* v_i_2565_, lean_object* v_source_2566_, lean_object* v_target_2567_){
_start:
{
lean_object* v___x_2568_; 
v___x_2568_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__1_spec__4___redArg(v_i_2565_, v_source_2566_, v_target_2567_);
return v___x_2568_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__1_spec__4_spec__10(lean_object* v_00_u03b2_2569_, lean_object* v_x_2570_, lean_object* v_x_2571_){
_start:
{
lean_object* v___x_2572_; 
v___x_2572_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0_spec__1_spec__4_spec__10___redArg(v_x_2570_, v_x_2571_);
return v___x_2572_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16_spec__17(lean_object* v_00_u03b1_2573_, lean_object* v_name_2574_, uint8_t v_bi_2575_, lean_object* v_type_2576_, lean_object* v_k_2577_, uint8_t v_kind_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_, lean_object* v___y_2581_, lean_object* v___y_2582_, lean_object* v___y_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_, lean_object* v___y_2586_){
_start:
{
lean_object* v___x_2588_; 
v___x_2588_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16_spec__17___redArg(v_name_2574_, v_bi_2575_, v_type_2576_, v_k_2577_, v_kind_2578_, v___y_2579_, v___y_2580_, v___y_2581_, v___y_2582_, v___y_2583_, v___y_2584_, v___y_2585_, v___y_2586_);
return v___x_2588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16_spec__17___boxed(lean_object* v_00_u03b1_2589_, lean_object* v_name_2590_, lean_object* v_bi_2591_, lean_object* v_type_2592_, lean_object* v_k_2593_, lean_object* v_kind_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_){
_start:
{
uint8_t v_bi_boxed_2604_; uint8_t v_kind_boxed_2605_; lean_object* v_res_2606_; 
v_bi_boxed_2604_ = lean_unbox(v_bi_2591_);
v_kind_boxed_2605_ = lean_unbox(v_kind_2594_);
v_res_2606_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__5_spec__9_spec__13_spec__16_spec__17(v_00_u03b1_2589_, v_name_2590_, v_bi_boxed_2604_, v_type_2592_, v_k_2593_, v_kind_boxed_2605_, v___y_2595_, v___y_2596_, v___y_2597_, v___y_2598_, v___y_2599_, v___y_2600_, v___y_2601_, v___y_2602_);
lean_dec(v___y_2602_);
lean_dec_ref(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec(v___y_2598_);
lean_dec_ref(v___y_2597_);
lean_dec(v___y_2596_);
lean_dec_ref(v___y_2595_);
return v_res_2606_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2_spec__2(lean_object* v_msgData_2607_, lean_object* v___y_2608_, lean_object* v___y_2609_, lean_object* v___y_2610_, lean_object* v___y_2611_){
_start:
{
lean_object* v___x_2613_; lean_object* v_env_2614_; uint8_t v___x_2615_; lean_object* v_env_2616_; lean_object* v___x_2617_; lean_object* v_toCold_2618_; lean_object* v_mctx_2619_; lean_object* v_lctx_2620_; lean_object* v_options_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; 
v___x_2613_ = lean_st_ref_get(v___y_2611_);
v_env_2614_ = lean_ctor_get(v___x_2613_, 0);
lean_inc_ref(v_env_2614_);
lean_dec(v___x_2613_);
v___x_2615_ = 0;
v_env_2616_ = l_Lean_Environment_setRecordingDeps(v_env_2614_, v___x_2615_);
v___x_2617_ = lean_st_ref_get(v___y_2609_);
v_toCold_2618_ = lean_ctor_get(v___y_2610_, 0);
v_mctx_2619_ = lean_ctor_get(v___x_2617_, 0);
lean_inc_ref(v_mctx_2619_);
lean_dec(v___x_2617_);
v_lctx_2620_ = lean_ctor_get(v___y_2608_, 2);
v_options_2621_ = lean_ctor_get(v_toCold_2618_, 2);
lean_inc_ref(v_options_2621_);
lean_inc_ref(v_lctx_2620_);
v___x_2622_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2622_, 0, v_env_2616_);
lean_ctor_set(v___x_2622_, 1, v_mctx_2619_);
lean_ctor_set(v___x_2622_, 2, v_lctx_2620_);
lean_ctor_set(v___x_2622_, 3, v_options_2621_);
v___x_2623_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2623_, 0, v___x_2622_);
lean_ctor_set(v___x_2623_, 1, v_msgData_2607_);
v___x_2624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2624_, 0, v___x_2623_);
return v___x_2624_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2_spec__2___boxed(lean_object* v_msgData_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_){
_start:
{
lean_object* v_res_2631_; 
v_res_2631_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2_spec__2(v_msgData_2625_, v___y_2626_, v___y_2627_, v___y_2628_, v___y_2629_);
lean_dec(v___y_2629_);
lean_dec_ref(v___y_2628_);
lean_dec(v___y_2627_);
lean_dec_ref(v___y_2626_);
return v_res_2631_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2___redArg(lean_object* v_msg_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_){
_start:
{
lean_object* v_ref_2638_; lean_object* v___x_2639_; lean_object* v_a_2640_; lean_object* v___x_2642_; uint8_t v_isShared_2643_; uint8_t v_isSharedCheck_2648_; 
v_ref_2638_ = lean_ctor_get(v___y_2635_, 2);
v___x_2639_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2_spec__2(v_msg_2632_, v___y_2633_, v___y_2634_, v___y_2635_, v___y_2636_);
v_a_2640_ = lean_ctor_get(v___x_2639_, 0);
v_isSharedCheck_2648_ = !lean_is_exclusive(v___x_2639_);
if (v_isSharedCheck_2648_ == 0)
{
v___x_2642_ = v___x_2639_;
v_isShared_2643_ = v_isSharedCheck_2648_;
goto v_resetjp_2641_;
}
else
{
lean_inc(v_a_2640_);
lean_dec(v___x_2639_);
v___x_2642_ = lean_box(0);
v_isShared_2643_ = v_isSharedCheck_2648_;
goto v_resetjp_2641_;
}
v_resetjp_2641_:
{
lean_object* v___x_2644_; lean_object* v___x_2646_; 
lean_inc(v_ref_2638_);
v___x_2644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2644_, 0, v_ref_2638_);
lean_ctor_set(v___x_2644_, 1, v_a_2640_);
if (v_isShared_2643_ == 0)
{
lean_ctor_set_tag(v___x_2642_, 1);
lean_ctor_set(v___x_2642_, 0, v___x_2644_);
v___x_2646_ = v___x_2642_;
goto v_reusejp_2645_;
}
else
{
lean_object* v_reuseFailAlloc_2647_; 
v_reuseFailAlloc_2647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2647_, 0, v___x_2644_);
v___x_2646_ = v_reuseFailAlloc_2647_;
goto v_reusejp_2645_;
}
v_reusejp_2645_:
{
return v___x_2646_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2___redArg___boxed(lean_object* v_msg_2649_, lean_object* v___y_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_){
_start:
{
lean_object* v_res_2655_; 
v_res_2655_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2___redArg(v_msg_2649_, v___y_2650_, v___y_2651_, v___y_2652_, v___y_2653_);
lean_dec(v___y_2653_);
lean_dec_ref(v___y_2652_);
lean_dec(v___y_2651_);
lean_dec_ref(v___y_2650_);
return v_res_2655_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__0(lean_object* v_sortInfos_2656_, size_t v_sz_2657_, size_t v_i_2658_, lean_object* v_bs_2659_){
_start:
{
uint8_t v___x_2660_; 
v___x_2660_ = lean_usize_dec_lt(v_i_2658_, v_sz_2657_);
if (v___x_2660_ == 0)
{
return v_bs_2659_;
}
else
{
lean_object* v_v_2661_; lean_object* v___x_2662_; lean_object* v_toSortInfo_2663_; lean_object* v_level_2664_; lean_object* v___x_2665_; lean_object* v_bs_x27_2666_; size_t v___x_2667_; size_t v___x_2668_; lean_object* v___x_2669_; 
v_v_2661_ = lean_array_uget_borrowed(v_bs_2659_, v_i_2658_);
v___x_2662_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1(v_sortInfos_2656_, v_v_2661_);
v_toSortInfo_2663_ = lean_ctor_get(v___x_2662_, 0);
lean_inc_ref(v_toSortInfo_2663_);
lean_dec_ref(v___x_2662_);
v_level_2664_ = lean_ctor_get(v_toSortInfo_2663_, 1);
lean_inc(v_level_2664_);
lean_dec_ref(v_toSortInfo_2663_);
v___x_2665_ = lean_unsigned_to_nat(0u);
v_bs_x27_2666_ = lean_array_uset(v_bs_2659_, v_i_2658_, v___x_2665_);
v___x_2667_ = ((size_t)1ULL);
v___x_2668_ = lean_usize_add(v_i_2658_, v___x_2667_);
v___x_2669_ = lean_array_uset(v_bs_x27_2666_, v_i_2658_, v_level_2664_);
v_i_2658_ = v___x_2668_;
v_bs_2659_ = v___x_2669_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__0___boxed(lean_object* v_sortInfos_2671_, lean_object* v_sz_2672_, lean_object* v_i_2673_, lean_object* v_bs_2674_){
_start:
{
size_t v_sz_boxed_2675_; size_t v_i_boxed_2676_; lean_object* v_res_2677_; 
v_sz_boxed_2675_ = lean_unbox_usize(v_sz_2672_);
lean_dec(v_sz_2672_);
v_i_boxed_2676_ = lean_unbox_usize(v_i_2673_);
lean_dec(v_i_2673_);
v_res_2677_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__0(v_sortInfos_2671_, v_sz_boxed_2675_, v_i_boxed_2676_, v_bs_2674_);
lean_dec_ref(v_sortInfos_2671_);
return v_res_2677_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__1___redArg(lean_object* v_sortInfos_2678_, lean_object* v_as_2679_, size_t v_sz_2680_, size_t v_i_2681_, lean_object* v_b_2682_){
_start:
{
uint8_t v___x_2684_; 
v___x_2684_ = lean_usize_dec_lt(v_i_2681_, v_sz_2680_);
if (v___x_2684_ == 0)
{
lean_object* v___x_2685_; 
v___x_2685_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2685_, 0, v_b_2682_);
return v___x_2685_;
}
else
{
lean_object* v_fst_2686_; lean_object* v_snd_2687_; lean_object* v___x_2689_; uint8_t v_isShared_2690_; uint8_t v_isSharedCheck_2710_; 
v_fst_2686_ = lean_ctor_get(v_b_2682_, 0);
v_snd_2687_ = lean_ctor_get(v_b_2682_, 1);
v_isSharedCheck_2710_ = !lean_is_exclusive(v_b_2682_);
if (v_isSharedCheck_2710_ == 0)
{
v___x_2689_ = v_b_2682_;
v_isShared_2690_ = v_isSharedCheck_2710_;
goto v_resetjp_2688_;
}
else
{
lean_inc(v_snd_2687_);
lean_inc(v_fst_2686_);
lean_dec(v_b_2682_);
v___x_2689_ = lean_box(0);
v_isShared_2690_ = v_isSharedCheck_2710_;
goto v_resetjp_2688_;
}
v_resetjp_2688_:
{
lean_object* v_a_2691_; lean_object* v___x_2692_; lean_object* v_toSortInfo_2693_; lean_object* v_width_2694_; lean_object* v_elemList_2695_; lean_object* v_type_2696_; lean_object* v_elements_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2705_; 
v_a_2691_ = lean_array_uget_borrowed(v_as_2679_, v_i_2681_);
v___x_2692_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateCtx_encode_x3f_spec__1(v_sortInfos_2678_, v_a_2691_);
v_toSortInfo_2693_ = lean_ctor_get(v___x_2692_, 0);
lean_inc_ref(v_toSortInfo_2693_);
v_width_2694_ = lean_ctor_get(v___x_2692_, 1);
lean_inc(v_width_2694_);
v_elemList_2695_ = lean_ctor_get(v___x_2692_, 4);
lean_inc_ref_n(v_elemList_2695_, 2);
lean_dec_ref(v___x_2692_);
v_type_2696_ = lean_ctor_get(v_toSortInfo_2693_, 0);
lean_inc_ref_n(v_type_2696_, 2);
v_elements_2697_ = lean_ctor_get(v_toSortInfo_2693_, 2);
lean_inc_ref(v_elements_2697_);
lean_dec_ref(v_toSortInfo_2693_);
v___x_2698_ = l_Lean_mkNatLit(v_width_2694_);
v___x_2699_ = l_Lean_instInhabitedExpr;
v___x_2700_ = lean_unsigned_to_nat(0u);
v___x_2701_ = lean_array_get(v___x_2699_, v_elements_2697_, v___x_2700_);
lean_dec_ref(v_elements_2697_);
lean_inc(v___x_2701_);
lean_inc_ref(v___x_2698_);
v___x_2702_ = l_Lean_mkApp4(v_fst_2686_, v_type_2696_, v___x_2698_, v_elemList_2695_, v___x_2701_);
v___x_2703_ = l_Lean_mkApp4(v_snd_2687_, v_type_2696_, v___x_2698_, v_elemList_2695_, v___x_2701_);
if (v_isShared_2690_ == 0)
{
lean_ctor_set(v___x_2689_, 1, v___x_2703_);
lean_ctor_set(v___x_2689_, 0, v___x_2702_);
v___x_2705_ = v___x_2689_;
goto v_reusejp_2704_;
}
else
{
lean_object* v_reuseFailAlloc_2709_; 
v_reuseFailAlloc_2709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2709_, 0, v___x_2702_);
lean_ctor_set(v_reuseFailAlloc_2709_, 1, v___x_2703_);
v___x_2705_ = v_reuseFailAlloc_2709_;
goto v_reusejp_2704_;
}
v_reusejp_2704_:
{
size_t v___x_2706_; size_t v___x_2707_; 
v___x_2706_ = ((size_t)1ULL);
v___x_2707_ = lean_usize_add(v_i_2681_, v___x_2706_);
v_i_2681_ = v___x_2707_;
v_b_2682_ = v___x_2705_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__1___redArg___boxed(lean_object* v_sortInfos_2711_, lean_object* v_as_2712_, lean_object* v_sz_2713_, lean_object* v_i_2714_, lean_object* v_b_2715_, lean_object* v___y_2716_){
_start:
{
size_t v_sz_boxed_2717_; size_t v_i_boxed_2718_; lean_object* v_res_2719_; 
v_sz_boxed_2717_ = lean_unbox_usize(v_sz_2713_);
lean_dec(v_sz_2713_);
v_i_boxed_2718_ = lean_unbox_usize(v_i_2714_);
lean_dec(v_i_2714_);
v_res_2719_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__1___redArg(v_sortInfos_2711_, v_as_2712_, v_sz_boxed_2717_, v_i_boxed_2718_, v_b_2715_);
lean_dec_ref(v_as_2712_);
lean_dec_ref(v_sortInfos_2711_);
return v_res_2719_;
}
}
static lean_object* _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__2(void){
_start:
{
lean_object* v___x_2723_; lean_object* v___x_2724_; 
v___x_2723_ = ((lean_object*)(l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__1));
v___x_2724_ = l_Lean_stringToMessageData(v___x_2723_);
return v___x_2724_;
}
}
static lean_object* _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__4(void){
_start:
{
lean_object* v___x_2726_; lean_object* v___x_2727_; 
v___x_2726_ = ((lean_object*)(l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__3));
v___x_2727_ = l_Lean_stringToMessageData(v___x_2726_);
return v___x_2727_;
}
}
static lean_object* _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__5(void){
_start:
{
lean_object* v___x_2728_; lean_object* v___x_2729_; 
v___x_2728_ = l_Std_Tactic_BVDecide_EPR_BitVec_maxToBvPredArity;
v___x_2729_ = l_Nat_reprFast(v___x_2728_);
return v___x_2729_;
}
}
static lean_object* _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__6(void){
_start:
{
lean_object* v___x_2730_; lean_object* v___x_2731_; 
v___x_2730_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__5, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__5_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__5);
v___x_2731_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2731_, 0, v___x_2730_);
return v___x_2731_;
}
}
static lean_object* _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__7(void){
_start:
{
lean_object* v___x_2732_; lean_object* v___x_2733_; 
v___x_2732_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__6, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__6_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__6);
v___x_2733_ = l_Lean_MessageData_ofFormat(v___x_2732_);
return v___x_2733_;
}
}
static lean_object* _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__8(void){
_start:
{
lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; 
v___x_2734_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__7, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__7_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__7);
v___x_2735_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__4, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__4_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__4);
v___x_2736_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2736_, 0, v___x_2735_);
lean_ctor_set(v___x_2736_, 1, v___x_2734_);
return v___x_2736_;
}
}
static lean_object* _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__10(void){
_start:
{
lean_object* v___x_2738_; lean_object* v___x_2739_; 
v___x_2738_ = ((lean_object*)(l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__9));
v___x_2739_ = l_Lean_stringToMessageData(v___x_2738_);
return v___x_2739_;
}
}
static lean_object* _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__11(void){
_start:
{
lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; 
v___x_2740_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__10, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__10_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__10);
v___x_2741_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__8, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__8_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__8);
v___x_2742_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2742_, 0, v___x_2741_);
lean_ctor_set(v___x_2742_, 1, v___x_2740_);
return v___x_2742_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3(lean_object* v_sortInfos_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_, lean_object* v___y_2748_, lean_object* v___y_2749_, lean_object* v___y_2750_, lean_object* v___y_2751_){
_start:
{
lean_object* v___x_2753_; 
v___x_2753_ = ((lean_object*)(l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__0));
if (lean_obj_tag(v_a_2744_) == 0)
{
lean_object* v___x_2754_; lean_object* v___x_2755_; 
v___x_2754_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2754_, 0, v_a_2745_);
v___x_2755_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2755_, 0, v___x_2754_);
return v___x_2755_;
}
else
{
lean_object* v_value_2756_; lean_object* v_key_2757_; lean_object* v_tail_2758_; lean_object* v___x_2760_; uint8_t v_isShared_2761_; uint8_t v_isSharedCheck_2862_; 
v_value_2756_ = lean_ctor_get(v_a_2744_, 1);
v_key_2757_ = lean_ctor_get(v_a_2744_, 0);
v_tail_2758_ = lean_ctor_get(v_a_2744_, 2);
v_isSharedCheck_2862_ = !lean_is_exclusive(v_a_2744_);
if (v_isSharedCheck_2862_ == 0)
{
v___x_2760_ = v_a_2744_;
v_isShared_2761_ = v_isSharedCheck_2862_;
goto v_resetjp_2759_;
}
else
{
lean_inc(v_tail_2758_);
lean_inc(v_value_2756_);
lean_inc(v_key_2757_);
lean_dec(v_a_2744_);
v___x_2760_ = lean_box(0);
v_isShared_2761_ = v_isSharedCheck_2862_;
goto v_resetjp_2759_;
}
v_resetjp_2759_:
{
lean_object* v_argumentSorts_2762_; uint8_t v_encoding_2763_; lean_object* v___y_2765_; lean_object* v___y_2766_; lean_object* v___y_2767_; lean_object* v___y_2768_; lean_object* v___y_2769_; lean_object* v___y_2770_; lean_object* v___y_2771_; lean_object* v___y_2811_; lean_object* v___y_2812_; lean_object* v___y_2813_; lean_object* v___y_2814_; lean_object* v___y_2815_; lean_object* v___y_2816_; lean_object* v___y_2828_; lean_object* v___y_2829_; lean_object* v___y_2830_; lean_object* v___y_2831_; lean_object* v___y_2832_; lean_object* v___y_2833_; lean_object* v___x_2847_; lean_object* v___x_2848_; uint8_t v___x_2849_; 
v_argumentSorts_2762_ = lean_ctor_get(v_value_2756_, 0);
v_encoding_2763_ = lean_ctor_get_uint8(v_value_2756_, sizeof(void*)*1);
v___x_2847_ = l_Std_Tactic_BVDecide_EPR_BitVec_maxToBvPredArity;
v___x_2848_ = lean_array_get_size(v_argumentSorts_2762_);
v___x_2849_ = lean_nat_dec_lt(v___x_2847_, v___x_2848_);
if (v___x_2849_ == 0)
{
v___y_2828_ = v___y_2746_;
v___y_2829_ = v___y_2747_;
v___y_2830_ = v___y_2748_;
v___y_2831_ = v___y_2749_;
v___y_2832_ = v___y_2750_;
v___y_2833_ = v___y_2751_;
goto v___jp_2827_;
}
else
{
lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v_a_2854_; lean_object* v___x_2856_; uint8_t v_isShared_2857_; uint8_t v_isSharedCheck_2861_; 
lean_del_object(v___x_2760_);
lean_dec(v_tail_2758_);
lean_dec(v_value_2756_);
lean_dec_ref(v_a_2745_);
v___x_2850_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__11, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__11_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__11);
v___x_2851_ = l_Lean_MessageData_ofExpr(v_key_2757_);
v___x_2852_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2852_, 0, v___x_2850_);
lean_ctor_set(v___x_2852_, 1, v___x_2851_);
v___x_2853_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2___redArg(v___x_2852_, v___y_2748_, v___y_2749_, v___y_2750_, v___y_2751_);
v_a_2854_ = lean_ctor_get(v___x_2853_, 0);
v_isSharedCheck_2861_ = !lean_is_exclusive(v___x_2853_);
if (v_isSharedCheck_2861_ == 0)
{
v___x_2856_ = v___x_2853_;
v_isShared_2857_ = v_isSharedCheck_2861_;
goto v_resetjp_2855_;
}
else
{
lean_inc(v_a_2854_);
lean_dec(v___x_2853_);
v___x_2856_ = lean_box(0);
v_isShared_2857_ = v_isSharedCheck_2861_;
goto v_resetjp_2855_;
}
v_resetjp_2855_:
{
lean_object* v___x_2859_; 
if (v_isShared_2857_ == 0)
{
v___x_2859_ = v___x_2856_;
goto v_reusejp_2858_;
}
else
{
lean_object* v_reuseFailAlloc_2860_; 
v_reuseFailAlloc_2860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2860_, 0, v_a_2854_);
v___x_2859_ = v_reuseFailAlloc_2860_;
goto v_reusejp_2858_;
}
v_reusejp_2858_:
{
return v___x_2859_;
}
}
}
v___jp_2764_:
{
lean_object* v_fst_2772_; lean_object* v_snd_2773_; size_t v_sz_2774_; size_t v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; 
v_fst_2772_ = lean_ctor_get(v___y_2771_, 0);
v_snd_2773_ = lean_ctor_get(v___y_2771_, 1);
v_sz_2774_ = lean_array_size(v_argumentSorts_2762_);
v___x_2775_ = ((size_t)0ULL);
lean_inc_ref(v_argumentSorts_2762_);
v___x_2776_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__0(v_sortInfos_2743_, v_sz_2774_, v___x_2775_, v_argumentSorts_2762_);
v___x_2777_ = lean_array_to_list(v___x_2776_);
lean_inc(v___x_2777_);
lean_inc(v_fst_2772_);
v___x_2778_ = l_Lean_mkConst(v_fst_2772_, v___x_2777_);
lean_inc(v_snd_2773_);
v___x_2779_ = l_Lean_mkConst(v_snd_2773_, v___x_2777_);
v___x_2780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2780_, 0, v___x_2778_);
lean_ctor_set(v___x_2780_, 1, v___x_2779_);
v___x_2781_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__1___redArg(v_sortInfos_2743_, v_argumentSorts_2762_, v_sz_2774_, v___x_2775_, v___x_2780_);
if (lean_obj_tag(v___x_2781_) == 0)
{
lean_object* v_a_2782_; lean_object* v_fst_2783_; lean_object* v_snd_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; 
v_a_2782_ = lean_ctor_get(v___x_2781_, 0);
lean_inc(v_a_2782_);
lean_dec_ref_known(v___x_2781_, 1);
v_fst_2783_ = lean_ctor_get(v_a_2782_, 0);
lean_inc(v_fst_2783_);
v_snd_2784_ = lean_ctor_get(v_a_2782_, 1);
lean_inc(v_snd_2784_);
lean_dec(v_a_2782_);
lean_inc(v_key_2757_);
v___x_2785_ = l_Lean_Expr_app___override(v_fst_2783_, v_key_2757_);
v___x_2786_ = l_Lean_Meta_Sym_shareCommonInc(v___x_2785_, v___y_2768_, v___y_2770_, v___y_2767_, v___y_2769_, v___y_2765_, v___y_2766_);
if (lean_obj_tag(v___x_2786_) == 0)
{
lean_object* v_a_2787_; lean_object* v___x_2788_; lean_object* v___x_2790_; 
v_a_2787_ = lean_ctor_get(v___x_2786_, 0);
lean_inc(v_a_2787_);
lean_dec_ref_known(v___x_2786_, 1);
lean_inc(v_key_2757_);
v___x_2788_ = l_Lean_Expr_app___override(v_snd_2784_, v_key_2757_);
if (v_isShared_2761_ == 0)
{
lean_ctor_set_tag(v___x_2760_, 0);
lean_ctor_set(v___x_2760_, 2, v___x_2788_);
lean_ctor_set(v___x_2760_, 1, v_a_2787_);
lean_ctor_set(v___x_2760_, 0, v_value_2756_);
v___x_2790_ = v___x_2760_;
goto v_reusejp_2789_;
}
else
{
lean_object* v_reuseFailAlloc_2793_; 
v_reuseFailAlloc_2793_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2793_, 0, v_value_2756_);
lean_ctor_set(v_reuseFailAlloc_2793_, 1, v_a_2787_);
lean_ctor_set(v_reuseFailAlloc_2793_, 2, v___x_2788_);
v___x_2790_ = v_reuseFailAlloc_2793_;
goto v_reusejp_2789_;
}
v_reusejp_2789_:
{
lean_object* v___x_2791_; 
v___x_2791_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0___redArg(v_a_2745_, v_key_2757_, v___x_2790_);
v_a_2744_ = v_tail_2758_;
v_a_2745_ = v___x_2791_;
goto _start;
}
}
else
{
lean_object* v_a_2794_; lean_object* v___x_2796_; uint8_t v_isShared_2797_; uint8_t v_isSharedCheck_2801_; 
lean_dec(v_snd_2784_);
lean_del_object(v___x_2760_);
lean_dec(v_tail_2758_);
lean_dec(v_key_2757_);
lean_dec(v_value_2756_);
lean_dec_ref(v_a_2745_);
v_a_2794_ = lean_ctor_get(v___x_2786_, 0);
v_isSharedCheck_2801_ = !lean_is_exclusive(v___x_2786_);
if (v_isSharedCheck_2801_ == 0)
{
v___x_2796_ = v___x_2786_;
v_isShared_2797_ = v_isSharedCheck_2801_;
goto v_resetjp_2795_;
}
else
{
lean_inc(v_a_2794_);
lean_dec(v___x_2786_);
v___x_2796_ = lean_box(0);
v_isShared_2797_ = v_isSharedCheck_2801_;
goto v_resetjp_2795_;
}
v_resetjp_2795_:
{
lean_object* v___x_2799_; 
if (v_isShared_2797_ == 0)
{
v___x_2799_ = v___x_2796_;
goto v_reusejp_2798_;
}
else
{
lean_object* v_reuseFailAlloc_2800_; 
v_reuseFailAlloc_2800_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2800_, 0, v_a_2794_);
v___x_2799_ = v_reuseFailAlloc_2800_;
goto v_reusejp_2798_;
}
v_reusejp_2798_:
{
return v___x_2799_;
}
}
}
}
else
{
lean_object* v_a_2802_; lean_object* v___x_2804_; uint8_t v_isShared_2805_; uint8_t v_isSharedCheck_2809_; 
lean_del_object(v___x_2760_);
lean_dec(v_tail_2758_);
lean_dec(v_key_2757_);
lean_dec(v_value_2756_);
lean_dec_ref(v_a_2745_);
v_a_2802_ = lean_ctor_get(v___x_2781_, 0);
v_isSharedCheck_2809_ = !lean_is_exclusive(v___x_2781_);
if (v_isSharedCheck_2809_ == 0)
{
v___x_2804_ = v___x_2781_;
v_isShared_2805_ = v_isSharedCheck_2809_;
goto v_resetjp_2803_;
}
else
{
lean_inc(v_a_2802_);
lean_dec(v___x_2781_);
v___x_2804_ = lean_box(0);
v_isShared_2805_ = v_isSharedCheck_2809_;
goto v_resetjp_2803_;
}
v_resetjp_2803_:
{
lean_object* v___x_2807_; 
if (v_isShared_2805_ == 0)
{
v___x_2807_ = v___x_2804_;
goto v_reusejp_2806_;
}
else
{
lean_object* v_reuseFailAlloc_2808_; 
v_reuseFailAlloc_2808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2808_, 0, v_a_2802_);
v___x_2807_ = v_reuseFailAlloc_2808_;
goto v_reusejp_2806_;
}
v_reusejp_2806_:
{
return v___x_2807_;
}
}
}
}
v___jp_2810_:
{
if (v_encoding_2763_ == 0)
{
lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; 
v___x_2817_ = l_Std_Tactic_BVDecide_EPR_BitVec_toBvPredPropDecls;
v___x_2818_ = lean_array_get_size(v_argumentSorts_2762_);
v___x_2819_ = lean_unsigned_to_nat(1u);
v___x_2820_ = lean_nat_sub(v___x_2818_, v___x_2819_);
v___x_2821_ = lean_array_get_borrowed(v___x_2753_, v___x_2817_, v___x_2820_);
lean_dec(v___x_2820_);
v___y_2765_ = v___y_2815_;
v___y_2766_ = v___y_2816_;
v___y_2767_ = v___y_2813_;
v___y_2768_ = v___y_2811_;
v___y_2769_ = v___y_2814_;
v___y_2770_ = v___y_2812_;
v___y_2771_ = v___x_2821_;
goto v___jp_2764_;
}
else
{
lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; 
v___x_2822_ = l_Std_Tactic_BVDecide_EPR_BitVec_toBvPredBoolDecls;
v___x_2823_ = lean_array_get_size(v_argumentSorts_2762_);
v___x_2824_ = lean_unsigned_to_nat(1u);
v___x_2825_ = lean_nat_sub(v___x_2823_, v___x_2824_);
v___x_2826_ = lean_array_get_borrowed(v___x_2753_, v___x_2822_, v___x_2825_);
lean_dec(v___x_2825_);
v___y_2765_ = v___y_2815_;
v___y_2766_ = v___y_2816_;
v___y_2767_ = v___y_2813_;
v___y_2768_ = v___y_2811_;
v___y_2769_ = v___y_2814_;
v___y_2770_ = v___y_2812_;
v___y_2771_ = v___x_2826_;
goto v___jp_2764_;
}
}
v___jp_2827_:
{
lean_object* v___x_2834_; lean_object* v___x_2835_; uint8_t v___x_2836_; 
v___x_2834_ = lean_array_get_size(v_argumentSorts_2762_);
v___x_2835_ = lean_unsigned_to_nat(0u);
v___x_2836_ = lean_nat_dec_eq(v___x_2834_, v___x_2835_);
if (v___x_2836_ == 0)
{
v___y_2811_ = v___y_2828_;
v___y_2812_ = v___y_2829_;
v___y_2813_ = v___y_2830_;
v___y_2814_ = v___y_2831_;
v___y_2815_ = v___y_2832_;
v___y_2816_ = v___y_2833_;
goto v___jp_2810_;
}
else
{
lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v_a_2839_; lean_object* v___x_2841_; uint8_t v_isShared_2842_; uint8_t v_isSharedCheck_2846_; 
lean_del_object(v___x_2760_);
lean_dec(v_tail_2758_);
lean_dec(v_key_2757_);
lean_dec(v_value_2756_);
lean_dec_ref(v_a_2745_);
v___x_2837_ = lean_obj_once(&l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__2, &l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__2_once, _init_l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___closed__2);
v___x_2838_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2___redArg(v___x_2837_, v___y_2830_, v___y_2831_, v___y_2832_, v___y_2833_);
v_a_2839_ = lean_ctor_get(v___x_2838_, 0);
v_isSharedCheck_2846_ = !lean_is_exclusive(v___x_2838_);
if (v_isSharedCheck_2846_ == 0)
{
v___x_2841_ = v___x_2838_;
v_isShared_2842_ = v_isSharedCheck_2846_;
goto v_resetjp_2840_;
}
else
{
lean_inc(v_a_2839_);
lean_dec(v___x_2838_);
v___x_2841_ = lean_box(0);
v_isShared_2842_ = v_isSharedCheck_2846_;
goto v_resetjp_2840_;
}
v_resetjp_2840_:
{
lean_object* v___x_2844_; 
if (v_isShared_2842_ == 0)
{
v___x_2844_ = v___x_2841_;
goto v_reusejp_2843_;
}
else
{
lean_object* v_reuseFailAlloc_2845_; 
v_reuseFailAlloc_2845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2845_, 0, v_a_2839_);
v___x_2844_ = v_reuseFailAlloc_2845_;
goto v_reusejp_2843_;
}
v_reusejp_2843_:
{
return v___x_2844_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3___boxed(lean_object* v_sortInfos_2863_, lean_object* v_a_2864_, lean_object* v_a_2865_, lean_object* v___y_2866_, lean_object* v___y_2867_, lean_object* v___y_2868_, lean_object* v___y_2869_, lean_object* v___y_2870_, lean_object* v___y_2871_, lean_object* v___y_2872_){
_start:
{
lean_object* v_res_2873_; 
v_res_2873_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3(v_sortInfos_2863_, v_a_2864_, v_a_2865_, v___y_2866_, v___y_2867_, v___y_2868_, v___y_2869_, v___y_2870_, v___y_2871_);
lean_dec(v___y_2871_);
lean_dec_ref(v___y_2870_);
lean_dec(v___y_2869_);
lean_dec_ref(v___y_2868_);
lean_dec(v___y_2867_);
lean_dec_ref(v___y_2866_);
lean_dec_ref(v_sortInfos_2863_);
return v_res_2873_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__4(lean_object* v_sortInfos_2874_, lean_object* v_as_2875_, size_t v_sz_2876_, size_t v_i_2877_, lean_object* v_b_2878_, lean_object* v___y_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_, lean_object* v___y_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_){
_start:
{
uint8_t v___x_2886_; 
v___x_2886_ = lean_usize_dec_lt(v_i_2877_, v_sz_2876_);
if (v___x_2886_ == 0)
{
lean_object* v___x_2887_; 
v___x_2887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2887_, 0, v_b_2878_);
return v___x_2887_;
}
else
{
lean_object* v_a_2888_; lean_object* v___x_2889_; 
v_a_2888_ = lean_array_uget_borrowed(v_as_2875_, v_i_2877_);
lean_inc(v_a_2888_);
v___x_2889_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__3(v_sortInfos_2874_, v_a_2888_, v_b_2878_, v___y_2879_, v___y_2880_, v___y_2881_, v___y_2882_, v___y_2883_, v___y_2884_);
if (lean_obj_tag(v___x_2889_) == 0)
{
lean_object* v_a_2890_; lean_object* v___x_2892_; uint8_t v_isShared_2893_; uint8_t v_isSharedCheck_2902_; 
v_a_2890_ = lean_ctor_get(v___x_2889_, 0);
v_isSharedCheck_2902_ = !lean_is_exclusive(v___x_2889_);
if (v_isSharedCheck_2902_ == 0)
{
v___x_2892_ = v___x_2889_;
v_isShared_2893_ = v_isSharedCheck_2902_;
goto v_resetjp_2891_;
}
else
{
lean_inc(v_a_2890_);
lean_dec(v___x_2889_);
v___x_2892_ = lean_box(0);
v_isShared_2893_ = v_isSharedCheck_2902_;
goto v_resetjp_2891_;
}
v_resetjp_2891_:
{
if (lean_obj_tag(v_a_2890_) == 0)
{
lean_object* v_a_2894_; lean_object* v___x_2896_; 
v_a_2894_ = lean_ctor_get(v_a_2890_, 0);
lean_inc(v_a_2894_);
lean_dec_ref_known(v_a_2890_, 1);
if (v_isShared_2893_ == 0)
{
lean_ctor_set(v___x_2892_, 0, v_a_2894_);
v___x_2896_ = v___x_2892_;
goto v_reusejp_2895_;
}
else
{
lean_object* v_reuseFailAlloc_2897_; 
v_reuseFailAlloc_2897_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2897_, 0, v_a_2894_);
v___x_2896_ = v_reuseFailAlloc_2897_;
goto v_reusejp_2895_;
}
v_reusejp_2895_:
{
return v___x_2896_;
}
}
else
{
lean_object* v_a_2898_; size_t v___x_2899_; size_t v___x_2900_; 
lean_del_object(v___x_2892_);
v_a_2898_ = lean_ctor_get(v_a_2890_, 0);
lean_inc(v_a_2898_);
lean_dec_ref_known(v_a_2890_, 1);
v___x_2899_ = ((size_t)1ULL);
v___x_2900_ = lean_usize_add(v_i_2877_, v___x_2899_);
v_i_2877_ = v___x_2900_;
v_b_2878_ = v_a_2898_;
goto _start;
}
}
}
else
{
lean_object* v_a_2903_; lean_object* v___x_2905_; uint8_t v_isShared_2906_; uint8_t v_isSharedCheck_2910_; 
v_a_2903_ = lean_ctor_get(v___x_2889_, 0);
v_isSharedCheck_2910_ = !lean_is_exclusive(v___x_2889_);
if (v_isSharedCheck_2910_ == 0)
{
v___x_2905_ = v___x_2889_;
v_isShared_2906_ = v_isSharedCheck_2910_;
goto v_resetjp_2904_;
}
else
{
lean_inc(v_a_2903_);
lean_dec(v___x_2889_);
v___x_2905_ = lean_box(0);
v_isShared_2906_ = v_isSharedCheck_2910_;
goto v_resetjp_2904_;
}
v_resetjp_2904_:
{
lean_object* v___x_2908_; 
if (v_isShared_2906_ == 0)
{
v___x_2908_ = v___x_2905_;
goto v_reusejp_2907_;
}
else
{
lean_object* v_reuseFailAlloc_2909_; 
v_reuseFailAlloc_2909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2909_, 0, v_a_2903_);
v___x_2908_ = v_reuseFailAlloc_2909_;
goto v_reusejp_2907_;
}
v_reusejp_2907_:
{
return v___x_2908_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__4___boxed(lean_object* v_sortInfos_2911_, lean_object* v_as_2912_, lean_object* v_sz_2913_, lean_object* v_i_2914_, lean_object* v_b_2915_, lean_object* v___y_2916_, lean_object* v___y_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_){
_start:
{
size_t v_sz_boxed_2923_; size_t v_i_boxed_2924_; lean_object* v_res_2925_; 
v_sz_boxed_2923_ = lean_unbox_usize(v_sz_2913_);
lean_dec(v_sz_2913_);
v_i_boxed_2924_ = lean_unbox_usize(v_i_2914_);
lean_dec(v_i_2914_);
v_res_2925_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__4(v_sortInfos_2911_, v_as_2912_, v_sz_boxed_2923_, v_i_boxed_2924_, v_b_2915_, v___y_2916_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_, v___y_2921_);
lean_dec(v___y_2921_);
lean_dec_ref(v___y_2920_);
lean_dec(v___y_2919_);
lean_dec_ref(v___y_2918_);
lean_dec(v___y_2917_);
lean_dec_ref(v___y_2916_);
lean_dec_ref(v_as_2912_);
lean_dec_ref(v_sortInfos_2911_);
return v_res_2925_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds___closed__0(void){
_start:
{
lean_object* v___x_2926_; lean_object* v___x_2927_; lean_object* v_newInfos_2928_; 
v___x_2926_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__0___closed__0, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__0___closed__0);
v___x_2927_ = lean_unsigned_to_nat(0u);
v_newInfos_2928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_newInfos_2928_, 0, v___x_2927_);
lean_ctor_set(v_newInfos_2928_, 1, v___x_2926_);
return v_newInfos_2928_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds(lean_object* v_preds_2929_, lean_object* v_sortInfos_2930_, lean_object* v_a_2931_, lean_object* v_a_2932_, lean_object* v_a_2933_, lean_object* v_a_2934_, lean_object* v_a_2935_, lean_object* v_a_2936_){
_start:
{
lean_object* v_buckets_2938_; lean_object* v_newInfos_2939_; size_t v_sz_2940_; size_t v___x_2941_; lean_object* v___x_2942_; 
v_buckets_2938_ = lean_ctor_get(v_preds_2929_, 1);
v_newInfos_2939_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds___closed__0, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds___closed__0_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds___closed__0);
v_sz_2940_ = lean_array_size(v_buckets_2938_);
v___x_2941_ = ((size_t)0ULL);
v___x_2942_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__4(v_sortInfos_2930_, v_buckets_2938_, v_sz_2940_, v___x_2941_, v_newInfos_2939_, v_a_2931_, v_a_2932_, v_a_2933_, v_a_2934_, v_a_2935_, v_a_2936_);
return v___x_2942_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds___boxed(lean_object* v_preds_2943_, lean_object* v_sortInfos_2944_, lean_object* v_a_2945_, lean_object* v_a_2946_, lean_object* v_a_2947_, lean_object* v_a_2948_, lean_object* v_a_2949_, lean_object* v_a_2950_, lean_object* v_a_2951_){
_start:
{
lean_object* v_res_2952_; 
v_res_2952_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds(v_preds_2943_, v_sortInfos_2944_, v_a_2945_, v_a_2946_, v_a_2947_, v_a_2948_, v_a_2949_, v_a_2950_);
lean_dec(v_a_2950_);
lean_dec_ref(v_a_2949_);
lean_dec(v_a_2948_);
lean_dec_ref(v_a_2947_);
lean_dec(v_a_2946_);
lean_dec_ref(v_a_2945_);
lean_dec_ref(v_sortInfos_2944_);
lean_dec_ref(v_preds_2943_);
return v_res_2952_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__1(lean_object* v_sortInfos_2953_, lean_object* v_as_2954_, size_t v_sz_2955_, size_t v_i_2956_, lean_object* v_b_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_, lean_object* v___y_2961_, lean_object* v___y_2962_, lean_object* v___y_2963_){
_start:
{
lean_object* v___x_2965_; 
v___x_2965_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__1___redArg(v_sortInfos_2953_, v_as_2954_, v_sz_2955_, v_i_2956_, v_b_2957_);
return v___x_2965_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__1___boxed(lean_object* v_sortInfos_2966_, lean_object* v_as_2967_, lean_object* v_sz_2968_, lean_object* v_i_2969_, lean_object* v_b_2970_, lean_object* v___y_2971_, lean_object* v___y_2972_, lean_object* v___y_2973_, lean_object* v___y_2974_, lean_object* v___y_2975_, lean_object* v___y_2976_, lean_object* v___y_2977_){
_start:
{
size_t v_sz_boxed_2978_; size_t v_i_boxed_2979_; lean_object* v_res_2980_; 
v_sz_boxed_2978_ = lean_unbox_usize(v_sz_2968_);
lean_dec(v_sz_2968_);
v_i_boxed_2979_ = lean_unbox_usize(v_i_2969_);
lean_dec(v_i_2969_);
v_res_2980_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__1(v_sortInfos_2966_, v_as_2967_, v_sz_boxed_2978_, v_i_boxed_2979_, v_b_2970_, v___y_2971_, v___y_2972_, v___y_2973_, v___y_2974_, v___y_2975_, v___y_2976_);
lean_dec(v___y_2976_);
lean_dec_ref(v___y_2975_);
lean_dec(v___y_2974_);
lean_dec_ref(v___y_2973_);
lean_dec(v___y_2972_);
lean_dec_ref(v___y_2971_);
lean_dec_ref(v_as_2967_);
lean_dec_ref(v_sortInfos_2966_);
return v_res_2980_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2(lean_object* v_00_u03b1_2981_, lean_object* v_msg_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_){
_start:
{
lean_object* v___x_2990_; 
v___x_2990_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2___redArg(v_msg_2982_, v___y_2985_, v___y_2986_, v___y_2987_, v___y_2988_);
return v___x_2990_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2___boxed(lean_object* v_00_u03b1_2991_, lean_object* v_msg_2992_, lean_object* v___y_2993_, lean_object* v___y_2994_, lean_object* v___y_2995_, lean_object* v___y_2996_, lean_object* v___y_2997_, lean_object* v___y_2998_, lean_object* v___y_2999_){
_start:
{
lean_object* v_res_3000_; 
v_res_3000_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds_spec__2(v_00_u03b1_2991_, v_msg_2992_, v___y_2993_, v___y_2994_, v___y_2995_, v___y_2996_, v___y_2997_, v___y_2998_);
lean_dec(v___y_2998_);
lean_dec_ref(v___y_2997_);
lean_dec(v___y_2996_);
lean_dec_ref(v___y_2995_);
lean_dec(v___y_2994_);
lean_dec_ref(v___y_2993_);
return v_res_3000_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__0(lean_object* v_type_3001_, lean_object* v_value_3002_){
_start:
{
lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; 
v___x_3003_ = lean_box(0);
v___x_3004_ = lean_box(6);
v___x_3005_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3005_, 0, v___x_3003_);
lean_ctor_set(v___x_3005_, 1, v_type_3001_);
lean_ctor_set(v___x_3005_, 2, v_value_3002_);
lean_ctor_set(v___x_3005_, 3, v___x_3004_);
return v___x_3005_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__1(lean_object* v___x_3007_, lean_object* v___x_3008_, lean_object* v_n_3009_){
_start:
{
lean_object* v___x_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; 
v___x_3010_ = l_BitVec_ofNat(v___x_3007_, v_n_3009_);
v___x_3011_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__1___closed__0));
v___x_3012_ = l_Lean_Name_mkStr2(v___x_3008_, v___x_3011_);
v___x_3013_ = lean_box(0);
v___x_3014_ = l_Lean_Expr_const___override(v___x_3012_, v___x_3013_);
v___x_3015_ = l_Lean_mkNatLit(v___x_3007_);
v___x_3016_ = l_Lean_mkNatLit(v___x_3010_);
v___x_3017_ = l_Lean_mkAppB(v___x_3014_, v___x_3015_, v___x_3016_);
return v___x_3017_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__1___boxed(lean_object* v___x_3018_, lean_object* v___x_3019_, lean_object* v_n_3020_){
_start:
{
lean_object* v_res_3021_; 
v_res_3021_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__1(v___x_3018_, v___x_3019_, v_n_3020_);
lean_dec(v_n_3020_);
return v_res_3021_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1_spec__4___redArg(lean_object* v_upperBound_3022_, lean_object* v___x_3023_, lean_object* v___x_3024_, lean_object* v_a_3025_, lean_object* v___x_3026_, lean_object* v_a_3027_, lean_object* v___x_3028_, lean_object* v_a_3029_, lean_object* v_b_3030_, lean_object* v___y_3031_, lean_object* v___y_3032_, lean_object* v___y_3033_, lean_object* v___y_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_){
_start:
{
uint8_t v___x_3038_; 
v___x_3038_ = lean_nat_dec_lt(v_a_3029_, v_upperBound_3022_);
if (v___x_3038_ == 0)
{
lean_object* v___x_3039_; 
lean_dec(v_a_3029_);
lean_dec_ref(v___x_3028_);
lean_dec_ref(v_a_3027_);
lean_dec_ref(v___x_3026_);
lean_dec_ref(v_a_3025_);
lean_dec(v___x_3024_);
v___x_3039_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3039_, 0, v_b_3030_);
return v___x_3039_;
}
else
{
lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; 
v___x_3040_ = l_Lean_instInhabitedExpr;
v___x_3041_ = lean_unsigned_to_nat(1u);
v___x_3042_ = lean_array_get_borrowed(v___x_3040_, v___x_3023_, v_a_3029_);
v___x_3043_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__4, &l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__4_once, _init_l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__4);
v___x_3044_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__15, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__15_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__15);
lean_inc(v___x_3024_);
v___x_3045_ = l_Lean_mkNatLit(v___x_3024_);
v___x_3046_ = l_Lean_Expr_app___override(v___x_3044_, v___x_3045_);
lean_inc(v___x_3042_);
lean_inc_ref(v_a_3025_);
v___x_3047_ = l_Lean_Expr_app___override(v_a_3025_, v___x_3042_);
lean_inc_ref(v___x_3026_);
v___x_3048_ = l_Lean_mkApp3(v___x_3043_, v___x_3046_, v___x_3047_, v___x_3026_);
v___x_3049_ = l_Lean_mkNot(v___x_3048_);
lean_inc_ref(v_a_3027_);
v___x_3050_ = l_Lean_mkArrow(v_a_3027_, v___x_3049_, v___y_3035_, v___y_3036_);
if (lean_obj_tag(v___x_3050_) == 0)
{
lean_object* v_a_3051_; lean_object* v___x_3052_; 
v_a_3051_ = lean_ctor_get(v___x_3050_, 0);
lean_inc(v_a_3051_);
lean_dec_ref_known(v___x_3050_, 1);
v___x_3052_ = l_Lean_Meta_Sym_shareCommonInc(v_a_3051_, v___y_3031_, v___y_3032_, v___y_3033_, v___y_3034_, v___y_3035_, v___y_3036_);
if (lean_obj_tag(v___x_3052_) == 0)
{
lean_object* v_a_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; 
v_a_3053_ = lean_ctor_get(v___x_3052_, 0);
lean_inc(v_a_3053_);
lean_dec_ref_known(v___x_3052_, 1);
lean_inc(v___x_3042_);
lean_inc_ref(v___x_3028_);
v___x_3054_ = l_Lean_Expr_app___override(v___x_3028_, v___x_3042_);
v___x_3055_ = lean_box(0);
v___x_3056_ = lean_box(6);
v___x_3057_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3057_, 0, v___x_3055_);
lean_ctor_set(v___x_3057_, 1, v_a_3053_);
lean_ctor_set(v___x_3057_, 2, v___x_3054_);
lean_ctor_set(v___x_3057_, 3, v___x_3056_);
v___x_3058_ = lean_array_push(v_b_3030_, v___x_3057_);
v___x_3059_ = lean_nat_add(v_a_3029_, v___x_3041_);
lean_dec(v_a_3029_);
v_a_3029_ = v___x_3059_;
v_b_3030_ = v___x_3058_;
goto _start;
}
else
{
lean_object* v_a_3061_; lean_object* v___x_3063_; uint8_t v_isShared_3064_; uint8_t v_isSharedCheck_3068_; 
lean_dec_ref(v_b_3030_);
lean_dec(v_a_3029_);
lean_dec_ref(v___x_3028_);
lean_dec_ref(v_a_3027_);
lean_dec_ref(v___x_3026_);
lean_dec_ref(v_a_3025_);
lean_dec(v___x_3024_);
v_a_3061_ = lean_ctor_get(v___x_3052_, 0);
v_isSharedCheck_3068_ = !lean_is_exclusive(v___x_3052_);
if (v_isSharedCheck_3068_ == 0)
{
v___x_3063_ = v___x_3052_;
v_isShared_3064_ = v_isSharedCheck_3068_;
goto v_resetjp_3062_;
}
else
{
lean_inc(v_a_3061_);
lean_dec(v___x_3052_);
v___x_3063_ = lean_box(0);
v_isShared_3064_ = v_isSharedCheck_3068_;
goto v_resetjp_3062_;
}
v_resetjp_3062_:
{
lean_object* v___x_3066_; 
if (v_isShared_3064_ == 0)
{
v___x_3066_ = v___x_3063_;
goto v_reusejp_3065_;
}
else
{
lean_object* v_reuseFailAlloc_3067_; 
v_reuseFailAlloc_3067_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3067_, 0, v_a_3061_);
v___x_3066_ = v_reuseFailAlloc_3067_;
goto v_reusejp_3065_;
}
v_reusejp_3065_:
{
return v___x_3066_;
}
}
}
}
else
{
lean_object* v_a_3069_; lean_object* v___x_3071_; uint8_t v_isShared_3072_; uint8_t v_isSharedCheck_3076_; 
lean_dec_ref(v_b_3030_);
lean_dec(v_a_3029_);
lean_dec_ref(v___x_3028_);
lean_dec_ref(v_a_3027_);
lean_dec_ref(v___x_3026_);
lean_dec_ref(v_a_3025_);
lean_dec(v___x_3024_);
v_a_3069_ = lean_ctor_get(v___x_3050_, 0);
v_isSharedCheck_3076_ = !lean_is_exclusive(v___x_3050_);
if (v_isSharedCheck_3076_ == 0)
{
v___x_3071_ = v___x_3050_;
v_isShared_3072_ = v_isSharedCheck_3076_;
goto v_resetjp_3070_;
}
else
{
lean_inc(v_a_3069_);
lean_dec(v___x_3050_);
v___x_3071_ = lean_box(0);
v_isShared_3072_ = v_isSharedCheck_3076_;
goto v_resetjp_3070_;
}
v_resetjp_3070_:
{
lean_object* v___x_3074_; 
if (v_isShared_3072_ == 0)
{
v___x_3074_ = v___x_3071_;
goto v_reusejp_3073_;
}
else
{
lean_object* v_reuseFailAlloc_3075_; 
v_reuseFailAlloc_3075_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3075_, 0, v_a_3069_);
v___x_3074_ = v_reuseFailAlloc_3075_;
goto v_reusejp_3073_;
}
v_reusejp_3073_:
{
return v___x_3074_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1_spec__4___redArg___boxed(lean_object* v_upperBound_3077_, lean_object* v___x_3078_, lean_object* v___x_3079_, lean_object* v_a_3080_, lean_object* v___x_3081_, lean_object* v_a_3082_, lean_object* v___x_3083_, lean_object* v_a_3084_, lean_object* v_b_3085_, lean_object* v___y_3086_, lean_object* v___y_3087_, lean_object* v___y_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_, lean_object* v___y_3091_, lean_object* v___y_3092_){
_start:
{
lean_object* v_res_3093_; 
v_res_3093_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1_spec__4___redArg(v_upperBound_3077_, v___x_3078_, v___x_3079_, v_a_3080_, v___x_3081_, v_a_3082_, v___x_3083_, v_a_3084_, v_b_3085_, v___y_3086_, v___y_3087_, v___y_3088_, v___y_3089_, v___y_3090_, v___y_3091_);
lean_dec(v___y_3091_);
lean_dec_ref(v___y_3090_);
lean_dec(v___y_3089_);
lean_dec_ref(v___y_3088_);
lean_dec(v___y_3087_);
lean_dec_ref(v___y_3086_);
lean_dec_ref(v___x_3078_);
lean_dec(v_upperBound_3077_);
return v_res_3093_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1___redArg(lean_object* v_upperBound_3094_, lean_object* v___x_3095_, lean_object* v___x_3096_, lean_object* v_a_3097_, lean_object* v___x_3098_, lean_object* v_a_3099_, lean_object* v___x_3100_, lean_object* v_a_3101_, lean_object* v_b_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_, lean_object* v___y_3105_, lean_object* v___y_3106_, lean_object* v___y_3107_, lean_object* v___y_3108_){
_start:
{
uint8_t v___x_3110_; 
v___x_3110_ = lean_nat_dec_lt(v_a_3101_, v_upperBound_3094_);
if (v___x_3110_ == 0)
{
lean_object* v___x_3111_; 
lean_dec_ref(v___x_3100_);
lean_dec_ref(v_a_3099_);
lean_dec_ref(v___x_3098_);
lean_dec_ref(v_a_3097_);
lean_dec(v___x_3096_);
v___x_3111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3111_, 0, v_b_3102_);
return v___x_3111_;
}
else
{
lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; lean_object* v___x_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; lean_object* v___x_3122_; 
v___x_3112_ = l_Lean_instInhabitedExpr;
v___x_3113_ = lean_unsigned_to_nat(1u);
v___x_3114_ = lean_array_get_borrowed(v___x_3112_, v___x_3095_, v_a_3101_);
v___x_3115_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__4, &l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__4_once, _init_l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom_spec__1___closed__4);
v___x_3116_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__15, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__15_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__15);
lean_inc(v___x_3096_);
v___x_3117_ = l_Lean_mkNatLit(v___x_3096_);
v___x_3118_ = l_Lean_Expr_app___override(v___x_3116_, v___x_3117_);
lean_inc(v___x_3114_);
lean_inc_ref(v_a_3097_);
v___x_3119_ = l_Lean_Expr_app___override(v_a_3097_, v___x_3114_);
lean_inc_ref(v___x_3098_);
v___x_3120_ = l_Lean_mkApp3(v___x_3115_, v___x_3118_, v___x_3119_, v___x_3098_);
v___x_3121_ = l_Lean_mkNot(v___x_3120_);
lean_inc_ref(v_a_3099_);
v___x_3122_ = l_Lean_mkArrow(v_a_3099_, v___x_3121_, v___y_3107_, v___y_3108_);
if (lean_obj_tag(v___x_3122_) == 0)
{
lean_object* v_a_3123_; lean_object* v___x_3124_; 
v_a_3123_ = lean_ctor_get(v___x_3122_, 0);
lean_inc(v_a_3123_);
lean_dec_ref_known(v___x_3122_, 1);
v___x_3124_ = l_Lean_Meta_Sym_shareCommonInc(v_a_3123_, v___y_3103_, v___y_3104_, v___y_3105_, v___y_3106_, v___y_3107_, v___y_3108_);
if (lean_obj_tag(v___x_3124_) == 0)
{
lean_object* v_a_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; 
v_a_3125_ = lean_ctor_get(v___x_3124_, 0);
lean_inc(v_a_3125_);
lean_dec_ref_known(v___x_3124_, 1);
lean_inc(v___x_3114_);
lean_inc_ref(v___x_3100_);
v___x_3126_ = l_Lean_Expr_app___override(v___x_3100_, v___x_3114_);
v___x_3127_ = lean_box(0);
v___x_3128_ = lean_box(6);
v___x_3129_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3129_, 0, v___x_3127_);
lean_ctor_set(v___x_3129_, 1, v_a_3125_);
lean_ctor_set(v___x_3129_, 2, v___x_3126_);
lean_ctor_set(v___x_3129_, 3, v___x_3128_);
v___x_3130_ = lean_array_push(v_b_3102_, v___x_3129_);
v___x_3131_ = lean_nat_add(v_a_3101_, v___x_3113_);
v___x_3132_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1_spec__4___redArg(v_upperBound_3094_, v___x_3095_, v___x_3096_, v_a_3097_, v___x_3098_, v_a_3099_, v___x_3100_, v___x_3131_, v___x_3130_, v___y_3103_, v___y_3104_, v___y_3105_, v___y_3106_, v___y_3107_, v___y_3108_);
return v___x_3132_;
}
else
{
lean_object* v_a_3133_; lean_object* v___x_3135_; uint8_t v_isShared_3136_; uint8_t v_isSharedCheck_3140_; 
lean_dec_ref(v_b_3102_);
lean_dec_ref(v___x_3100_);
lean_dec_ref(v_a_3099_);
lean_dec_ref(v___x_3098_);
lean_dec_ref(v_a_3097_);
lean_dec(v___x_3096_);
v_a_3133_ = lean_ctor_get(v___x_3124_, 0);
v_isSharedCheck_3140_ = !lean_is_exclusive(v___x_3124_);
if (v_isSharedCheck_3140_ == 0)
{
v___x_3135_ = v___x_3124_;
v_isShared_3136_ = v_isSharedCheck_3140_;
goto v_resetjp_3134_;
}
else
{
lean_inc(v_a_3133_);
lean_dec(v___x_3124_);
v___x_3135_ = lean_box(0);
v_isShared_3136_ = v_isSharedCheck_3140_;
goto v_resetjp_3134_;
}
v_resetjp_3134_:
{
lean_object* v___x_3138_; 
if (v_isShared_3136_ == 0)
{
v___x_3138_ = v___x_3135_;
goto v_reusejp_3137_;
}
else
{
lean_object* v_reuseFailAlloc_3139_; 
v_reuseFailAlloc_3139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3139_, 0, v_a_3133_);
v___x_3138_ = v_reuseFailAlloc_3139_;
goto v_reusejp_3137_;
}
v_reusejp_3137_:
{
return v___x_3138_;
}
}
}
}
else
{
lean_object* v_a_3141_; lean_object* v___x_3143_; uint8_t v_isShared_3144_; uint8_t v_isSharedCheck_3148_; 
lean_dec_ref(v_b_3102_);
lean_dec_ref(v___x_3100_);
lean_dec_ref(v_a_3099_);
lean_dec_ref(v___x_3098_);
lean_dec_ref(v_a_3097_);
lean_dec(v___x_3096_);
v_a_3141_ = lean_ctor_get(v___x_3122_, 0);
v_isSharedCheck_3148_ = !lean_is_exclusive(v___x_3122_);
if (v_isSharedCheck_3148_ == 0)
{
v___x_3143_ = v___x_3122_;
v_isShared_3144_ = v_isSharedCheck_3148_;
goto v_resetjp_3142_;
}
else
{
lean_inc(v_a_3141_);
lean_dec(v___x_3122_);
v___x_3143_ = lean_box(0);
v_isShared_3144_ = v_isSharedCheck_3148_;
goto v_resetjp_3142_;
}
v_resetjp_3142_:
{
lean_object* v___x_3146_; 
if (v_isShared_3144_ == 0)
{
v___x_3146_ = v___x_3143_;
goto v_reusejp_3145_;
}
else
{
lean_object* v_reuseFailAlloc_3147_; 
v_reuseFailAlloc_3147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3147_, 0, v_a_3141_);
v___x_3146_ = v_reuseFailAlloc_3147_;
goto v_reusejp_3145_;
}
v_reusejp_3145_:
{
return v___x_3146_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1___redArg___boxed(lean_object* v_upperBound_3149_, lean_object* v___x_3150_, lean_object* v___x_3151_, lean_object* v_a_3152_, lean_object* v___x_3153_, lean_object* v_a_3154_, lean_object* v___x_3155_, lean_object* v_a_3156_, lean_object* v_b_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_, lean_object* v___y_3160_, lean_object* v___y_3161_, lean_object* v___y_3162_, lean_object* v___y_3163_, lean_object* v___y_3164_){
_start:
{
lean_object* v_res_3165_; 
v_res_3165_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1___redArg(v_upperBound_3149_, v___x_3150_, v___x_3151_, v_a_3152_, v___x_3153_, v_a_3154_, v___x_3155_, v_a_3156_, v_b_3157_, v___y_3158_, v___y_3159_, v___y_3160_, v___y_3161_, v___y_3162_, v___y_3163_);
lean_dec(v___y_3163_);
lean_dec_ref(v___y_3162_);
lean_dec(v___y_3161_);
lean_dec_ref(v___y_3160_);
lean_dec(v___y_3159_);
lean_dec_ref(v___y_3158_);
lean_dec(v_a_3156_);
lean_dec_ref(v___x_3150_);
lean_dec(v_upperBound_3149_);
return v_res_3165_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__2(lean_object* v___x_3168_, uint8_t v_symBreak_3169_, lean_object* v_a_3170_, lean_object* v___x_3171_, lean_object* v___x_3172_, lean_object* v___x_3173_, lean_object* v___x_3174_, lean_object* v___x_3175_, lean_object* v___x_3176_, lean_object* v___x_3177_, lean_object* v___x_3178_, lean_object* v___x_3179_, lean_object* v_a_3180_, lean_object* v_a_3181_, lean_object* v___x_3182_, lean_object* v___x_3183_, lean_object* v_a_3184_, lean_object* v_a_3185_, lean_object* v_a_3186_, lean_object* v___f_3187_, lean_object* v___x_3188_, lean_object* v___x_3189_, lean_object* v___x_3190_, lean_object* v___x_3191_, lean_object* v___f_3192_, lean_object* v_____r_3193_, lean_object* v_facts_3194_, lean_object* v___y_3195_, lean_object* v___y_3196_, lean_object* v___y_3197_, lean_object* v___y_3198_, lean_object* v___y_3199_, lean_object* v___y_3200_){
_start:
{
lean_object* v___y_3203_; lean_object* v_facts_3208_; 
switch(v_symBreak_3169_)
{
case 1:
{
goto v___jp_3246_;
}
case 2:
{
goto v___jp_3246_;
}
default: 
{
lean_dec_ref(v___f_3192_);
v_facts_3208_ = v_facts_3194_;
goto v___jp_3207_;
}
}
v___jp_3202_:
{
lean_object* v___x_3204_; lean_object* v___x_3205_; lean_object* v___x_3206_; 
v___x_3204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3204_, 0, v___y_3203_);
lean_ctor_set(v___x_3204_, 1, v___x_3168_);
v___x_3205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3205_, 0, v___x_3204_);
v___x_3206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3206_, 0, v___x_3205_);
return v___x_3206_;
}
v___jp_3207_:
{
if (v_symBreak_3169_ == 2)
{
uint8_t v___x_3209_; 
v___x_3209_ = lean_nat_dec_eq(v_a_3170_, v___x_3171_);
if (v___x_3209_ == 0)
{
lean_object* v___x_3210_; lean_object* v___x_3211_; lean_object* v___x_3212_; lean_object* v___x_3213_; lean_object* v___x_3214_; lean_object* v___x_3215_; lean_object* v___x_3216_; 
v___x_3210_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__2___closed__0));
v___x_3211_ = l_Lean_Name_mkStr6(v___x_3172_, v___x_3173_, v___x_3174_, v___x_3175_, v___x_3176_, v___x_3210_);
v___x_3212_ = l_Lean_mkConst(v___x_3211_, v___x_3177_);
lean_inc_ref(v___x_3182_);
v___x_3213_ = l_Lean_mkApp8(v___x_3212_, v___x_3178_, v___x_3179_, v_a_3180_, v_a_3181_, v___x_3182_, v___x_3183_, v_a_3184_, v_a_3185_);
lean_inc_ref(v_a_3186_);
v___x_3214_ = l_Lean_Expr_app___override(v_a_3186_, v___x_3182_);
lean_inc(v_a_3170_);
v___x_3215_ = lean_apply_1(v___f_3187_, v_a_3170_);
lean_inc_ref(v___x_3215_);
v___x_3216_ = l_Lean_Meta_mkLt(v___x_3214_, v___x_3215_, v___y_3197_, v___y_3198_, v___y_3199_, v___y_3200_);
if (lean_obj_tag(v___x_3216_) == 0)
{
lean_object* v_a_3217_; lean_object* v___x_3218_; lean_object* v___x_3219_; 
v_a_3217_ = lean_ctor_get(v___x_3216_, 0);
lean_inc(v_a_3217_);
lean_dec_ref_known(v___x_3216_, 1);
v___x_3218_ = lean_nat_add(v_a_3170_, v___x_3188_);
lean_dec(v_a_3170_);
v___x_3219_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1___redArg(v___x_3189_, v___x_3190_, v___x_3191_, v_a_3186_, v___x_3215_, v_a_3217_, v___x_3213_, v___x_3218_, v_facts_3208_, v___y_3195_, v___y_3196_, v___y_3197_, v___y_3198_, v___y_3199_, v___y_3200_);
lean_dec(v___x_3218_);
if (lean_obj_tag(v___x_3219_) == 0)
{
lean_object* v_a_3220_; lean_object* v___x_3222_; uint8_t v_isShared_3223_; uint8_t v_isSharedCheck_3229_; 
v_a_3220_ = lean_ctor_get(v___x_3219_, 0);
v_isSharedCheck_3229_ = !lean_is_exclusive(v___x_3219_);
if (v_isSharedCheck_3229_ == 0)
{
v___x_3222_ = v___x_3219_;
v_isShared_3223_ = v_isSharedCheck_3229_;
goto v_resetjp_3221_;
}
else
{
lean_inc(v_a_3220_);
lean_dec(v___x_3219_);
v___x_3222_ = lean_box(0);
v_isShared_3223_ = v_isSharedCheck_3229_;
goto v_resetjp_3221_;
}
v_resetjp_3221_:
{
lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3227_; 
v___x_3224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3224_, 0, v_a_3220_);
lean_ctor_set(v___x_3224_, 1, v___x_3168_);
v___x_3225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3225_, 0, v___x_3224_);
if (v_isShared_3223_ == 0)
{
lean_ctor_set(v___x_3222_, 0, v___x_3225_);
v___x_3227_ = v___x_3222_;
goto v_reusejp_3226_;
}
else
{
lean_object* v_reuseFailAlloc_3228_; 
v_reuseFailAlloc_3228_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3228_, 0, v___x_3225_);
v___x_3227_ = v_reuseFailAlloc_3228_;
goto v_reusejp_3226_;
}
v_reusejp_3226_:
{
return v___x_3227_;
}
}
}
else
{
lean_object* v_a_3230_; lean_object* v___x_3232_; uint8_t v_isShared_3233_; uint8_t v_isSharedCheck_3237_; 
lean_dec_ref(v___x_3168_);
v_a_3230_ = lean_ctor_get(v___x_3219_, 0);
v_isSharedCheck_3237_ = !lean_is_exclusive(v___x_3219_);
if (v_isSharedCheck_3237_ == 0)
{
v___x_3232_ = v___x_3219_;
v_isShared_3233_ = v_isSharedCheck_3237_;
goto v_resetjp_3231_;
}
else
{
lean_inc(v_a_3230_);
lean_dec(v___x_3219_);
v___x_3232_ = lean_box(0);
v_isShared_3233_ = v_isSharedCheck_3237_;
goto v_resetjp_3231_;
}
v_resetjp_3231_:
{
lean_object* v___x_3235_; 
if (v_isShared_3233_ == 0)
{
v___x_3235_ = v___x_3232_;
goto v_reusejp_3234_;
}
else
{
lean_object* v_reuseFailAlloc_3236_; 
v_reuseFailAlloc_3236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3236_, 0, v_a_3230_);
v___x_3235_ = v_reuseFailAlloc_3236_;
goto v_reusejp_3234_;
}
v_reusejp_3234_:
{
return v___x_3235_;
}
}
}
}
else
{
lean_object* v_a_3238_; lean_object* v___x_3240_; uint8_t v_isShared_3241_; uint8_t v_isSharedCheck_3245_; 
lean_dec_ref(v___x_3215_);
lean_dec_ref(v___x_3213_);
lean_dec_ref(v_facts_3208_);
lean_dec(v___x_3191_);
lean_dec_ref(v_a_3186_);
lean_dec(v_a_3170_);
lean_dec_ref(v___x_3168_);
v_a_3238_ = lean_ctor_get(v___x_3216_, 0);
v_isSharedCheck_3245_ = !lean_is_exclusive(v___x_3216_);
if (v_isSharedCheck_3245_ == 0)
{
v___x_3240_ = v___x_3216_;
v_isShared_3241_ = v_isSharedCheck_3245_;
goto v_resetjp_3239_;
}
else
{
lean_inc(v_a_3238_);
lean_dec(v___x_3216_);
v___x_3240_ = lean_box(0);
v_isShared_3241_ = v_isSharedCheck_3245_;
goto v_resetjp_3239_;
}
v_resetjp_3239_:
{
lean_object* v___x_3243_; 
if (v_isShared_3241_ == 0)
{
v___x_3243_ = v___x_3240_;
goto v_reusejp_3242_;
}
else
{
lean_object* v_reuseFailAlloc_3244_; 
v_reuseFailAlloc_3244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3244_, 0, v_a_3238_);
v___x_3243_ = v_reuseFailAlloc_3244_;
goto v_reusejp_3242_;
}
v_reusejp_3242_:
{
return v___x_3243_;
}
}
}
}
else
{
lean_dec(v___x_3191_);
lean_dec_ref(v___f_3187_);
lean_dec_ref(v_a_3186_);
lean_dec_ref(v_a_3185_);
lean_dec_ref(v_a_3184_);
lean_dec_ref(v___x_3183_);
lean_dec_ref(v___x_3182_);
lean_dec_ref(v_a_3181_);
lean_dec_ref(v_a_3180_);
lean_dec_ref(v___x_3179_);
lean_dec_ref(v___x_3178_);
lean_dec(v___x_3177_);
lean_dec_ref(v___x_3176_);
lean_dec_ref(v___x_3175_);
lean_dec_ref(v___x_3174_);
lean_dec_ref(v___x_3173_);
lean_dec_ref(v___x_3172_);
lean_dec(v_a_3170_);
v___y_3203_ = v_facts_3208_;
goto v___jp_3202_;
}
}
else
{
lean_dec(v___x_3191_);
lean_dec_ref(v___f_3187_);
lean_dec_ref(v_a_3186_);
lean_dec_ref(v_a_3185_);
lean_dec_ref(v_a_3184_);
lean_dec_ref(v___x_3183_);
lean_dec_ref(v___x_3182_);
lean_dec_ref(v_a_3181_);
lean_dec_ref(v_a_3180_);
lean_dec_ref(v___x_3179_);
lean_dec_ref(v___x_3178_);
lean_dec(v___x_3177_);
lean_dec_ref(v___x_3176_);
lean_dec_ref(v___x_3175_);
lean_dec_ref(v___x_3174_);
lean_dec_ref(v___x_3173_);
lean_dec_ref(v___x_3172_);
lean_dec(v_a_3170_);
v___y_3203_ = v_facts_3208_;
goto v___jp_3202_;
}
}
v___jp_3246_:
{
lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; 
lean_inc_ref(v___x_3182_);
lean_inc_ref(v_a_3186_);
v___x_3247_ = l_Lean_Expr_app___override(v_a_3186_, v___x_3182_);
lean_inc_ref(v___f_3187_);
lean_inc(v_a_3170_);
v___x_3248_ = lean_apply_1(v___f_3187_, v_a_3170_);
v___x_3249_ = l_Lean_Meta_mkLE(v___x_3247_, v___x_3248_, v___y_3197_, v___y_3198_, v___y_3199_, v___y_3200_);
if (lean_obj_tag(v___x_3249_) == 0)
{
lean_object* v_a_3250_; lean_object* v___x_3251_; 
v_a_3250_ = lean_ctor_get(v___x_3249_, 0);
lean_inc(v_a_3250_);
lean_dec_ref_known(v___x_3249_, 1);
v___x_3251_ = l_Lean_Meta_Sym_shareCommonInc(v_a_3250_, v___y_3195_, v___y_3196_, v___y_3197_, v___y_3198_, v___y_3199_, v___y_3200_);
if (lean_obj_tag(v___x_3251_) == 0)
{
lean_object* v_a_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; 
v_a_3252_ = lean_ctor_get(v___x_3251_, 0);
lean_inc(v_a_3252_);
lean_dec_ref_known(v___x_3251_, 1);
v___x_3253_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__2___closed__1));
lean_inc_ref(v___x_3176_);
lean_inc_ref(v___x_3175_);
lean_inc_ref(v___x_3174_);
lean_inc_ref(v___x_3173_);
lean_inc_ref(v___x_3172_);
v___x_3254_ = l_Lean_Name_mkStr6(v___x_3172_, v___x_3173_, v___x_3174_, v___x_3175_, v___x_3176_, v___x_3253_);
lean_inc(v___x_3177_);
v___x_3255_ = l_Lean_mkConst(v___x_3254_, v___x_3177_);
lean_inc_ref(v_a_3185_);
lean_inc_ref(v_a_3184_);
lean_inc_ref(v___x_3183_);
lean_inc_ref(v___x_3182_);
lean_inc_ref(v_a_3181_);
lean_inc_ref(v_a_3180_);
lean_inc_ref(v___x_3179_);
lean_inc_ref(v___x_3178_);
v___x_3256_ = l_Lean_mkApp8(v___x_3255_, v___x_3178_, v___x_3179_, v_a_3180_, v_a_3181_, v___x_3182_, v___x_3183_, v_a_3184_, v_a_3185_);
v___x_3257_ = lean_apply_2(v___f_3192_, v_a_3252_, v___x_3256_);
v___x_3258_ = lean_array_push(v_facts_3194_, v___x_3257_);
v_facts_3208_ = v___x_3258_;
goto v___jp_3207_;
}
else
{
lean_object* v_a_3259_; lean_object* v___x_3261_; uint8_t v_isShared_3262_; uint8_t v_isSharedCheck_3266_; 
lean_dec_ref(v_facts_3194_);
lean_dec_ref(v___f_3192_);
lean_dec(v___x_3191_);
lean_dec_ref(v___f_3187_);
lean_dec_ref(v_a_3186_);
lean_dec_ref(v_a_3185_);
lean_dec_ref(v_a_3184_);
lean_dec_ref(v___x_3183_);
lean_dec_ref(v___x_3182_);
lean_dec_ref(v_a_3181_);
lean_dec_ref(v_a_3180_);
lean_dec_ref(v___x_3179_);
lean_dec_ref(v___x_3178_);
lean_dec(v___x_3177_);
lean_dec_ref(v___x_3176_);
lean_dec_ref(v___x_3175_);
lean_dec_ref(v___x_3174_);
lean_dec_ref(v___x_3173_);
lean_dec_ref(v___x_3172_);
lean_dec(v_a_3170_);
lean_dec_ref(v___x_3168_);
v_a_3259_ = lean_ctor_get(v___x_3251_, 0);
v_isSharedCheck_3266_ = !lean_is_exclusive(v___x_3251_);
if (v_isSharedCheck_3266_ == 0)
{
v___x_3261_ = v___x_3251_;
v_isShared_3262_ = v_isSharedCheck_3266_;
goto v_resetjp_3260_;
}
else
{
lean_inc(v_a_3259_);
lean_dec(v___x_3251_);
v___x_3261_ = lean_box(0);
v_isShared_3262_ = v_isSharedCheck_3266_;
goto v_resetjp_3260_;
}
v_resetjp_3260_:
{
lean_object* v___x_3264_; 
if (v_isShared_3262_ == 0)
{
v___x_3264_ = v___x_3261_;
goto v_reusejp_3263_;
}
else
{
lean_object* v_reuseFailAlloc_3265_; 
v_reuseFailAlloc_3265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3265_, 0, v_a_3259_);
v___x_3264_ = v_reuseFailAlloc_3265_;
goto v_reusejp_3263_;
}
v_reusejp_3263_:
{
return v___x_3264_;
}
}
}
}
else
{
lean_object* v_a_3267_; lean_object* v___x_3269_; uint8_t v_isShared_3270_; uint8_t v_isSharedCheck_3274_; 
lean_dec_ref(v_facts_3194_);
lean_dec_ref(v___f_3192_);
lean_dec(v___x_3191_);
lean_dec_ref(v___f_3187_);
lean_dec_ref(v_a_3186_);
lean_dec_ref(v_a_3185_);
lean_dec_ref(v_a_3184_);
lean_dec_ref(v___x_3183_);
lean_dec_ref(v___x_3182_);
lean_dec_ref(v_a_3181_);
lean_dec_ref(v_a_3180_);
lean_dec_ref(v___x_3179_);
lean_dec_ref(v___x_3178_);
lean_dec(v___x_3177_);
lean_dec_ref(v___x_3176_);
lean_dec_ref(v___x_3175_);
lean_dec_ref(v___x_3174_);
lean_dec_ref(v___x_3173_);
lean_dec_ref(v___x_3172_);
lean_dec(v_a_3170_);
lean_dec_ref(v___x_3168_);
v_a_3267_ = lean_ctor_get(v___x_3249_, 0);
v_isSharedCheck_3274_ = !lean_is_exclusive(v___x_3249_);
if (v_isSharedCheck_3274_ == 0)
{
v___x_3269_ = v___x_3249_;
v_isShared_3270_ = v_isSharedCheck_3274_;
goto v_resetjp_3268_;
}
else
{
lean_inc(v_a_3267_);
lean_dec(v___x_3249_);
v___x_3269_ = lean_box(0);
v_isShared_3270_ = v_isSharedCheck_3274_;
goto v_resetjp_3268_;
}
v_resetjp_3268_:
{
lean_object* v___x_3272_; 
if (v_isShared_3270_ == 0)
{
v___x_3272_ = v___x_3269_;
goto v_reusejp_3271_;
}
else
{
lean_object* v_reuseFailAlloc_3273_; 
v_reuseFailAlloc_3273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3273_, 0, v_a_3267_);
v___x_3272_ = v_reuseFailAlloc_3273_;
goto v_reusejp_3271_;
}
v_reusejp_3271_:
{
return v___x_3272_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__2___boxed(lean_object** _args){
lean_object* v___x_3275_ = _args[0];
lean_object* v_symBreak_3276_ = _args[1];
lean_object* v_a_3277_ = _args[2];
lean_object* v___x_3278_ = _args[3];
lean_object* v___x_3279_ = _args[4];
lean_object* v___x_3280_ = _args[5];
lean_object* v___x_3281_ = _args[6];
lean_object* v___x_3282_ = _args[7];
lean_object* v___x_3283_ = _args[8];
lean_object* v___x_3284_ = _args[9];
lean_object* v___x_3285_ = _args[10];
lean_object* v___x_3286_ = _args[11];
lean_object* v_a_3287_ = _args[12];
lean_object* v_a_3288_ = _args[13];
lean_object* v___x_3289_ = _args[14];
lean_object* v___x_3290_ = _args[15];
lean_object* v_a_3291_ = _args[16];
lean_object* v_a_3292_ = _args[17];
lean_object* v_a_3293_ = _args[18];
lean_object* v___f_3294_ = _args[19];
lean_object* v___x_3295_ = _args[20];
lean_object* v___x_3296_ = _args[21];
lean_object* v___x_3297_ = _args[22];
lean_object* v___x_3298_ = _args[23];
lean_object* v___f_3299_ = _args[24];
lean_object* v_____r_3300_ = _args[25];
lean_object* v_facts_3301_ = _args[26];
lean_object* v___y_3302_ = _args[27];
lean_object* v___y_3303_ = _args[28];
lean_object* v___y_3304_ = _args[29];
lean_object* v___y_3305_ = _args[30];
lean_object* v___y_3306_ = _args[31];
lean_object* v___y_3307_ = _args[32];
lean_object* v___y_3308_ = _args[33];
_start:
{
uint8_t v_symBreak_boxed_3309_; lean_object* v_res_3310_; 
v_symBreak_boxed_3309_ = lean_unbox(v_symBreak_3276_);
v_res_3310_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__2(v___x_3275_, v_symBreak_boxed_3309_, v_a_3277_, v___x_3278_, v___x_3279_, v___x_3280_, v___x_3281_, v___x_3282_, v___x_3283_, v___x_3284_, v___x_3285_, v___x_3286_, v_a_3287_, v_a_3288_, v___x_3289_, v___x_3290_, v_a_3291_, v_a_3292_, v_a_3293_, v___f_3294_, v___x_3295_, v___x_3296_, v___x_3297_, v___x_3298_, v___f_3299_, v_____r_3300_, v_facts_3301_, v___y_3302_, v___y_3303_, v___y_3304_, v___y_3305_, v___y_3306_, v___y_3307_);
lean_dec(v___y_3307_);
lean_dec_ref(v___y_3306_);
lean_dec(v___y_3305_);
lean_dec_ref(v___y_3304_);
lean_dec(v___y_3303_);
lean_dec_ref(v___y_3302_);
lean_dec_ref(v___x_3297_);
lean_dec(v___x_3296_);
lean_dec(v___x_3295_);
lean_dec(v___x_3278_);
return v_res_3310_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg(lean_object* v_upperBound_3328_, lean_object* v___x_3329_, lean_object* v___x_3330_, lean_object* v___x_3331_, lean_object* v___x_3332_, lean_object* v_a_3333_, uint8_t v_symBreak_3334_, lean_object* v___x_3335_, lean_object* v_a_3336_, lean_object* v_a_3337_, lean_object* v___x_3338_, lean_object* v___x_3339_, lean_object* v_a_3340_, lean_object* v_b_3341_, lean_object* v___y_3342_, lean_object* v___y_3343_, lean_object* v___y_3344_, lean_object* v___y_3345_, lean_object* v___y_3346_, lean_object* v___y_3347_){
_start:
{
uint8_t v___x_3349_; 
v___x_3349_ = lean_nat_dec_lt(v_a_3340_, v_upperBound_3328_);
if (v___x_3349_ == 0)
{
lean_object* v___x_3350_; 
lean_dec(v_a_3340_);
lean_dec(v___x_3338_);
lean_dec_ref(v_a_3337_);
lean_dec_ref(v_a_3336_);
lean_dec_ref(v___x_3335_);
lean_dec_ref(v_a_3333_);
lean_dec_ref(v___x_3332_);
lean_dec(v___x_3331_);
lean_dec_ref(v___x_3330_);
v___x_3350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3350_, 0, v_b_3341_);
return v___x_3350_;
}
else
{
lean_object* v_fst_3351_; lean_object* v_snd_3352_; lean_object* v___f_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; lean_object* v___f_3361_; lean_object* v___x_3362_; lean_object* v___y_3364_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; 
v_fst_3351_ = lean_ctor_get(v_b_3341_, 0);
lean_inc(v_fst_3351_);
v_snd_3352_ = lean_ctor_get(v_b_3341_, 1);
lean_inc(v_snd_3352_);
lean_dec_ref(v_b_3341_);
v___f_3353_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__0));
v___x_3354_ = l_Lean_instInhabitedExpr;
v___x_3355_ = lean_unsigned_to_nat(0u);
v___x_3356_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__1));
v___x_3357_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__2));
v___x_3358_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__3));
v___x_3359_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__10));
v___x_3360_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__11));
lean_inc(v___x_3338_);
v___f_3361_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_3361_, 0, v___x_3338_);
lean_closure_set(v___f_3361_, 1, v___x_3360_);
v___x_3362_ = lean_unsigned_to_nat(1u);
v___x_3385_ = lean_array_get_borrowed(v___x_3354_, v___x_3329_, v_a_3340_);
lean_inc(v_a_3340_);
v___x_3386_ = l_Lean_mkNatLit(v_a_3340_);
lean_inc_ref(v___x_3330_);
lean_inc_ref(v___x_3386_);
v___x_3387_ = l_Lean_Meta_mkLt(v___x_3386_, v___x_3330_, v___y_3344_, v___y_3345_, v___y_3346_, v___y_3347_);
if (lean_obj_tag(v___x_3387_) == 0)
{
lean_object* v_a_3388_; lean_object* v___x_3389_; 
v_a_3388_ = lean_ctor_get(v___x_3387_, 0);
lean_inc(v_a_3388_);
lean_dec_ref_known(v___x_3387_, 1);
v___x_3389_ = l_Lean_Meta_mkDecideProof(v_a_3388_, v___y_3344_, v___y_3345_, v___y_3346_, v___y_3347_);
if (lean_obj_tag(v___x_3389_) == 0)
{
lean_object* v_a_3390_; lean_object* v___x_3391_; 
v_a_3390_ = lean_ctor_get(v___x_3389_, 0);
lean_inc(v_a_3390_);
lean_dec_ref_known(v___x_3389_, 1);
lean_inc(v___x_3385_);
v___x_3391_ = l_Lean_Meta_mkEqRefl(v___x_3385_, v___y_3344_, v___y_3345_, v___y_3346_, v___y_3347_);
if (lean_obj_tag(v___x_3391_) == 0)
{
lean_object* v_a_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; 
v_a_3392_ = lean_ctor_get(v___x_3391_, 0);
lean_inc(v_a_3392_);
lean_dec_ref_known(v___x_3391_, 1);
v___x_3393_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__3));
v___x_3394_ = lean_mk_empty_array_with_capacity(v___x_3362_);
v___x_3395_ = lean_array_push(v___x_3394_, v_a_3392_);
v___x_3396_ = l_Lean_Meta_mkAppM(v___x_3393_, v___x_3395_, v___y_3344_, v___y_3345_, v___y_3346_, v___y_3347_);
if (lean_obj_tag(v___x_3396_) == 0)
{
lean_object* v_a_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; 
v_a_3397_ = lean_ctor_get(v___x_3396_, 0);
lean_inc_n(v_a_3397_, 2);
lean_dec_ref_known(v___x_3396_, 1);
v___x_3398_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__5));
lean_inc(v___x_3331_);
v___x_3399_ = l_Lean_mkConst(v___x_3398_, v___x_3331_);
lean_inc_n(v___x_3385_, 2);
lean_inc(v_a_3390_);
lean_inc_ref(v___x_3386_);
lean_inc_ref(v_a_3333_);
lean_inc_ref(v___x_3332_);
v___x_3400_ = l_Lean_mkApp6(v___x_3399_, v___x_3332_, v_a_3333_, v___x_3386_, v_a_3390_, v___x_3385_, v_a_3397_);
lean_inc_ref(v___x_3400_);
v___x_3401_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified_spec__0___redArg(v_snd_3352_, v___x_3385_, v___x_3400_);
if (v_symBreak_3334_ == 0)
{
lean_object* v___x_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; 
lean_inc(v___x_3385_);
lean_inc_ref(v_a_3337_);
v___x_3402_ = l_Lean_Expr_app___override(v_a_3337_, v___x_3385_);
v___x_3403_ = lean_array_get_size(v___x_3329_);
lean_inc(v___x_3338_);
v___x_3404_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__1(v___x_3338_, v___x_3360_, v___x_3403_);
v___x_3405_ = l_Lean_Meta_mkLt(v___x_3402_, v___x_3404_, v___y_3344_, v___y_3345_, v___y_3346_, v___y_3347_);
if (lean_obj_tag(v___x_3405_) == 0)
{
lean_object* v_a_3406_; lean_object* v___x_3407_; 
v_a_3406_ = lean_ctor_get(v___x_3405_, 0);
lean_inc(v_a_3406_);
lean_dec_ref_known(v___x_3405_, 1);
v___x_3407_ = l_Lean_Meta_Sym_shareCommonInc(v_a_3406_, v___y_3342_, v___y_3343_, v___y_3344_, v___y_3345_, v___y_3346_, v___y_3347_);
if (lean_obj_tag(v___x_3407_) == 0)
{
lean_object* v_a_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; 
v_a_3408_ = lean_ctor_get(v___x_3407_, 0);
lean_inc(v_a_3408_);
lean_dec_ref_known(v___x_3407_, 1);
v___x_3409_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___closed__7));
lean_inc_n(v___x_3331_, 2);
v___x_3410_ = l_Lean_mkConst(v___x_3409_, v___x_3331_);
lean_inc_n(v___x_3385_, 2);
lean_inc_ref_n(v_a_3336_, 2);
lean_inc_ref_n(v_a_3333_, 2);
lean_inc_ref_n(v___x_3335_, 2);
lean_inc_ref_n(v___x_3332_, 2);
v___x_3411_ = l_Lean_mkApp6(v___x_3410_, v___x_3332_, v___x_3335_, v_a_3333_, v_a_3336_, v___x_3385_, v___x_3400_);
v___x_3412_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__0(v_a_3408_, v___x_3411_);
v___x_3413_ = lean_array_push(v_fst_3351_, v___x_3412_);
v___x_3414_ = lean_box(0);
lean_inc(v___x_3338_);
lean_inc_ref(v_a_3337_);
lean_inc(v_a_3340_);
v___x_3415_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__2(v___x_3401_, v_symBreak_3334_, v_a_3340_, v___x_3355_, v___x_3356_, v___x_3357_, v___x_3358_, v___x_3359_, v___x_3360_, v___x_3331_, v___x_3332_, v___x_3335_, v_a_3333_, v_a_3336_, v___x_3385_, v___x_3386_, v_a_3390_, v_a_3397_, v_a_3337_, v___f_3361_, v___x_3362_, v___x_3339_, v___x_3329_, v___x_3338_, v___f_3353_, v___x_3414_, v___x_3413_, v___y_3342_, v___y_3343_, v___y_3344_, v___y_3345_, v___y_3346_, v___y_3347_);
v___y_3364_ = v___x_3415_;
goto v___jp_3363_;
}
else
{
lean_object* v_a_3416_; lean_object* v___x_3418_; uint8_t v_isShared_3419_; uint8_t v_isSharedCheck_3423_; 
lean_dec_ref(v___x_3401_);
lean_dec_ref(v___x_3400_);
lean_dec(v_a_3397_);
lean_dec(v_a_3390_);
lean_dec_ref(v___x_3386_);
lean_dec_ref(v___f_3361_);
lean_dec(v_fst_3351_);
lean_dec(v_a_3340_);
lean_dec(v___x_3338_);
lean_dec_ref(v_a_3337_);
lean_dec_ref(v_a_3336_);
lean_dec_ref(v___x_3335_);
lean_dec_ref(v_a_3333_);
lean_dec_ref(v___x_3332_);
lean_dec(v___x_3331_);
lean_dec_ref(v___x_3330_);
v_a_3416_ = lean_ctor_get(v___x_3407_, 0);
v_isSharedCheck_3423_ = !lean_is_exclusive(v___x_3407_);
if (v_isSharedCheck_3423_ == 0)
{
v___x_3418_ = v___x_3407_;
v_isShared_3419_ = v_isSharedCheck_3423_;
goto v_resetjp_3417_;
}
else
{
lean_inc(v_a_3416_);
lean_dec(v___x_3407_);
v___x_3418_ = lean_box(0);
v_isShared_3419_ = v_isSharedCheck_3423_;
goto v_resetjp_3417_;
}
v_resetjp_3417_:
{
lean_object* v___x_3421_; 
if (v_isShared_3419_ == 0)
{
v___x_3421_ = v___x_3418_;
goto v_reusejp_3420_;
}
else
{
lean_object* v_reuseFailAlloc_3422_; 
v_reuseFailAlloc_3422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3422_, 0, v_a_3416_);
v___x_3421_ = v_reuseFailAlloc_3422_;
goto v_reusejp_3420_;
}
v_reusejp_3420_:
{
return v___x_3421_;
}
}
}
}
else
{
lean_object* v_a_3424_; lean_object* v___x_3426_; uint8_t v_isShared_3427_; uint8_t v_isSharedCheck_3431_; 
lean_dec_ref(v___x_3401_);
lean_dec_ref(v___x_3400_);
lean_dec(v_a_3397_);
lean_dec(v_a_3390_);
lean_dec_ref(v___x_3386_);
lean_dec_ref(v___f_3361_);
lean_dec(v_fst_3351_);
lean_dec(v_a_3340_);
lean_dec(v___x_3338_);
lean_dec_ref(v_a_3337_);
lean_dec_ref(v_a_3336_);
lean_dec_ref(v___x_3335_);
lean_dec_ref(v_a_3333_);
lean_dec_ref(v___x_3332_);
lean_dec(v___x_3331_);
lean_dec_ref(v___x_3330_);
v_a_3424_ = lean_ctor_get(v___x_3405_, 0);
v_isSharedCheck_3431_ = !lean_is_exclusive(v___x_3405_);
if (v_isSharedCheck_3431_ == 0)
{
v___x_3426_ = v___x_3405_;
v_isShared_3427_ = v_isSharedCheck_3431_;
goto v_resetjp_3425_;
}
else
{
lean_inc(v_a_3424_);
lean_dec(v___x_3405_);
v___x_3426_ = lean_box(0);
v_isShared_3427_ = v_isSharedCheck_3431_;
goto v_resetjp_3425_;
}
v_resetjp_3425_:
{
lean_object* v___x_3429_; 
if (v_isShared_3427_ == 0)
{
v___x_3429_ = v___x_3426_;
goto v_reusejp_3428_;
}
else
{
lean_object* v_reuseFailAlloc_3430_; 
v_reuseFailAlloc_3430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3430_, 0, v_a_3424_);
v___x_3429_ = v_reuseFailAlloc_3430_;
goto v_reusejp_3428_;
}
v_reusejp_3428_:
{
return v___x_3429_;
}
}
}
}
else
{
lean_object* v___x_3432_; lean_object* v___x_3433_; 
lean_dec_ref(v___x_3400_);
v___x_3432_ = lean_box(0);
lean_inc(v___x_3338_);
lean_inc_ref(v_a_3337_);
lean_inc(v___x_3385_);
lean_inc_ref(v_a_3336_);
lean_inc_ref(v_a_3333_);
lean_inc_ref(v___x_3335_);
lean_inc_ref(v___x_3332_);
lean_inc(v___x_3331_);
lean_inc(v_a_3340_);
v___x_3433_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___lam__2(v___x_3401_, v_symBreak_3334_, v_a_3340_, v___x_3355_, v___x_3356_, v___x_3357_, v___x_3358_, v___x_3359_, v___x_3360_, v___x_3331_, v___x_3332_, v___x_3335_, v_a_3333_, v_a_3336_, v___x_3385_, v___x_3386_, v_a_3390_, v_a_3397_, v_a_3337_, v___f_3361_, v___x_3362_, v___x_3339_, v___x_3329_, v___x_3338_, v___f_3353_, v___x_3432_, v_fst_3351_, v___y_3342_, v___y_3343_, v___y_3344_, v___y_3345_, v___y_3346_, v___y_3347_);
v___y_3364_ = v___x_3433_;
goto v___jp_3363_;
}
}
else
{
lean_object* v_a_3434_; lean_object* v___x_3436_; uint8_t v_isShared_3437_; uint8_t v_isSharedCheck_3441_; 
lean_dec(v_a_3390_);
lean_dec_ref(v___x_3386_);
lean_dec_ref(v___f_3361_);
lean_dec(v_snd_3352_);
lean_dec(v_fst_3351_);
lean_dec(v_a_3340_);
lean_dec(v___x_3338_);
lean_dec_ref(v_a_3337_);
lean_dec_ref(v_a_3336_);
lean_dec_ref(v___x_3335_);
lean_dec_ref(v_a_3333_);
lean_dec_ref(v___x_3332_);
lean_dec(v___x_3331_);
lean_dec_ref(v___x_3330_);
v_a_3434_ = lean_ctor_get(v___x_3396_, 0);
v_isSharedCheck_3441_ = !lean_is_exclusive(v___x_3396_);
if (v_isSharedCheck_3441_ == 0)
{
v___x_3436_ = v___x_3396_;
v_isShared_3437_ = v_isSharedCheck_3441_;
goto v_resetjp_3435_;
}
else
{
lean_inc(v_a_3434_);
lean_dec(v___x_3396_);
v___x_3436_ = lean_box(0);
v_isShared_3437_ = v_isSharedCheck_3441_;
goto v_resetjp_3435_;
}
v_resetjp_3435_:
{
lean_object* v___x_3439_; 
if (v_isShared_3437_ == 0)
{
v___x_3439_ = v___x_3436_;
goto v_reusejp_3438_;
}
else
{
lean_object* v_reuseFailAlloc_3440_; 
v_reuseFailAlloc_3440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3440_, 0, v_a_3434_);
v___x_3439_ = v_reuseFailAlloc_3440_;
goto v_reusejp_3438_;
}
v_reusejp_3438_:
{
return v___x_3439_;
}
}
}
}
else
{
lean_object* v_a_3442_; lean_object* v___x_3444_; uint8_t v_isShared_3445_; uint8_t v_isSharedCheck_3449_; 
lean_dec(v_a_3390_);
lean_dec_ref(v___x_3386_);
lean_dec_ref(v___f_3361_);
lean_dec(v_snd_3352_);
lean_dec(v_fst_3351_);
lean_dec(v_a_3340_);
lean_dec(v___x_3338_);
lean_dec_ref(v_a_3337_);
lean_dec_ref(v_a_3336_);
lean_dec_ref(v___x_3335_);
lean_dec_ref(v_a_3333_);
lean_dec_ref(v___x_3332_);
lean_dec(v___x_3331_);
lean_dec_ref(v___x_3330_);
v_a_3442_ = lean_ctor_get(v___x_3391_, 0);
v_isSharedCheck_3449_ = !lean_is_exclusive(v___x_3391_);
if (v_isSharedCheck_3449_ == 0)
{
v___x_3444_ = v___x_3391_;
v_isShared_3445_ = v_isSharedCheck_3449_;
goto v_resetjp_3443_;
}
else
{
lean_inc(v_a_3442_);
lean_dec(v___x_3391_);
v___x_3444_ = lean_box(0);
v_isShared_3445_ = v_isSharedCheck_3449_;
goto v_resetjp_3443_;
}
v_resetjp_3443_:
{
lean_object* v___x_3447_; 
if (v_isShared_3445_ == 0)
{
v___x_3447_ = v___x_3444_;
goto v_reusejp_3446_;
}
else
{
lean_object* v_reuseFailAlloc_3448_; 
v_reuseFailAlloc_3448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3448_, 0, v_a_3442_);
v___x_3447_ = v_reuseFailAlloc_3448_;
goto v_reusejp_3446_;
}
v_reusejp_3446_:
{
return v___x_3447_;
}
}
}
}
else
{
lean_object* v_a_3450_; lean_object* v___x_3452_; uint8_t v_isShared_3453_; uint8_t v_isSharedCheck_3457_; 
lean_dec_ref(v___x_3386_);
lean_dec_ref(v___f_3361_);
lean_dec(v_snd_3352_);
lean_dec(v_fst_3351_);
lean_dec(v_a_3340_);
lean_dec(v___x_3338_);
lean_dec_ref(v_a_3337_);
lean_dec_ref(v_a_3336_);
lean_dec_ref(v___x_3335_);
lean_dec_ref(v_a_3333_);
lean_dec_ref(v___x_3332_);
lean_dec(v___x_3331_);
lean_dec_ref(v___x_3330_);
v_a_3450_ = lean_ctor_get(v___x_3389_, 0);
v_isSharedCheck_3457_ = !lean_is_exclusive(v___x_3389_);
if (v_isSharedCheck_3457_ == 0)
{
v___x_3452_ = v___x_3389_;
v_isShared_3453_ = v_isSharedCheck_3457_;
goto v_resetjp_3451_;
}
else
{
lean_inc(v_a_3450_);
lean_dec(v___x_3389_);
v___x_3452_ = lean_box(0);
v_isShared_3453_ = v_isSharedCheck_3457_;
goto v_resetjp_3451_;
}
v_resetjp_3451_:
{
lean_object* v___x_3455_; 
if (v_isShared_3453_ == 0)
{
v___x_3455_ = v___x_3452_;
goto v_reusejp_3454_;
}
else
{
lean_object* v_reuseFailAlloc_3456_; 
v_reuseFailAlloc_3456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3456_, 0, v_a_3450_);
v___x_3455_ = v_reuseFailAlloc_3456_;
goto v_reusejp_3454_;
}
v_reusejp_3454_:
{
return v___x_3455_;
}
}
}
}
else
{
lean_object* v_a_3458_; lean_object* v___x_3460_; uint8_t v_isShared_3461_; uint8_t v_isSharedCheck_3465_; 
lean_dec_ref(v___x_3386_);
lean_dec_ref(v___f_3361_);
lean_dec(v_snd_3352_);
lean_dec(v_fst_3351_);
lean_dec(v_a_3340_);
lean_dec(v___x_3338_);
lean_dec_ref(v_a_3337_);
lean_dec_ref(v_a_3336_);
lean_dec_ref(v___x_3335_);
lean_dec_ref(v_a_3333_);
lean_dec_ref(v___x_3332_);
lean_dec(v___x_3331_);
lean_dec_ref(v___x_3330_);
v_a_3458_ = lean_ctor_get(v___x_3387_, 0);
v_isSharedCheck_3465_ = !lean_is_exclusive(v___x_3387_);
if (v_isSharedCheck_3465_ == 0)
{
v___x_3460_ = v___x_3387_;
v_isShared_3461_ = v_isSharedCheck_3465_;
goto v_resetjp_3459_;
}
else
{
lean_inc(v_a_3458_);
lean_dec(v___x_3387_);
v___x_3460_ = lean_box(0);
v_isShared_3461_ = v_isSharedCheck_3465_;
goto v_resetjp_3459_;
}
v_resetjp_3459_:
{
lean_object* v___x_3463_; 
if (v_isShared_3461_ == 0)
{
v___x_3463_ = v___x_3460_;
goto v_reusejp_3462_;
}
else
{
lean_object* v_reuseFailAlloc_3464_; 
v_reuseFailAlloc_3464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3464_, 0, v_a_3458_);
v___x_3463_ = v_reuseFailAlloc_3464_;
goto v_reusejp_3462_;
}
v_reusejp_3462_:
{
return v___x_3463_;
}
}
}
v___jp_3363_:
{
if (lean_obj_tag(v___y_3364_) == 0)
{
lean_object* v_a_3365_; lean_object* v___x_3367_; uint8_t v_isShared_3368_; uint8_t v_isSharedCheck_3376_; 
v_a_3365_ = lean_ctor_get(v___y_3364_, 0);
v_isSharedCheck_3376_ = !lean_is_exclusive(v___y_3364_);
if (v_isSharedCheck_3376_ == 0)
{
v___x_3367_ = v___y_3364_;
v_isShared_3368_ = v_isSharedCheck_3376_;
goto v_resetjp_3366_;
}
else
{
lean_inc(v_a_3365_);
lean_dec(v___y_3364_);
v___x_3367_ = lean_box(0);
v_isShared_3368_ = v_isSharedCheck_3376_;
goto v_resetjp_3366_;
}
v_resetjp_3366_:
{
if (lean_obj_tag(v_a_3365_) == 0)
{
lean_object* v_a_3369_; lean_object* v___x_3371_; 
lean_dec(v_a_3340_);
lean_dec(v___x_3338_);
lean_dec_ref(v_a_3337_);
lean_dec_ref(v_a_3336_);
lean_dec_ref(v___x_3335_);
lean_dec_ref(v_a_3333_);
lean_dec_ref(v___x_3332_);
lean_dec(v___x_3331_);
lean_dec_ref(v___x_3330_);
v_a_3369_ = lean_ctor_get(v_a_3365_, 0);
lean_inc(v_a_3369_);
lean_dec_ref_known(v_a_3365_, 1);
if (v_isShared_3368_ == 0)
{
lean_ctor_set(v___x_3367_, 0, v_a_3369_);
v___x_3371_ = v___x_3367_;
goto v_reusejp_3370_;
}
else
{
lean_object* v_reuseFailAlloc_3372_; 
v_reuseFailAlloc_3372_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3372_, 0, v_a_3369_);
v___x_3371_ = v_reuseFailAlloc_3372_;
goto v_reusejp_3370_;
}
v_reusejp_3370_:
{
return v___x_3371_;
}
}
else
{
lean_object* v_a_3373_; lean_object* v___x_3374_; 
lean_del_object(v___x_3367_);
v_a_3373_ = lean_ctor_get(v_a_3365_, 0);
lean_inc(v_a_3373_);
lean_dec_ref_known(v_a_3365_, 1);
v___x_3374_ = lean_nat_add(v_a_3340_, v___x_3362_);
lean_dec(v_a_3340_);
v_a_3340_ = v___x_3374_;
v_b_3341_ = v_a_3373_;
goto _start;
}
}
}
else
{
lean_object* v_a_3377_; lean_object* v___x_3379_; uint8_t v_isShared_3380_; uint8_t v_isSharedCheck_3384_; 
lean_dec(v_a_3340_);
lean_dec(v___x_3338_);
lean_dec_ref(v_a_3337_);
lean_dec_ref(v_a_3336_);
lean_dec_ref(v___x_3335_);
lean_dec_ref(v_a_3333_);
lean_dec_ref(v___x_3332_);
lean_dec(v___x_3331_);
lean_dec_ref(v___x_3330_);
v_a_3377_ = lean_ctor_get(v___y_3364_, 0);
v_isSharedCheck_3384_ = !lean_is_exclusive(v___y_3364_);
if (v_isSharedCheck_3384_ == 0)
{
v___x_3379_ = v___y_3364_;
v_isShared_3380_ = v_isSharedCheck_3384_;
goto v_resetjp_3378_;
}
else
{
lean_inc(v_a_3377_);
lean_dec(v___y_3364_);
v___x_3379_ = lean_box(0);
v_isShared_3380_ = v_isSharedCheck_3384_;
goto v_resetjp_3378_;
}
v_resetjp_3378_:
{
lean_object* v___x_3382_; 
if (v_isShared_3380_ == 0)
{
v___x_3382_ = v___x_3379_;
goto v_reusejp_3381_;
}
else
{
lean_object* v_reuseFailAlloc_3383_; 
v_reuseFailAlloc_3383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3383_, 0, v_a_3377_);
v___x_3382_ = v_reuseFailAlloc_3383_;
goto v_reusejp_3381_;
}
v_reusejp_3381_:
{
return v___x_3382_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg___boxed(lean_object** _args){
lean_object* v_upperBound_3466_ = _args[0];
lean_object* v___x_3467_ = _args[1];
lean_object* v___x_3468_ = _args[2];
lean_object* v___x_3469_ = _args[3];
lean_object* v___x_3470_ = _args[4];
lean_object* v_a_3471_ = _args[5];
lean_object* v_symBreak_3472_ = _args[6];
lean_object* v___x_3473_ = _args[7];
lean_object* v_a_3474_ = _args[8];
lean_object* v_a_3475_ = _args[9];
lean_object* v___x_3476_ = _args[10];
lean_object* v___x_3477_ = _args[11];
lean_object* v_a_3478_ = _args[12];
lean_object* v_b_3479_ = _args[13];
lean_object* v___y_3480_ = _args[14];
lean_object* v___y_3481_ = _args[15];
lean_object* v___y_3482_ = _args[16];
lean_object* v___y_3483_ = _args[17];
lean_object* v___y_3484_ = _args[18];
lean_object* v___y_3485_ = _args[19];
lean_object* v___y_3486_ = _args[20];
_start:
{
uint8_t v_symBreak_boxed_3487_; lean_object* v_res_3488_; 
v_symBreak_boxed_3487_ = lean_unbox(v_symBreak_3472_);
v_res_3488_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg(v_upperBound_3466_, v___x_3467_, v___x_3468_, v___x_3469_, v___x_3470_, v_a_3471_, v_symBreak_boxed_3487_, v___x_3473_, v_a_3474_, v_a_3475_, v___x_3476_, v___x_3477_, v_a_3478_, v_b_3479_, v___y_3480_, v___y_3481_, v___y_3482_, v___y_3483_, v___y_3484_, v___y_3485_);
lean_dec(v___y_3485_);
lean_dec_ref(v___y_3484_);
lean_dec(v___y_3483_);
lean_dec_ref(v___y_3482_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3480_);
lean_dec(v___x_3477_);
lean_dec_ref(v___x_3467_);
lean_dec(v_upperBound_3466_);
return v_res_3488_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__2___redArg(lean_object* v_a_3489_, lean_object* v_b_3490_, lean_object* v_x_3491_){
_start:
{
if (lean_obj_tag(v_x_3491_) == 0)
{
lean_dec(v_b_3490_);
lean_dec(v_a_3489_);
return v_x_3491_;
}
else
{
lean_object* v_key_3492_; lean_object* v_value_3493_; lean_object* v_tail_3494_; lean_object* v___x_3496_; uint8_t v_isShared_3497_; uint8_t v_isSharedCheck_3506_; 
v_key_3492_ = lean_ctor_get(v_x_3491_, 0);
v_value_3493_ = lean_ctor_get(v_x_3491_, 1);
v_tail_3494_ = lean_ctor_get(v_x_3491_, 2);
v_isSharedCheck_3506_ = !lean_is_exclusive(v_x_3491_);
if (v_isSharedCheck_3506_ == 0)
{
v___x_3496_ = v_x_3491_;
v_isShared_3497_ = v_isSharedCheck_3506_;
goto v_resetjp_3495_;
}
else
{
lean_inc(v_tail_3494_);
lean_inc(v_value_3493_);
lean_inc(v_key_3492_);
lean_dec(v_x_3491_);
v___x_3496_ = lean_box(0);
v_isShared_3497_ = v_isSharedCheck_3506_;
goto v_resetjp_3495_;
}
v_resetjp_3495_:
{
uint8_t v___x_3498_; 
v___x_3498_ = lean_nat_dec_eq(v_key_3492_, v_a_3489_);
if (v___x_3498_ == 0)
{
lean_object* v___x_3499_; lean_object* v___x_3501_; 
v___x_3499_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__2___redArg(v_a_3489_, v_b_3490_, v_tail_3494_);
if (v_isShared_3497_ == 0)
{
lean_ctor_set(v___x_3496_, 2, v___x_3499_);
v___x_3501_ = v___x_3496_;
goto v_reusejp_3500_;
}
else
{
lean_object* v_reuseFailAlloc_3502_; 
v_reuseFailAlloc_3502_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3502_, 0, v_key_3492_);
lean_ctor_set(v_reuseFailAlloc_3502_, 1, v_value_3493_);
lean_ctor_set(v_reuseFailAlloc_3502_, 2, v___x_3499_);
v___x_3501_ = v_reuseFailAlloc_3502_;
goto v_reusejp_3500_;
}
v_reusejp_3500_:
{
return v___x_3501_;
}
}
else
{
lean_object* v___x_3504_; 
lean_dec(v_value_3493_);
lean_dec(v_key_3492_);
if (v_isShared_3497_ == 0)
{
lean_ctor_set(v___x_3496_, 1, v_b_3490_);
lean_ctor_set(v___x_3496_, 0, v_a_3489_);
v___x_3504_ = v___x_3496_;
goto v_reusejp_3503_;
}
else
{
lean_object* v_reuseFailAlloc_3505_; 
v_reuseFailAlloc_3505_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3505_, 0, v_a_3489_);
lean_ctor_set(v_reuseFailAlloc_3505_, 1, v_b_3490_);
lean_ctor_set(v_reuseFailAlloc_3505_, 2, v_tail_3494_);
v___x_3504_ = v_reuseFailAlloc_3505_;
goto v_reusejp_3503_;
}
v_reusejp_3503_:
{
return v___x_3504_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__0___redArg(lean_object* v_a_3507_, lean_object* v_x_3508_){
_start:
{
if (lean_obj_tag(v_x_3508_) == 0)
{
uint8_t v___x_3509_; 
v___x_3509_ = 0;
return v___x_3509_;
}
else
{
lean_object* v_key_3510_; lean_object* v_tail_3511_; uint8_t v___x_3512_; 
v_key_3510_ = lean_ctor_get(v_x_3508_, 0);
v_tail_3511_ = lean_ctor_get(v_x_3508_, 2);
v___x_3512_ = lean_nat_dec_eq(v_key_3510_, v_a_3507_);
if (v___x_3512_ == 0)
{
v_x_3508_ = v_tail_3511_;
goto _start;
}
else
{
return v___x_3512_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__0___redArg___boxed(lean_object* v_a_3514_, lean_object* v_x_3515_){
_start:
{
uint8_t v_res_3516_; lean_object* v_r_3517_; 
v_res_3516_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__0___redArg(v_a_3514_, v_x_3515_);
lean_dec(v_x_3515_);
lean_dec(v_a_3514_);
v_r_3517_ = lean_box(v_res_3516_);
return v_r_3517_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__1_spec__2_spec__7___redArg(lean_object* v_x_3518_, lean_object* v_x_3519_){
_start:
{
if (lean_obj_tag(v_x_3519_) == 0)
{
return v_x_3518_;
}
else
{
lean_object* v_key_3520_; lean_object* v_value_3521_; lean_object* v_tail_3522_; lean_object* v___x_3524_; uint8_t v_isShared_3525_; uint8_t v_isSharedCheck_3545_; 
v_key_3520_ = lean_ctor_get(v_x_3519_, 0);
v_value_3521_ = lean_ctor_get(v_x_3519_, 1);
v_tail_3522_ = lean_ctor_get(v_x_3519_, 2);
v_isSharedCheck_3545_ = !lean_is_exclusive(v_x_3519_);
if (v_isSharedCheck_3545_ == 0)
{
v___x_3524_ = v_x_3519_;
v_isShared_3525_ = v_isSharedCheck_3545_;
goto v_resetjp_3523_;
}
else
{
lean_inc(v_tail_3522_);
lean_inc(v_value_3521_);
lean_inc(v_key_3520_);
lean_dec(v_x_3519_);
v___x_3524_ = lean_box(0);
v_isShared_3525_ = v_isSharedCheck_3545_;
goto v_resetjp_3523_;
}
v_resetjp_3523_:
{
lean_object* v___x_3526_; uint64_t v___x_3527_; uint64_t v___x_3528_; uint64_t v___x_3529_; uint64_t v_fold_3530_; uint64_t v___x_3531_; uint64_t v___x_3532_; uint64_t v___x_3533_; size_t v___x_3534_; size_t v___x_3535_; size_t v___x_3536_; size_t v___x_3537_; size_t v___x_3538_; lean_object* v___x_3539_; lean_object* v___x_3541_; 
v___x_3526_ = lean_array_get_size(v_x_3518_);
v___x_3527_ = l_Lean_Meta_Tactic_BVDecide_EPR_instHashableSortId_hash(v_key_3520_);
v___x_3528_ = 32ULL;
v___x_3529_ = lean_uint64_shift_right(v___x_3527_, v___x_3528_);
v_fold_3530_ = lean_uint64_xor(v___x_3527_, v___x_3529_);
v___x_3531_ = 16ULL;
v___x_3532_ = lean_uint64_shift_right(v_fold_3530_, v___x_3531_);
v___x_3533_ = lean_uint64_xor(v_fold_3530_, v___x_3532_);
v___x_3534_ = lean_uint64_to_usize(v___x_3533_);
v___x_3535_ = lean_usize_of_nat(v___x_3526_);
v___x_3536_ = ((size_t)1ULL);
v___x_3537_ = lean_usize_sub(v___x_3535_, v___x_3536_);
v___x_3538_ = lean_usize_land(v___x_3534_, v___x_3537_);
v___x_3539_ = lean_array_uget_borrowed(v_x_3518_, v___x_3538_);
lean_inc(v___x_3539_);
if (v_isShared_3525_ == 0)
{
lean_ctor_set(v___x_3524_, 2, v___x_3539_);
v___x_3541_ = v___x_3524_;
goto v_reusejp_3540_;
}
else
{
lean_object* v_reuseFailAlloc_3544_; 
v_reuseFailAlloc_3544_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3544_, 0, v_key_3520_);
lean_ctor_set(v_reuseFailAlloc_3544_, 1, v_value_3521_);
lean_ctor_set(v_reuseFailAlloc_3544_, 2, v___x_3539_);
v___x_3541_ = v_reuseFailAlloc_3544_;
goto v_reusejp_3540_;
}
v_reusejp_3540_:
{
lean_object* v___x_3542_; 
v___x_3542_ = lean_array_uset(v_x_3518_, v___x_3538_, v___x_3541_);
v_x_3518_ = v___x_3542_;
v_x_3519_ = v_tail_3522_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__1_spec__2___redArg(lean_object* v_i_3546_, lean_object* v_source_3547_, lean_object* v_target_3548_){
_start:
{
lean_object* v___x_3549_; uint8_t v___x_3550_; 
v___x_3549_ = lean_array_get_size(v_source_3547_);
v___x_3550_ = lean_nat_dec_lt(v_i_3546_, v___x_3549_);
if (v___x_3550_ == 0)
{
lean_dec_ref(v_source_3547_);
lean_dec(v_i_3546_);
return v_target_3548_;
}
else
{
lean_object* v_es_3551_; lean_object* v___x_3552_; lean_object* v_source_3553_; lean_object* v_target_3554_; lean_object* v___x_3555_; lean_object* v___x_3556_; 
v_es_3551_ = lean_array_fget(v_source_3547_, v_i_3546_);
v___x_3552_ = lean_box(0);
v_source_3553_ = lean_array_fset(v_source_3547_, v_i_3546_, v___x_3552_);
v_target_3554_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__1_spec__2_spec__7___redArg(v_target_3548_, v_es_3551_);
v___x_3555_ = lean_unsigned_to_nat(1u);
v___x_3556_ = lean_nat_add(v_i_3546_, v___x_3555_);
lean_dec(v_i_3546_);
v_i_3546_ = v___x_3556_;
v_source_3547_ = v_source_3553_;
v_target_3548_ = v_target_3554_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__1___redArg(lean_object* v_data_3558_){
_start:
{
lean_object* v___x_3559_; lean_object* v___x_3560_; lean_object* v_nbuckets_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; 
v___x_3559_ = lean_array_get_size(v_data_3558_);
v___x_3560_ = lean_unsigned_to_nat(2u);
v_nbuckets_3561_ = lean_nat_mul(v___x_3559_, v___x_3560_);
v___x_3562_ = lean_unsigned_to_nat(0u);
v___x_3563_ = lean_box(0);
v___x_3564_ = lean_mk_array(v_nbuckets_3561_, v___x_3563_);
v___x_3565_ = lean_array_propagate_mark(v_data_3558_, v___x_3564_);
v___x_3566_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__1_spec__2___redArg(v___x_3562_, v_data_3558_, v___x_3565_);
return v___x_3566_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0___redArg(lean_object* v_m_3567_, lean_object* v_a_3568_, lean_object* v_b_3569_){
_start:
{
lean_object* v_size_3570_; lean_object* v_buckets_3571_; lean_object* v___x_3573_; uint8_t v_isShared_3574_; uint8_t v_isSharedCheck_3614_; 
v_size_3570_ = lean_ctor_get(v_m_3567_, 0);
v_buckets_3571_ = lean_ctor_get(v_m_3567_, 1);
v_isSharedCheck_3614_ = !lean_is_exclusive(v_m_3567_);
if (v_isSharedCheck_3614_ == 0)
{
v___x_3573_ = v_m_3567_;
v_isShared_3574_ = v_isSharedCheck_3614_;
goto v_resetjp_3572_;
}
else
{
lean_inc(v_buckets_3571_);
lean_inc(v_size_3570_);
lean_dec(v_m_3567_);
v___x_3573_ = lean_box(0);
v_isShared_3574_ = v_isSharedCheck_3614_;
goto v_resetjp_3572_;
}
v_resetjp_3572_:
{
lean_object* v___x_3575_; uint64_t v___x_3576_; uint64_t v___x_3577_; uint64_t v___x_3578_; uint64_t v_fold_3579_; uint64_t v___x_3580_; uint64_t v___x_3581_; uint64_t v___x_3582_; size_t v___x_3583_; size_t v___x_3584_; size_t v___x_3585_; size_t v___x_3586_; size_t v___x_3587_; lean_object* v_bkt_3588_; uint8_t v___x_3589_; 
v___x_3575_ = lean_array_get_size(v_buckets_3571_);
v___x_3576_ = l_Lean_Meta_Tactic_BVDecide_EPR_instHashableSortId_hash(v_a_3568_);
v___x_3577_ = 32ULL;
v___x_3578_ = lean_uint64_shift_right(v___x_3576_, v___x_3577_);
v_fold_3579_ = lean_uint64_xor(v___x_3576_, v___x_3578_);
v___x_3580_ = 16ULL;
v___x_3581_ = lean_uint64_shift_right(v_fold_3579_, v___x_3580_);
v___x_3582_ = lean_uint64_xor(v_fold_3579_, v___x_3581_);
v___x_3583_ = lean_uint64_to_usize(v___x_3582_);
v___x_3584_ = lean_usize_of_nat(v___x_3575_);
v___x_3585_ = ((size_t)1ULL);
v___x_3586_ = lean_usize_sub(v___x_3584_, v___x_3585_);
v___x_3587_ = lean_usize_land(v___x_3583_, v___x_3586_);
v_bkt_3588_ = lean_array_uget_borrowed(v_buckets_3571_, v___x_3587_);
v___x_3589_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__0___redArg(v_a_3568_, v_bkt_3588_);
if (v___x_3589_ == 0)
{
lean_object* v___x_3590_; lean_object* v_size_x27_3591_; lean_object* v___x_3592_; lean_object* v_buckets_x27_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; uint8_t v___x_3599_; 
v___x_3590_ = lean_unsigned_to_nat(1u);
v_size_x27_3591_ = lean_nat_add(v_size_3570_, v___x_3590_);
lean_dec(v_size_3570_);
lean_inc(v_bkt_3588_);
v___x_3592_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3592_, 0, v_a_3568_);
lean_ctor_set(v___x_3592_, 1, v_b_3569_);
lean_ctor_set(v___x_3592_, 2, v_bkt_3588_);
v_buckets_x27_3593_ = lean_array_uset(v_buckets_3571_, v___x_3587_, v___x_3592_);
v___x_3594_ = lean_unsigned_to_nat(4u);
v___x_3595_ = lean_nat_mul(v_size_x27_3591_, v___x_3594_);
v___x_3596_ = lean_unsigned_to_nat(3u);
v___x_3597_ = lean_nat_div(v___x_3595_, v___x_3596_);
lean_dec(v___x_3595_);
v___x_3598_ = lean_array_get_size(v_buckets_x27_3593_);
v___x_3599_ = lean_nat_dec_le(v___x_3597_, v___x_3598_);
lean_dec(v___x_3597_);
if (v___x_3599_ == 0)
{
lean_object* v_val_3600_; lean_object* v___x_3602_; 
v_val_3600_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__1___redArg(v_buckets_x27_3593_);
if (v_isShared_3574_ == 0)
{
lean_ctor_set(v___x_3573_, 1, v_val_3600_);
lean_ctor_set(v___x_3573_, 0, v_size_x27_3591_);
v___x_3602_ = v___x_3573_;
goto v_reusejp_3601_;
}
else
{
lean_object* v_reuseFailAlloc_3603_; 
v_reuseFailAlloc_3603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3603_, 0, v_size_x27_3591_);
lean_ctor_set(v_reuseFailAlloc_3603_, 1, v_val_3600_);
v___x_3602_ = v_reuseFailAlloc_3603_;
goto v_reusejp_3601_;
}
v_reusejp_3601_:
{
return v___x_3602_;
}
}
else
{
lean_object* v___x_3605_; 
if (v_isShared_3574_ == 0)
{
lean_ctor_set(v___x_3573_, 1, v_buckets_x27_3593_);
lean_ctor_set(v___x_3573_, 0, v_size_x27_3591_);
v___x_3605_ = v___x_3573_;
goto v_reusejp_3604_;
}
else
{
lean_object* v_reuseFailAlloc_3606_; 
v_reuseFailAlloc_3606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3606_, 0, v_size_x27_3591_);
lean_ctor_set(v_reuseFailAlloc_3606_, 1, v_buckets_x27_3593_);
v___x_3605_ = v_reuseFailAlloc_3606_;
goto v_reusejp_3604_;
}
v_reusejp_3604_:
{
return v___x_3605_;
}
}
}
else
{
lean_object* v___x_3607_; lean_object* v_buckets_x27_3608_; lean_object* v___x_3609_; lean_object* v___x_3610_; lean_object* v___x_3612_; 
lean_inc(v_bkt_3588_);
v___x_3607_ = lean_box(0);
v_buckets_x27_3608_ = lean_array_uset(v_buckets_3571_, v___x_3587_, v___x_3607_);
v___x_3609_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__2___redArg(v_a_3568_, v_b_3569_, v_bkt_3588_);
v___x_3610_ = lean_array_uset(v_buckets_x27_3608_, v___x_3587_, v___x_3609_);
if (v_isShared_3574_ == 0)
{
lean_ctor_set(v___x_3573_, 1, v___x_3610_);
v___x_3612_ = v___x_3573_;
goto v_reusejp_3611_;
}
else
{
lean_object* v_reuseFailAlloc_3613_; 
v_reuseFailAlloc_3613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3613_, 0, v_size_3570_);
lean_ctor_set(v_reuseFailAlloc_3613_, 1, v___x_3610_);
v___x_3612_ = v_reuseFailAlloc_3613_;
goto v_reusejp_3611_;
}
v_reusejp_3611_:
{
return v___x_3612_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3(uint8_t v_symBreak_3635_, lean_object* v_a_3636_, lean_object* v_a_3637_, lean_object* v___y_3638_, lean_object* v___y_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_){
_start:
{
if (lean_obj_tag(v_a_3636_) == 0)
{
lean_object* v___x_3645_; lean_object* v___x_3646_; 
v___x_3645_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3645_, 0, v_a_3637_);
v___x_3646_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3646_, 0, v___x_3645_);
return v___x_3646_;
}
else
{
lean_object* v_value_3647_; lean_object* v_key_3648_; lean_object* v_tail_3649_; lean_object* v_fst_3650_; lean_object* v_snd_3651_; lean_object* v___x_3653_; uint8_t v_isShared_3654_; uint8_t v_isSharedCheck_3811_; 
v_value_3647_ = lean_ctor_get(v_a_3636_, 1);
lean_inc(v_value_3647_);
v_key_3648_ = lean_ctor_get(v_a_3636_, 0);
lean_inc(v_key_3648_);
v_tail_3649_ = lean_ctor_get(v_a_3636_, 2);
lean_inc(v_tail_3649_);
lean_dec_ref_known(v_a_3636_, 3);
v_fst_3650_ = lean_ctor_get(v_a_3637_, 0);
v_snd_3651_ = lean_ctor_get(v_a_3637_, 1);
v_isSharedCheck_3811_ = !lean_is_exclusive(v_a_3637_);
if (v_isSharedCheck_3811_ == 0)
{
v___x_3653_ = v_a_3637_;
v_isShared_3654_ = v_isSharedCheck_3811_;
goto v_resetjp_3652_;
}
else
{
lean_inc(v_snd_3651_);
lean_inc(v_fst_3650_);
lean_dec(v_a_3637_);
v___x_3653_ = lean_box(0);
v_isShared_3654_ = v_isSharedCheck_3811_;
goto v_resetjp_3652_;
}
v_resetjp_3652_:
{
lean_object* v_type_3655_; lean_object* v_level_3656_; lean_object* v_elements_3657_; lean_object* v___x_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; 
v_type_3655_ = lean_ctor_get(v_value_3647_, 0);
v_level_3656_ = lean_ctor_get(v_value_3647_, 1);
v_elements_3657_ = lean_ctor_get(v_value_3647_, 2);
v___x_3658_ = lean_array_get_size(v_elements_3657_);
v___x_3659_ = lean_nat_log2(v___x_3658_);
v___x_3660_ = lean_unsigned_to_nat(1u);
v___x_3661_ = lean_nat_add(v___x_3659_, v___x_3660_);
lean_dec(v___x_3659_);
lean_inc_ref(v_elements_3657_);
v___x_3662_ = lean_array_to_list(v_elements_3657_);
lean_inc_ref(v_type_3655_);
v___x_3663_ = l_Lean_Meta_mkListLit(v_type_3655_, v___x_3662_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_);
if (lean_obj_tag(v___x_3663_) == 0)
{
lean_object* v_a_3664_; lean_object* v___x_3665_; 
v_a_3664_ = lean_ctor_get(v___x_3663_, 0);
lean_inc(v_a_3664_);
lean_dec_ref_known(v___x_3663_, 1);
v___x_3665_ = l_Lean_Meta_Sym_shareCommonInc(v_a_3664_, v___y_3638_, v___y_3639_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_);
if (lean_obj_tag(v___x_3665_) == 0)
{
lean_object* v_a_3666_; lean_object* v___x_3667_; lean_object* v___x_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; 
v_a_3666_ = lean_ctor_get(v___x_3665_, 0);
lean_inc_n(v_a_3666_, 2);
lean_dec_ref_known(v___x_3665_, 1);
v___x_3667_ = ((lean_object*)(l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__1));
v___x_3668_ = lean_mk_empty_array_with_capacity(v___x_3660_);
v___x_3669_ = lean_array_push(v___x_3668_, v_a_3666_);
v___x_3670_ = l_Lean_Meta_mkAppM(v___x_3667_, v___x_3669_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_);
if (lean_obj_tag(v___x_3670_) == 0)
{
lean_object* v_a_3671_; lean_object* v___x_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; lean_object* v___x_3675_; 
v_a_3671_ = lean_ctor_get(v___x_3670_, 0);
lean_inc_n(v_a_3671_, 2);
lean_dec_ref_known(v___x_3670_, 1);
v___x_3672_ = lean_unsigned_to_nat(2u);
v___x_3673_ = lean_nat_pow(v___x_3672_, v___x_3661_);
v___x_3674_ = l_Lean_mkNatLit(v___x_3673_);
v___x_3675_ = l_Lean_Meta_mkLt(v_a_3671_, v___x_3674_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_);
if (lean_obj_tag(v___x_3675_) == 0)
{
lean_object* v_a_3676_; lean_object* v___x_3677_; 
v_a_3676_ = lean_ctor_get(v___x_3675_, 0);
lean_inc(v_a_3676_);
lean_dec_ref_known(v___x_3675_, 1);
v___x_3677_ = l_Lean_Meta_mkDecideProof(v_a_3676_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_);
if (lean_obj_tag(v___x_3677_) == 0)
{
lean_object* v_a_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; 
v_a_3678_ = lean_ctor_get(v___x_3677_, 0);
lean_inc(v_a_3678_);
lean_dec_ref_known(v___x_3677_, 1);
v___x_3679_ = l_Lean_mkNatLit(v___x_3658_);
lean_inc_ref(v___x_3679_);
v___x_3680_ = l_Lean_Meta_mkEq(v_a_3671_, v___x_3679_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_);
if (lean_obj_tag(v___x_3680_) == 0)
{
lean_object* v_a_3681_; lean_object* v___x_3682_; 
v_a_3681_ = lean_ctor_get(v___x_3680_, 0);
lean_inc(v_a_3681_);
lean_dec_ref_known(v___x_3680_, 1);
v___x_3682_ = l_Lean_Meta_mkDecideProof(v_a_3681_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_);
if (lean_obj_tag(v___x_3682_) == 0)
{
lean_object* v_a_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; 
v_a_3683_ = lean_ctor_get(v___x_3682_, 0);
lean_inc(v_a_3683_);
lean_dec_ref_known(v___x_3682_, 1);
v___x_3684_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateAtom___closed__13));
v___x_3685_ = lean_box(0);
lean_inc(v_level_3656_);
v___x_3686_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3686_, 0, v_level_3656_);
lean_ctor_set(v___x_3686_, 1, v___x_3685_);
lean_inc_ref(v___x_3686_);
v___x_3687_ = l_Lean_mkConst(v___x_3684_, v___x_3686_);
lean_inc(v___x_3661_);
v___x_3688_ = l_Lean_mkNatLit(v___x_3661_);
lean_inc(v_a_3666_);
lean_inc_ref(v___x_3688_);
lean_inc_ref(v_type_3655_);
v___x_3689_ = l_Lean_mkApp3(v___x_3687_, v_type_3655_, v___x_3688_, v_a_3666_);
v___x_3690_ = l_Lean_Meta_Sym_shareCommonInc(v___x_3689_, v___y_3638_, v___y_3639_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_);
if (lean_obj_tag(v___x_3690_) == 0)
{
lean_object* v_a_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; 
v_a_3691_ = lean_ctor_get(v___x_3690_, 0);
lean_inc(v_a_3691_);
lean_dec_ref_known(v___x_3690_, 1);
v___x_3692_ = ((lean_object*)(l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__3));
lean_inc_ref(v___x_3686_);
v___x_3693_ = l_Lean_mkConst(v___x_3692_, v___x_3686_);
v___x_3694_ = l_Lean_instInhabitedExpr;
v___x_3695_ = lean_unsigned_to_nat(0u);
v___x_3696_ = lean_array_get_borrowed(v___x_3694_, v_elements_3657_, v___x_3695_);
lean_inc(v___x_3696_);
lean_inc(v_a_3666_);
lean_inc_ref(v___x_3688_);
lean_inc_ref(v_type_3655_);
v___x_3697_ = l_Lean_mkApp4(v___x_3693_, v_type_3655_, v___x_3688_, v_a_3666_, v___x_3696_);
v___x_3698_ = l_Lean_Meta_Sym_shareCommonInc(v___x_3697_, v___y_3638_, v___y_3639_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_);
if (lean_obj_tag(v___x_3698_) == 0)
{
lean_object* v_a_3699_; lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; 
v_a_3699_ = lean_ctor_get(v___x_3698_, 0);
lean_inc(v_a_3699_);
lean_dec_ref_known(v___x_3698_, 1);
v___x_3700_ = ((lean_object*)(l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___closed__5));
lean_inc_ref(v___x_3686_);
v___x_3701_ = l_Lean_mkConst(v___x_3700_, v___x_3686_);
lean_inc(v_a_3666_);
lean_inc_ref(v___x_3688_);
lean_inc_ref(v_type_3655_);
v___x_3702_ = l_Lean_mkApp3(v___x_3701_, v_type_3655_, v___x_3688_, v_a_3666_);
v___x_3703_ = l_Lean_Meta_Sym_shareCommonInc(v___x_3702_, v___y_3638_, v___y_3639_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_);
if (lean_obj_tag(v___x_3703_) == 0)
{
lean_object* v_a_3704_; lean_object* v___x_3705_; lean_object* v___x_3707_; 
v_a_3704_ = lean_ctor_get(v___x_3703_, 0);
lean_inc(v_a_3704_);
lean_dec_ref_known(v___x_3703_, 1);
v___x_3705_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds___closed__0, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds___closed__0_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds___closed__0);
if (v_isShared_3654_ == 0)
{
lean_ctor_set(v___x_3653_, 1, v___x_3705_);
lean_ctor_set(v___x_3653_, 0, v_snd_3651_);
v___x_3707_ = v___x_3653_;
goto v_reusejp_3706_;
}
else
{
lean_object* v_reuseFailAlloc_3730_; 
v_reuseFailAlloc_3730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3730_, 0, v_snd_3651_);
lean_ctor_set(v_reuseFailAlloc_3730_, 1, v___x_3705_);
v___x_3707_ = v_reuseFailAlloc_3730_;
goto v_reusejp_3706_;
}
v_reusejp_3706_:
{
lean_object* v___x_3708_; 
lean_inc(v___x_3661_);
lean_inc(v_a_3691_);
lean_inc(v_a_3678_);
lean_inc(v_a_3666_);
lean_inc_ref(v_type_3655_);
v___x_3708_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg(v___x_3658_, v_elements_3657_, v___x_3679_, v___x_3686_, v_type_3655_, v_a_3666_, v_symBreak_3635_, v___x_3688_, v_a_3678_, v_a_3691_, v___x_3661_, v___x_3658_, v___x_3695_, v___x_3707_, v___y_3638_, v___y_3639_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_);
if (lean_obj_tag(v___x_3708_) == 0)
{
lean_object* v_a_3709_; lean_object* v_fst_3710_; lean_object* v_snd_3711_; lean_object* v___x_3713_; uint8_t v_isShared_3714_; uint8_t v_isSharedCheck_3721_; 
v_a_3709_ = lean_ctor_get(v___x_3708_, 0);
lean_inc(v_a_3709_);
lean_dec_ref_known(v___x_3708_, 1);
v_fst_3710_ = lean_ctor_get(v_a_3709_, 0);
v_snd_3711_ = lean_ctor_get(v_a_3709_, 1);
v_isSharedCheck_3721_ = !lean_is_exclusive(v_a_3709_);
if (v_isSharedCheck_3721_ == 0)
{
v___x_3713_ = v_a_3709_;
v_isShared_3714_ = v_isSharedCheck_3721_;
goto v_resetjp_3712_;
}
else
{
lean_inc(v_snd_3711_);
lean_inc(v_fst_3710_);
lean_dec(v_a_3709_);
v___x_3713_ = lean_box(0);
v_isShared_3714_ = v_isSharedCheck_3721_;
goto v_resetjp_3712_;
}
v_resetjp_3712_:
{
lean_object* v___x_3715_; lean_object* v___x_3716_; lean_object* v___x_3718_; 
v___x_3715_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_3715_, 0, v_value_3647_);
lean_ctor_set(v___x_3715_, 1, v___x_3661_);
lean_ctor_set(v___x_3715_, 2, v_a_3691_);
lean_ctor_set(v___x_3715_, 3, v_a_3699_);
lean_ctor_set(v___x_3715_, 4, v_a_3666_);
lean_ctor_set(v___x_3715_, 5, v_a_3678_);
lean_ctor_set(v___x_3715_, 6, v_a_3704_);
lean_ctor_set(v___x_3715_, 7, v_a_3683_);
lean_ctor_set(v___x_3715_, 8, v_snd_3711_);
v___x_3716_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0___redArg(v_fst_3650_, v_key_3648_, v___x_3715_);
if (v_isShared_3714_ == 0)
{
lean_ctor_set(v___x_3713_, 1, v_fst_3710_);
lean_ctor_set(v___x_3713_, 0, v___x_3716_);
v___x_3718_ = v___x_3713_;
goto v_reusejp_3717_;
}
else
{
lean_object* v_reuseFailAlloc_3720_; 
v_reuseFailAlloc_3720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3720_, 0, v___x_3716_);
lean_ctor_set(v_reuseFailAlloc_3720_, 1, v_fst_3710_);
v___x_3718_ = v_reuseFailAlloc_3720_;
goto v_reusejp_3717_;
}
v_reusejp_3717_:
{
v_a_3636_ = v_tail_3649_;
v_a_3637_ = v___x_3718_;
goto _start;
}
}
}
else
{
lean_object* v_a_3722_; lean_object* v___x_3724_; uint8_t v_isShared_3725_; uint8_t v_isSharedCheck_3729_; 
lean_dec(v_a_3704_);
lean_dec(v_a_3699_);
lean_dec(v_a_3691_);
lean_dec(v_a_3683_);
lean_dec(v_a_3678_);
lean_dec(v_a_3666_);
lean_dec(v___x_3661_);
lean_dec(v_fst_3650_);
lean_dec(v_tail_3649_);
lean_dec(v_key_3648_);
lean_dec(v_value_3647_);
v_a_3722_ = lean_ctor_get(v___x_3708_, 0);
v_isSharedCheck_3729_ = !lean_is_exclusive(v___x_3708_);
if (v_isSharedCheck_3729_ == 0)
{
v___x_3724_ = v___x_3708_;
v_isShared_3725_ = v_isSharedCheck_3729_;
goto v_resetjp_3723_;
}
else
{
lean_inc(v_a_3722_);
lean_dec(v___x_3708_);
v___x_3724_ = lean_box(0);
v_isShared_3725_ = v_isSharedCheck_3729_;
goto v_resetjp_3723_;
}
v_resetjp_3723_:
{
lean_object* v___x_3727_; 
if (v_isShared_3725_ == 0)
{
v___x_3727_ = v___x_3724_;
goto v_reusejp_3726_;
}
else
{
lean_object* v_reuseFailAlloc_3728_; 
v_reuseFailAlloc_3728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3728_, 0, v_a_3722_);
v___x_3727_ = v_reuseFailAlloc_3728_;
goto v_reusejp_3726_;
}
v_reusejp_3726_:
{
return v___x_3727_;
}
}
}
}
}
else
{
lean_object* v_a_3731_; lean_object* v___x_3733_; uint8_t v_isShared_3734_; uint8_t v_isSharedCheck_3738_; 
lean_dec(v_a_3699_);
lean_dec(v_a_3691_);
lean_dec_ref(v___x_3688_);
lean_dec_ref_known(v___x_3686_, 2);
lean_dec(v_a_3683_);
lean_dec_ref(v___x_3679_);
lean_dec(v_a_3678_);
lean_dec(v_a_3666_);
lean_dec(v___x_3661_);
lean_del_object(v___x_3653_);
lean_dec(v_snd_3651_);
lean_dec(v_fst_3650_);
lean_dec(v_tail_3649_);
lean_dec(v_key_3648_);
lean_dec(v_value_3647_);
v_a_3731_ = lean_ctor_get(v___x_3703_, 0);
v_isSharedCheck_3738_ = !lean_is_exclusive(v___x_3703_);
if (v_isSharedCheck_3738_ == 0)
{
v___x_3733_ = v___x_3703_;
v_isShared_3734_ = v_isSharedCheck_3738_;
goto v_resetjp_3732_;
}
else
{
lean_inc(v_a_3731_);
lean_dec(v___x_3703_);
v___x_3733_ = lean_box(0);
v_isShared_3734_ = v_isSharedCheck_3738_;
goto v_resetjp_3732_;
}
v_resetjp_3732_:
{
lean_object* v___x_3736_; 
if (v_isShared_3734_ == 0)
{
v___x_3736_ = v___x_3733_;
goto v_reusejp_3735_;
}
else
{
lean_object* v_reuseFailAlloc_3737_; 
v_reuseFailAlloc_3737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3737_, 0, v_a_3731_);
v___x_3736_ = v_reuseFailAlloc_3737_;
goto v_reusejp_3735_;
}
v_reusejp_3735_:
{
return v___x_3736_;
}
}
}
}
else
{
lean_object* v_a_3739_; lean_object* v___x_3741_; uint8_t v_isShared_3742_; uint8_t v_isSharedCheck_3746_; 
lean_dec(v_a_3691_);
lean_dec_ref(v___x_3688_);
lean_dec_ref_known(v___x_3686_, 2);
lean_dec(v_a_3683_);
lean_dec_ref(v___x_3679_);
lean_dec(v_a_3678_);
lean_dec(v_a_3666_);
lean_dec(v___x_3661_);
lean_del_object(v___x_3653_);
lean_dec(v_snd_3651_);
lean_dec(v_fst_3650_);
lean_dec(v_tail_3649_);
lean_dec(v_key_3648_);
lean_dec(v_value_3647_);
v_a_3739_ = lean_ctor_get(v___x_3698_, 0);
v_isSharedCheck_3746_ = !lean_is_exclusive(v___x_3698_);
if (v_isSharedCheck_3746_ == 0)
{
v___x_3741_ = v___x_3698_;
v_isShared_3742_ = v_isSharedCheck_3746_;
goto v_resetjp_3740_;
}
else
{
lean_inc(v_a_3739_);
lean_dec(v___x_3698_);
v___x_3741_ = lean_box(0);
v_isShared_3742_ = v_isSharedCheck_3746_;
goto v_resetjp_3740_;
}
v_resetjp_3740_:
{
lean_object* v___x_3744_; 
if (v_isShared_3742_ == 0)
{
v___x_3744_ = v___x_3741_;
goto v_reusejp_3743_;
}
else
{
lean_object* v_reuseFailAlloc_3745_; 
v_reuseFailAlloc_3745_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3745_, 0, v_a_3739_);
v___x_3744_ = v_reuseFailAlloc_3745_;
goto v_reusejp_3743_;
}
v_reusejp_3743_:
{
return v___x_3744_;
}
}
}
}
else
{
lean_object* v_a_3747_; lean_object* v___x_3749_; uint8_t v_isShared_3750_; uint8_t v_isSharedCheck_3754_; 
lean_dec_ref(v___x_3688_);
lean_dec_ref_known(v___x_3686_, 2);
lean_dec(v_a_3683_);
lean_dec_ref(v___x_3679_);
lean_dec(v_a_3678_);
lean_dec(v_a_3666_);
lean_dec(v___x_3661_);
lean_del_object(v___x_3653_);
lean_dec(v_snd_3651_);
lean_dec(v_fst_3650_);
lean_dec(v_tail_3649_);
lean_dec(v_key_3648_);
lean_dec(v_value_3647_);
v_a_3747_ = lean_ctor_get(v___x_3690_, 0);
v_isSharedCheck_3754_ = !lean_is_exclusive(v___x_3690_);
if (v_isSharedCheck_3754_ == 0)
{
v___x_3749_ = v___x_3690_;
v_isShared_3750_ = v_isSharedCheck_3754_;
goto v_resetjp_3748_;
}
else
{
lean_inc(v_a_3747_);
lean_dec(v___x_3690_);
v___x_3749_ = lean_box(0);
v_isShared_3750_ = v_isSharedCheck_3754_;
goto v_resetjp_3748_;
}
v_resetjp_3748_:
{
lean_object* v___x_3752_; 
if (v_isShared_3750_ == 0)
{
v___x_3752_ = v___x_3749_;
goto v_reusejp_3751_;
}
else
{
lean_object* v_reuseFailAlloc_3753_; 
v_reuseFailAlloc_3753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3753_, 0, v_a_3747_);
v___x_3752_ = v_reuseFailAlloc_3753_;
goto v_reusejp_3751_;
}
v_reusejp_3751_:
{
return v___x_3752_;
}
}
}
}
else
{
lean_object* v_a_3755_; lean_object* v___x_3757_; uint8_t v_isShared_3758_; uint8_t v_isSharedCheck_3762_; 
lean_dec_ref(v___x_3679_);
lean_dec(v_a_3678_);
lean_dec(v_a_3666_);
lean_dec(v___x_3661_);
lean_del_object(v___x_3653_);
lean_dec(v_snd_3651_);
lean_dec(v_fst_3650_);
lean_dec(v_tail_3649_);
lean_dec(v_key_3648_);
lean_dec(v_value_3647_);
v_a_3755_ = lean_ctor_get(v___x_3682_, 0);
v_isSharedCheck_3762_ = !lean_is_exclusive(v___x_3682_);
if (v_isSharedCheck_3762_ == 0)
{
v___x_3757_ = v___x_3682_;
v_isShared_3758_ = v_isSharedCheck_3762_;
goto v_resetjp_3756_;
}
else
{
lean_inc(v_a_3755_);
lean_dec(v___x_3682_);
v___x_3757_ = lean_box(0);
v_isShared_3758_ = v_isSharedCheck_3762_;
goto v_resetjp_3756_;
}
v_resetjp_3756_:
{
lean_object* v___x_3760_; 
if (v_isShared_3758_ == 0)
{
v___x_3760_ = v___x_3757_;
goto v_reusejp_3759_;
}
else
{
lean_object* v_reuseFailAlloc_3761_; 
v_reuseFailAlloc_3761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3761_, 0, v_a_3755_);
v___x_3760_ = v_reuseFailAlloc_3761_;
goto v_reusejp_3759_;
}
v_reusejp_3759_:
{
return v___x_3760_;
}
}
}
}
else
{
lean_object* v_a_3763_; lean_object* v___x_3765_; uint8_t v_isShared_3766_; uint8_t v_isSharedCheck_3770_; 
lean_dec_ref(v___x_3679_);
lean_dec(v_a_3678_);
lean_dec(v_a_3666_);
lean_dec(v___x_3661_);
lean_del_object(v___x_3653_);
lean_dec(v_snd_3651_);
lean_dec(v_fst_3650_);
lean_dec(v_tail_3649_);
lean_dec(v_key_3648_);
lean_dec(v_value_3647_);
v_a_3763_ = lean_ctor_get(v___x_3680_, 0);
v_isSharedCheck_3770_ = !lean_is_exclusive(v___x_3680_);
if (v_isSharedCheck_3770_ == 0)
{
v___x_3765_ = v___x_3680_;
v_isShared_3766_ = v_isSharedCheck_3770_;
goto v_resetjp_3764_;
}
else
{
lean_inc(v_a_3763_);
lean_dec(v___x_3680_);
v___x_3765_ = lean_box(0);
v_isShared_3766_ = v_isSharedCheck_3770_;
goto v_resetjp_3764_;
}
v_resetjp_3764_:
{
lean_object* v___x_3768_; 
if (v_isShared_3766_ == 0)
{
v___x_3768_ = v___x_3765_;
goto v_reusejp_3767_;
}
else
{
lean_object* v_reuseFailAlloc_3769_; 
v_reuseFailAlloc_3769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3769_, 0, v_a_3763_);
v___x_3768_ = v_reuseFailAlloc_3769_;
goto v_reusejp_3767_;
}
v_reusejp_3767_:
{
return v___x_3768_;
}
}
}
}
else
{
lean_object* v_a_3771_; lean_object* v___x_3773_; uint8_t v_isShared_3774_; uint8_t v_isSharedCheck_3778_; 
lean_dec(v_a_3671_);
lean_dec(v_a_3666_);
lean_dec(v___x_3661_);
lean_del_object(v___x_3653_);
lean_dec(v_snd_3651_);
lean_dec(v_fst_3650_);
lean_dec(v_tail_3649_);
lean_dec(v_key_3648_);
lean_dec(v_value_3647_);
v_a_3771_ = lean_ctor_get(v___x_3677_, 0);
v_isSharedCheck_3778_ = !lean_is_exclusive(v___x_3677_);
if (v_isSharedCheck_3778_ == 0)
{
v___x_3773_ = v___x_3677_;
v_isShared_3774_ = v_isSharedCheck_3778_;
goto v_resetjp_3772_;
}
else
{
lean_inc(v_a_3771_);
lean_dec(v___x_3677_);
v___x_3773_ = lean_box(0);
v_isShared_3774_ = v_isSharedCheck_3778_;
goto v_resetjp_3772_;
}
v_resetjp_3772_:
{
lean_object* v___x_3776_; 
if (v_isShared_3774_ == 0)
{
v___x_3776_ = v___x_3773_;
goto v_reusejp_3775_;
}
else
{
lean_object* v_reuseFailAlloc_3777_; 
v_reuseFailAlloc_3777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3777_, 0, v_a_3771_);
v___x_3776_ = v_reuseFailAlloc_3777_;
goto v_reusejp_3775_;
}
v_reusejp_3775_:
{
return v___x_3776_;
}
}
}
}
else
{
lean_object* v_a_3779_; lean_object* v___x_3781_; uint8_t v_isShared_3782_; uint8_t v_isSharedCheck_3786_; 
lean_dec(v_a_3671_);
lean_dec(v_a_3666_);
lean_dec(v___x_3661_);
lean_del_object(v___x_3653_);
lean_dec(v_snd_3651_);
lean_dec(v_fst_3650_);
lean_dec(v_tail_3649_);
lean_dec(v_key_3648_);
lean_dec(v_value_3647_);
v_a_3779_ = lean_ctor_get(v___x_3675_, 0);
v_isSharedCheck_3786_ = !lean_is_exclusive(v___x_3675_);
if (v_isSharedCheck_3786_ == 0)
{
v___x_3781_ = v___x_3675_;
v_isShared_3782_ = v_isSharedCheck_3786_;
goto v_resetjp_3780_;
}
else
{
lean_inc(v_a_3779_);
lean_dec(v___x_3675_);
v___x_3781_ = lean_box(0);
v_isShared_3782_ = v_isSharedCheck_3786_;
goto v_resetjp_3780_;
}
v_resetjp_3780_:
{
lean_object* v___x_3784_; 
if (v_isShared_3782_ == 0)
{
v___x_3784_ = v___x_3781_;
goto v_reusejp_3783_;
}
else
{
lean_object* v_reuseFailAlloc_3785_; 
v_reuseFailAlloc_3785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3785_, 0, v_a_3779_);
v___x_3784_ = v_reuseFailAlloc_3785_;
goto v_reusejp_3783_;
}
v_reusejp_3783_:
{
return v___x_3784_;
}
}
}
}
else
{
lean_object* v_a_3787_; lean_object* v___x_3789_; uint8_t v_isShared_3790_; uint8_t v_isSharedCheck_3794_; 
lean_dec(v_a_3666_);
lean_dec(v___x_3661_);
lean_del_object(v___x_3653_);
lean_dec(v_snd_3651_);
lean_dec(v_fst_3650_);
lean_dec(v_tail_3649_);
lean_dec(v_key_3648_);
lean_dec(v_value_3647_);
v_a_3787_ = lean_ctor_get(v___x_3670_, 0);
v_isSharedCheck_3794_ = !lean_is_exclusive(v___x_3670_);
if (v_isSharedCheck_3794_ == 0)
{
v___x_3789_ = v___x_3670_;
v_isShared_3790_ = v_isSharedCheck_3794_;
goto v_resetjp_3788_;
}
else
{
lean_inc(v_a_3787_);
lean_dec(v___x_3670_);
v___x_3789_ = lean_box(0);
v_isShared_3790_ = v_isSharedCheck_3794_;
goto v_resetjp_3788_;
}
v_resetjp_3788_:
{
lean_object* v___x_3792_; 
if (v_isShared_3790_ == 0)
{
v___x_3792_ = v___x_3789_;
goto v_reusejp_3791_;
}
else
{
lean_object* v_reuseFailAlloc_3793_; 
v_reuseFailAlloc_3793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3793_, 0, v_a_3787_);
v___x_3792_ = v_reuseFailAlloc_3793_;
goto v_reusejp_3791_;
}
v_reusejp_3791_:
{
return v___x_3792_;
}
}
}
}
else
{
lean_object* v_a_3795_; lean_object* v___x_3797_; uint8_t v_isShared_3798_; uint8_t v_isSharedCheck_3802_; 
lean_dec(v___x_3661_);
lean_del_object(v___x_3653_);
lean_dec(v_snd_3651_);
lean_dec(v_fst_3650_);
lean_dec(v_tail_3649_);
lean_dec(v_key_3648_);
lean_dec(v_value_3647_);
v_a_3795_ = lean_ctor_get(v___x_3665_, 0);
v_isSharedCheck_3802_ = !lean_is_exclusive(v___x_3665_);
if (v_isSharedCheck_3802_ == 0)
{
v___x_3797_ = v___x_3665_;
v_isShared_3798_ = v_isSharedCheck_3802_;
goto v_resetjp_3796_;
}
else
{
lean_inc(v_a_3795_);
lean_dec(v___x_3665_);
v___x_3797_ = lean_box(0);
v_isShared_3798_ = v_isSharedCheck_3802_;
goto v_resetjp_3796_;
}
v_resetjp_3796_:
{
lean_object* v___x_3800_; 
if (v_isShared_3798_ == 0)
{
v___x_3800_ = v___x_3797_;
goto v_reusejp_3799_;
}
else
{
lean_object* v_reuseFailAlloc_3801_; 
v_reuseFailAlloc_3801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3801_, 0, v_a_3795_);
v___x_3800_ = v_reuseFailAlloc_3801_;
goto v_reusejp_3799_;
}
v_reusejp_3799_:
{
return v___x_3800_;
}
}
}
}
else
{
lean_object* v_a_3803_; lean_object* v___x_3805_; uint8_t v_isShared_3806_; uint8_t v_isSharedCheck_3810_; 
lean_dec(v___x_3661_);
lean_del_object(v___x_3653_);
lean_dec(v_snd_3651_);
lean_dec(v_fst_3650_);
lean_dec(v_tail_3649_);
lean_dec(v_key_3648_);
lean_dec(v_value_3647_);
v_a_3803_ = lean_ctor_get(v___x_3663_, 0);
v_isSharedCheck_3810_ = !lean_is_exclusive(v___x_3663_);
if (v_isSharedCheck_3810_ == 0)
{
v___x_3805_ = v___x_3663_;
v_isShared_3806_ = v_isSharedCheck_3810_;
goto v_resetjp_3804_;
}
else
{
lean_inc(v_a_3803_);
lean_dec(v___x_3663_);
v___x_3805_ = lean_box(0);
v_isShared_3806_ = v_isSharedCheck_3810_;
goto v_resetjp_3804_;
}
v_resetjp_3804_:
{
lean_object* v___x_3808_; 
if (v_isShared_3806_ == 0)
{
v___x_3808_ = v___x_3805_;
goto v_reusejp_3807_;
}
else
{
lean_object* v_reuseFailAlloc_3809_; 
v_reuseFailAlloc_3809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3809_, 0, v_a_3803_);
v___x_3808_ = v_reuseFailAlloc_3809_;
goto v_reusejp_3807_;
}
v_reusejp_3807_:
{
return v___x_3808_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3___boxed(lean_object* v_symBreak_3812_, lean_object* v_a_3813_, lean_object* v_a_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_, lean_object* v___y_3819_, lean_object* v___y_3820_, lean_object* v___y_3821_){
_start:
{
uint8_t v_symBreak_boxed_3822_; lean_object* v_res_3823_; 
v_symBreak_boxed_3822_ = lean_unbox(v_symBreak_3812_);
v_res_3823_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3(v_symBreak_boxed_3822_, v_a_3813_, v_a_3814_, v___y_3815_, v___y_3816_, v___y_3817_, v___y_3818_, v___y_3819_, v___y_3820_);
lean_dec(v___y_3820_);
lean_dec_ref(v___y_3819_);
lean_dec(v___y_3818_);
lean_dec_ref(v___y_3817_);
lean_dec(v___y_3816_);
lean_dec_ref(v___y_3815_);
return v_res_3823_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__4(uint8_t v_symBreak_3824_, lean_object* v_as_3825_, size_t v_sz_3826_, size_t v_i_3827_, lean_object* v_b_3828_, lean_object* v___y_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_, lean_object* v___y_3832_, lean_object* v___y_3833_, lean_object* v___y_3834_){
_start:
{
uint8_t v___x_3836_; 
v___x_3836_ = lean_usize_dec_lt(v_i_3827_, v_sz_3826_);
if (v___x_3836_ == 0)
{
lean_object* v___x_3837_; 
v___x_3837_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3837_, 0, v_b_3828_);
return v___x_3837_;
}
else
{
lean_object* v_a_3838_; lean_object* v___x_3839_; 
v_a_3838_ = lean_array_uget_borrowed(v_as_3825_, v_i_3827_);
lean_inc(v_a_3838_);
v___x_3839_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__3(v_symBreak_3824_, v_a_3838_, v_b_3828_, v___y_3829_, v___y_3830_, v___y_3831_, v___y_3832_, v___y_3833_, v___y_3834_);
if (lean_obj_tag(v___x_3839_) == 0)
{
lean_object* v_a_3840_; lean_object* v___x_3842_; uint8_t v_isShared_3843_; uint8_t v_isSharedCheck_3852_; 
v_a_3840_ = lean_ctor_get(v___x_3839_, 0);
v_isSharedCheck_3852_ = !lean_is_exclusive(v___x_3839_);
if (v_isSharedCheck_3852_ == 0)
{
v___x_3842_ = v___x_3839_;
v_isShared_3843_ = v_isSharedCheck_3852_;
goto v_resetjp_3841_;
}
else
{
lean_inc(v_a_3840_);
lean_dec(v___x_3839_);
v___x_3842_ = lean_box(0);
v_isShared_3843_ = v_isSharedCheck_3852_;
goto v_resetjp_3841_;
}
v_resetjp_3841_:
{
if (lean_obj_tag(v_a_3840_) == 0)
{
lean_object* v_a_3844_; lean_object* v___x_3846_; 
v_a_3844_ = lean_ctor_get(v_a_3840_, 0);
lean_inc(v_a_3844_);
lean_dec_ref_known(v_a_3840_, 1);
if (v_isShared_3843_ == 0)
{
lean_ctor_set(v___x_3842_, 0, v_a_3844_);
v___x_3846_ = v___x_3842_;
goto v_reusejp_3845_;
}
else
{
lean_object* v_reuseFailAlloc_3847_; 
v_reuseFailAlloc_3847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3847_, 0, v_a_3844_);
v___x_3846_ = v_reuseFailAlloc_3847_;
goto v_reusejp_3845_;
}
v_reusejp_3845_:
{
return v___x_3846_;
}
}
else
{
lean_object* v_a_3848_; size_t v___x_3849_; size_t v___x_3850_; 
lean_del_object(v___x_3842_);
v_a_3848_ = lean_ctor_get(v_a_3840_, 0);
lean_inc(v_a_3848_);
lean_dec_ref_known(v_a_3840_, 1);
v___x_3849_ = ((size_t)1ULL);
v___x_3850_ = lean_usize_add(v_i_3827_, v___x_3849_);
v_i_3827_ = v___x_3850_;
v_b_3828_ = v_a_3848_;
goto _start;
}
}
}
else
{
lean_object* v_a_3853_; lean_object* v___x_3855_; uint8_t v_isShared_3856_; uint8_t v_isSharedCheck_3860_; 
v_a_3853_ = lean_ctor_get(v___x_3839_, 0);
v_isSharedCheck_3860_ = !lean_is_exclusive(v___x_3839_);
if (v_isSharedCheck_3860_ == 0)
{
v___x_3855_ = v___x_3839_;
v_isShared_3856_ = v_isSharedCheck_3860_;
goto v_resetjp_3854_;
}
else
{
lean_inc(v_a_3853_);
lean_dec(v___x_3839_);
v___x_3855_ = lean_box(0);
v_isShared_3856_ = v_isSharedCheck_3860_;
goto v_resetjp_3854_;
}
v_resetjp_3854_:
{
lean_object* v___x_3858_; 
if (v_isShared_3856_ == 0)
{
v___x_3858_ = v___x_3855_;
goto v_reusejp_3857_;
}
else
{
lean_object* v_reuseFailAlloc_3859_; 
v_reuseFailAlloc_3859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3859_, 0, v_a_3853_);
v___x_3858_ = v_reuseFailAlloc_3859_;
goto v_reusejp_3857_;
}
v_reusejp_3857_:
{
return v___x_3858_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__4___boxed(lean_object* v_symBreak_3861_, lean_object* v_as_3862_, lean_object* v_sz_3863_, lean_object* v_i_3864_, lean_object* v_b_3865_, lean_object* v___y_3866_, lean_object* v___y_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_, lean_object* v___y_3872_){
_start:
{
uint8_t v_symBreak_boxed_3873_; size_t v_sz_boxed_3874_; size_t v_i_boxed_3875_; lean_object* v_res_3876_; 
v_symBreak_boxed_3873_ = lean_unbox(v_symBreak_3861_);
v_sz_boxed_3874_ = lean_unbox_usize(v_sz_3863_);
lean_dec(v_sz_3863_);
v_i_boxed_3875_ = lean_unbox_usize(v_i_3864_);
lean_dec(v_i_3864_);
v_res_3876_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__4(v_symBreak_boxed_3873_, v_as_3862_, v_sz_boxed_3874_, v_i_boxed_3875_, v_b_3865_, v___y_3866_, v___y_3867_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_);
lean_dec(v___y_3871_);
lean_dec_ref(v___y_3870_);
lean_dec(v___y_3869_);
lean_dec_ref(v___y_3868_);
lean_dec(v___y_3867_);
lean_dec_ref(v___y_3866_);
lean_dec_ref(v_as_3862_);
return v_res_3876_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts(lean_object* v_sorts_3879_, uint8_t v_symBreak_3880_, lean_object* v_a_3881_, lean_object* v_a_3882_, lean_object* v_a_3883_, lean_object* v_a_3884_, lean_object* v_a_3885_, lean_object* v_a_3886_){
_start:
{
lean_object* v_size_3888_; lean_object* v_buckets_3889_; lean_object* v___x_3891_; uint8_t v_isShared_3892_; uint8_t v_isSharedCheck_3926_; 
v_size_3888_ = lean_ctor_get(v_sorts_3879_, 0);
v_buckets_3889_ = lean_ctor_get(v_sorts_3879_, 1);
v_isSharedCheck_3926_ = !lean_is_exclusive(v_sorts_3879_);
if (v_isSharedCheck_3926_ == 0)
{
v___x_3891_ = v_sorts_3879_;
v_isShared_3892_ = v_isSharedCheck_3926_;
goto v_resetjp_3890_;
}
else
{
lean_inc(v_buckets_3889_);
lean_inc(v_size_3888_);
lean_dec(v_sorts_3879_);
v___x_3891_ = lean_box(0);
v_isShared_3892_ = v_isSharedCheck_3926_;
goto v_resetjp_3890_;
}
v_resetjp_3890_:
{
lean_object* v___x_3893_; lean_object* v___x_3894_; lean_object* v___x_3895_; lean_object* v___x_3896_; lean_object* v___x_3897_; lean_object* v___x_3898_; lean_object* v___x_3899_; lean_object* v___x_3900_; lean_object* v_bvSortInfo_3902_; 
v___x_3893_ = lean_unsigned_to_nat(0u);
v___x_3894_ = lean_unsigned_to_nat(4u);
v___x_3895_ = lean_nat_mul(v_size_3888_, v___x_3894_);
lean_dec(v_size_3888_);
v___x_3896_ = lean_unsigned_to_nat(3u);
v___x_3897_ = lean_nat_div(v___x_3895_, v___x_3896_);
lean_dec(v___x_3895_);
v___x_3898_ = l_Nat_nextPowerOfTwo(v___x_3897_);
lean_dec(v___x_3897_);
v___x_3899_ = lean_box(0);
v___x_3900_ = lean_mk_array(v___x_3898_, v___x_3899_);
if (v_isShared_3892_ == 0)
{
lean_ctor_set(v___x_3891_, 1, v___x_3900_);
lean_ctor_set(v___x_3891_, 0, v___x_3893_);
v_bvSortInfo_3902_ = v___x_3891_;
goto v_reusejp_3901_;
}
else
{
lean_object* v_reuseFailAlloc_3925_; 
v_reuseFailAlloc_3925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3925_, 0, v___x_3893_);
lean_ctor_set(v_reuseFailAlloc_3925_, 1, v___x_3900_);
v_bvSortInfo_3902_ = v_reuseFailAlloc_3925_;
goto v_reusejp_3901_;
}
v_reusejp_3901_:
{
lean_object* v_facts_3903_; lean_object* v___x_3904_; size_t v_sz_3905_; size_t v___x_3906_; lean_object* v___x_3907_; 
v_facts_3903_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts___closed__0));
v___x_3904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3904_, 0, v_bvSortInfo_3902_);
lean_ctor_set(v___x_3904_, 1, v_facts_3903_);
v_sz_3905_ = lean_array_size(v_buckets_3889_);
v___x_3906_ = ((size_t)0ULL);
v___x_3907_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__4(v_symBreak_3880_, v_buckets_3889_, v_sz_3905_, v___x_3906_, v___x_3904_, v_a_3881_, v_a_3882_, v_a_3883_, v_a_3884_, v_a_3885_, v_a_3886_);
lean_dec_ref(v_buckets_3889_);
if (lean_obj_tag(v___x_3907_) == 0)
{
lean_object* v_a_3908_; lean_object* v___x_3910_; uint8_t v_isShared_3911_; uint8_t v_isSharedCheck_3924_; 
v_a_3908_ = lean_ctor_get(v___x_3907_, 0);
v_isSharedCheck_3924_ = !lean_is_exclusive(v___x_3907_);
if (v_isSharedCheck_3924_ == 0)
{
v___x_3910_ = v___x_3907_;
v_isShared_3911_ = v_isSharedCheck_3924_;
goto v_resetjp_3909_;
}
else
{
lean_inc(v_a_3908_);
lean_dec(v___x_3907_);
v___x_3910_ = lean_box(0);
v_isShared_3911_ = v_isSharedCheck_3924_;
goto v_resetjp_3909_;
}
v_resetjp_3909_:
{
lean_object* v_fst_3912_; lean_object* v_snd_3913_; lean_object* v___x_3915_; uint8_t v_isShared_3916_; uint8_t v_isSharedCheck_3923_; 
v_fst_3912_ = lean_ctor_get(v_a_3908_, 0);
v_snd_3913_ = lean_ctor_get(v_a_3908_, 1);
v_isSharedCheck_3923_ = !lean_is_exclusive(v_a_3908_);
if (v_isSharedCheck_3923_ == 0)
{
v___x_3915_ = v_a_3908_;
v_isShared_3916_ = v_isSharedCheck_3923_;
goto v_resetjp_3914_;
}
else
{
lean_inc(v_snd_3913_);
lean_inc(v_fst_3912_);
lean_dec(v_a_3908_);
v___x_3915_ = lean_box(0);
v_isShared_3916_ = v_isSharedCheck_3923_;
goto v_resetjp_3914_;
}
v_resetjp_3914_:
{
lean_object* v___x_3918_; 
if (v_isShared_3916_ == 0)
{
v___x_3918_ = v___x_3915_;
goto v_reusejp_3917_;
}
else
{
lean_object* v_reuseFailAlloc_3922_; 
v_reuseFailAlloc_3922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3922_, 0, v_fst_3912_);
lean_ctor_set(v_reuseFailAlloc_3922_, 1, v_snd_3913_);
v___x_3918_ = v_reuseFailAlloc_3922_;
goto v_reusejp_3917_;
}
v_reusejp_3917_:
{
lean_object* v___x_3920_; 
if (v_isShared_3911_ == 0)
{
lean_ctor_set(v___x_3910_, 0, v___x_3918_);
v___x_3920_ = v___x_3910_;
goto v_reusejp_3919_;
}
else
{
lean_object* v_reuseFailAlloc_3921_; 
v_reuseFailAlloc_3921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3921_, 0, v___x_3918_);
v___x_3920_ = v_reuseFailAlloc_3921_;
goto v_reusejp_3919_;
}
v_reusejp_3919_:
{
return v___x_3920_;
}
}
}
}
}
else
{
return v___x_3907_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts___boxed(lean_object* v_sorts_3927_, lean_object* v_symBreak_3928_, lean_object* v_a_3929_, lean_object* v_a_3930_, lean_object* v_a_3931_, lean_object* v_a_3932_, lean_object* v_a_3933_, lean_object* v_a_3934_, lean_object* v_a_3935_){
_start:
{
uint8_t v_symBreak_boxed_3936_; lean_object* v_res_3937_; 
v_symBreak_boxed_3936_ = lean_unbox(v_symBreak_3928_);
v_res_3937_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts(v_sorts_3927_, v_symBreak_boxed_3936_, v_a_3929_, v_a_3930_, v_a_3931_, v_a_3932_, v_a_3933_, v_a_3934_);
lean_dec(v_a_3934_);
lean_dec_ref(v_a_3933_);
lean_dec(v_a_3932_);
lean_dec_ref(v_a_3931_);
lean_dec(v_a_3930_);
lean_dec_ref(v_a_3929_);
return v_res_3937_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0(lean_object* v_00_u03b2_3938_, lean_object* v_m_3939_, lean_object* v_a_3940_, lean_object* v_b_3941_){
_start:
{
lean_object* v___x_3942_; 
v___x_3942_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0___redArg(v_m_3939_, v_a_3940_, v_b_3941_);
return v___x_3942_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1(lean_object* v_upperBound_3943_, lean_object* v___x_3944_, lean_object* v___x_3945_, lean_object* v_a_3946_, lean_object* v___x_3947_, lean_object* v_a_3948_, lean_object* v___x_3949_, lean_object* v_inst_3950_, lean_object* v_R_3951_, lean_object* v_a_3952_, lean_object* v_b_3953_, lean_object* v_c_3954_, lean_object* v___y_3955_, lean_object* v___y_3956_, lean_object* v___y_3957_, lean_object* v___y_3958_, lean_object* v___y_3959_, lean_object* v___y_3960_){
_start:
{
lean_object* v___x_3962_; 
v___x_3962_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1___redArg(v_upperBound_3943_, v___x_3944_, v___x_3945_, v_a_3946_, v___x_3947_, v_a_3948_, v___x_3949_, v_a_3952_, v_b_3953_, v___y_3955_, v___y_3956_, v___y_3957_, v___y_3958_, v___y_3959_, v___y_3960_);
return v___x_3962_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1___boxed(lean_object** _args){
lean_object* v_upperBound_3963_ = _args[0];
lean_object* v___x_3964_ = _args[1];
lean_object* v___x_3965_ = _args[2];
lean_object* v_a_3966_ = _args[3];
lean_object* v___x_3967_ = _args[4];
lean_object* v_a_3968_ = _args[5];
lean_object* v___x_3969_ = _args[6];
lean_object* v_inst_3970_ = _args[7];
lean_object* v_R_3971_ = _args[8];
lean_object* v_a_3972_ = _args[9];
lean_object* v_b_3973_ = _args[10];
lean_object* v_c_3974_ = _args[11];
lean_object* v___y_3975_ = _args[12];
lean_object* v___y_3976_ = _args[13];
lean_object* v___y_3977_ = _args[14];
lean_object* v___y_3978_ = _args[15];
lean_object* v___y_3979_ = _args[16];
lean_object* v___y_3980_ = _args[17];
lean_object* v___y_3981_ = _args[18];
_start:
{
lean_object* v_res_3982_; 
v_res_3982_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1(v_upperBound_3963_, v___x_3964_, v___x_3965_, v_a_3966_, v___x_3967_, v_a_3968_, v___x_3969_, v_inst_3970_, v_R_3971_, v_a_3972_, v_b_3973_, v_c_3974_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_);
lean_dec(v___y_3980_);
lean_dec_ref(v___y_3979_);
lean_dec(v___y_3978_);
lean_dec_ref(v___y_3977_);
lean_dec(v___y_3976_);
lean_dec_ref(v___y_3975_);
lean_dec(v_a_3972_);
lean_dec_ref(v___x_3964_);
lean_dec(v_upperBound_3963_);
return v_res_3982_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2(lean_object* v_upperBound_3983_, lean_object* v___x_3984_, lean_object* v___x_3985_, lean_object* v___x_3986_, lean_object* v___x_3987_, lean_object* v_a_3988_, uint8_t v_symBreak_3989_, lean_object* v___x_3990_, lean_object* v_a_3991_, lean_object* v_a_3992_, lean_object* v___x_3993_, lean_object* v___x_3994_, lean_object* v_inst_3995_, lean_object* v_R_3996_, lean_object* v_a_3997_, lean_object* v_b_3998_, lean_object* v_c_3999_, lean_object* v___y_4000_, lean_object* v___y_4001_, lean_object* v___y_4002_, lean_object* v___y_4003_, lean_object* v___y_4004_, lean_object* v___y_4005_){
_start:
{
lean_object* v___x_4007_; 
v___x_4007_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___redArg(v_upperBound_3983_, v___x_3984_, v___x_3985_, v___x_3986_, v___x_3987_, v_a_3988_, v_symBreak_3989_, v___x_3990_, v_a_3991_, v_a_3992_, v___x_3993_, v___x_3994_, v_a_3997_, v_b_3998_, v___y_4000_, v___y_4001_, v___y_4002_, v___y_4003_, v___y_4004_, v___y_4005_);
return v___x_4007_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2___boxed(lean_object** _args){
lean_object* v_upperBound_4008_ = _args[0];
lean_object* v___x_4009_ = _args[1];
lean_object* v___x_4010_ = _args[2];
lean_object* v___x_4011_ = _args[3];
lean_object* v___x_4012_ = _args[4];
lean_object* v_a_4013_ = _args[5];
lean_object* v_symBreak_4014_ = _args[6];
lean_object* v___x_4015_ = _args[7];
lean_object* v_a_4016_ = _args[8];
lean_object* v_a_4017_ = _args[9];
lean_object* v___x_4018_ = _args[10];
lean_object* v___x_4019_ = _args[11];
lean_object* v_inst_4020_ = _args[12];
lean_object* v_R_4021_ = _args[13];
lean_object* v_a_4022_ = _args[14];
lean_object* v_b_4023_ = _args[15];
lean_object* v_c_4024_ = _args[16];
lean_object* v___y_4025_ = _args[17];
lean_object* v___y_4026_ = _args[18];
lean_object* v___y_4027_ = _args[19];
lean_object* v___y_4028_ = _args[20];
lean_object* v___y_4029_ = _args[21];
lean_object* v___y_4030_ = _args[22];
lean_object* v___y_4031_ = _args[23];
_start:
{
uint8_t v_symBreak_boxed_4032_; lean_object* v_res_4033_; 
v_symBreak_boxed_4032_ = lean_unbox(v_symBreak_4014_);
v_res_4033_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__2(v_upperBound_4008_, v___x_4009_, v___x_4010_, v___x_4011_, v___x_4012_, v_a_4013_, v_symBreak_boxed_4032_, v___x_4015_, v_a_4016_, v_a_4017_, v___x_4018_, v___x_4019_, v_inst_4020_, v_R_4021_, v_a_4022_, v_b_4023_, v_c_4024_, v___y_4025_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_, v___y_4030_);
lean_dec(v___y_4030_);
lean_dec_ref(v___y_4029_);
lean_dec(v___y_4028_);
lean_dec_ref(v___y_4027_);
lean_dec(v___y_4026_);
lean_dec_ref(v___y_4025_);
lean_dec(v___x_4019_);
lean_dec_ref(v___x_4009_);
lean_dec(v_upperBound_4008_);
return v_res_4033_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__0(lean_object* v_00_u03b2_4034_, lean_object* v_a_4035_, lean_object* v_x_4036_){
_start:
{
uint8_t v___x_4037_; 
v___x_4037_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__0___redArg(v_a_4035_, v_x_4036_);
return v___x_4037_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__0___boxed(lean_object* v_00_u03b2_4038_, lean_object* v_a_4039_, lean_object* v_x_4040_){
_start:
{
uint8_t v_res_4041_; lean_object* v_r_4042_; 
v_res_4041_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__0(v_00_u03b2_4038_, v_a_4039_, v_x_4040_);
lean_dec(v_x_4040_);
lean_dec(v_a_4039_);
v_r_4042_ = lean_box(v_res_4041_);
return v_r_4042_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__1(lean_object* v_00_u03b2_4043_, lean_object* v_data_4044_){
_start:
{
lean_object* v___x_4045_; 
v___x_4045_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__1___redArg(v_data_4044_);
return v___x_4045_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__2(lean_object* v_00_u03b2_4046_, lean_object* v_a_4047_, lean_object* v_b_4048_, lean_object* v_x_4049_){
_start:
{
lean_object* v___x_4050_; 
v___x_4050_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__2___redArg(v_a_4047_, v_b_4048_, v_x_4049_);
return v___x_4050_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1_spec__4(lean_object* v_upperBound_4051_, lean_object* v___x_4052_, lean_object* v___x_4053_, lean_object* v_a_4054_, lean_object* v___x_4055_, lean_object* v_a_4056_, lean_object* v___x_4057_, lean_object* v_inst_4058_, lean_object* v_R_4059_, lean_object* v_a_4060_, lean_object* v_b_4061_, lean_object* v_c_4062_, lean_object* v___y_4063_, lean_object* v___y_4064_, lean_object* v___y_4065_, lean_object* v___y_4066_, lean_object* v___y_4067_, lean_object* v___y_4068_){
_start:
{
lean_object* v___x_4070_; 
v___x_4070_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1_spec__4___redArg(v_upperBound_4051_, v___x_4052_, v___x_4053_, v_a_4054_, v___x_4055_, v_a_4056_, v___x_4057_, v_a_4060_, v_b_4061_, v___y_4063_, v___y_4064_, v___y_4065_, v___y_4066_, v___y_4067_, v___y_4068_);
return v___x_4070_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1_spec__4___boxed(lean_object** _args){
lean_object* v_upperBound_4071_ = _args[0];
lean_object* v___x_4072_ = _args[1];
lean_object* v___x_4073_ = _args[2];
lean_object* v_a_4074_ = _args[3];
lean_object* v___x_4075_ = _args[4];
lean_object* v_a_4076_ = _args[5];
lean_object* v___x_4077_ = _args[6];
lean_object* v_inst_4078_ = _args[7];
lean_object* v_R_4079_ = _args[8];
lean_object* v_a_4080_ = _args[9];
lean_object* v_b_4081_ = _args[10];
lean_object* v_c_4082_ = _args[11];
lean_object* v___y_4083_ = _args[12];
lean_object* v___y_4084_ = _args[13];
lean_object* v___y_4085_ = _args[14];
lean_object* v___y_4086_ = _args[15];
lean_object* v___y_4087_ = _args[16];
lean_object* v___y_4088_ = _args[17];
lean_object* v___y_4089_ = _args[18];
_start:
{
lean_object* v_res_4090_; 
v_res_4090_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__1_spec__4(v_upperBound_4071_, v___x_4072_, v___x_4073_, v_a_4074_, v___x_4075_, v_a_4076_, v___x_4077_, v_inst_4078_, v_R_4079_, v_a_4080_, v_b_4081_, v_c_4082_, v___y_4083_, v___y_4084_, v___y_4085_, v___y_4086_, v___y_4087_, v___y_4088_);
lean_dec(v___y_4088_);
lean_dec_ref(v___y_4087_);
lean_dec(v___y_4086_);
lean_dec_ref(v___y_4085_);
lean_dec(v___y_4084_);
lean_dec_ref(v___y_4083_);
lean_dec_ref(v___x_4072_);
lean_dec(v_upperBound_4071_);
return v_res_4090_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_4091_, lean_object* v_i_4092_, lean_object* v_source_4093_, lean_object* v_target_4094_){
_start:
{
lean_object* v___x_4095_; 
v___x_4095_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__1_spec__2___redArg(v_i_4092_, v_source_4093_, v_target_4094_);
return v___x_4095_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__1_spec__2_spec__7(lean_object* v_00_u03b2_4096_, lean_object* v_x_4097_, lean_object* v_x_4098_){
_start:
{
lean_object* v___x_4099_; 
v___x_4099_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts_spec__0_spec__1_spec__2_spec__7___redArg(v_x_4097_, v_x_4098_);
return v___x_4099_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__2___redArg___lam__0(lean_object* v_x_4100_, lean_object* v___y_4101_, lean_object* v___y_4102_, lean_object* v___y_4103_, lean_object* v___y_4104_, lean_object* v___y_4105_, lean_object* v___y_4106_){
_start:
{
lean_object* v___x_4108_; 
lean_inc(v___y_4102_);
lean_inc_ref(v___y_4101_);
v___x_4108_ = lean_apply_7(v_x_4100_, v___y_4101_, v___y_4102_, v___y_4103_, v___y_4104_, v___y_4105_, v___y_4106_, lean_box(0));
return v___x_4108_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__2___redArg___lam__0___boxed(lean_object* v_x_4109_, lean_object* v___y_4110_, lean_object* v___y_4111_, lean_object* v___y_4112_, lean_object* v___y_4113_, lean_object* v___y_4114_, lean_object* v___y_4115_, lean_object* v___y_4116_){
_start:
{
lean_object* v_res_4117_; 
v_res_4117_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__2___redArg___lam__0(v_x_4109_, v___y_4110_, v___y_4111_, v___y_4112_, v___y_4113_, v___y_4114_, v___y_4115_);
lean_dec(v___y_4111_);
lean_dec_ref(v___y_4110_);
return v_res_4117_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__2___redArg(lean_object* v_mvarId_4118_, lean_object* v_x_4119_, lean_object* v___y_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_, lean_object* v___y_4123_, lean_object* v___y_4124_, lean_object* v___y_4125_){
_start:
{
lean_object* v___f_4127_; lean_object* v___x_4128_; 
lean_inc(v___y_4121_);
lean_inc_ref(v___y_4120_);
v___f_4127_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__2___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_4127_, 0, v_x_4119_);
lean_closure_set(v___f_4127_, 1, v___y_4120_);
lean_closure_set(v___f_4127_, 2, v___y_4121_);
v___x_4128_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_4118_, v___f_4127_, v___y_4122_, v___y_4123_, v___y_4124_, v___y_4125_);
if (lean_obj_tag(v___x_4128_) == 0)
{
return v___x_4128_;
}
else
{
lean_object* v_a_4129_; lean_object* v___x_4131_; uint8_t v_isShared_4132_; uint8_t v_isSharedCheck_4136_; 
v_a_4129_ = lean_ctor_get(v___x_4128_, 0);
v_isSharedCheck_4136_ = !lean_is_exclusive(v___x_4128_);
if (v_isSharedCheck_4136_ == 0)
{
v___x_4131_ = v___x_4128_;
v_isShared_4132_ = v_isSharedCheck_4136_;
goto v_resetjp_4130_;
}
else
{
lean_inc(v_a_4129_);
lean_dec(v___x_4128_);
v___x_4131_ = lean_box(0);
v_isShared_4132_ = v_isSharedCheck_4136_;
goto v_resetjp_4130_;
}
v_resetjp_4130_:
{
lean_object* v___x_4134_; 
if (v_isShared_4132_ == 0)
{
v___x_4134_ = v___x_4131_;
goto v_reusejp_4133_;
}
else
{
lean_object* v_reuseFailAlloc_4135_; 
v_reuseFailAlloc_4135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4135_, 0, v_a_4129_);
v___x_4134_ = v_reuseFailAlloc_4135_;
goto v_reusejp_4133_;
}
v_reusejp_4133_:
{
return v___x_4134_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__2___redArg___boxed(lean_object* v_mvarId_4137_, lean_object* v_x_4138_, lean_object* v___y_4139_, lean_object* v___y_4140_, lean_object* v___y_4141_, lean_object* v___y_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_){
_start:
{
lean_object* v_res_4146_; 
v_res_4146_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__2___redArg(v_mvarId_4137_, v_x_4138_, v___y_4139_, v___y_4140_, v___y_4141_, v___y_4142_, v___y_4143_, v___y_4144_);
lean_dec(v___y_4144_);
lean_dec_ref(v___y_4143_);
lean_dec(v___y_4142_);
lean_dec_ref(v___y_4141_);
lean_dec(v___y_4140_);
lean_dec_ref(v___y_4139_);
return v_res_4146_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__2(lean_object* v_00_u03b1_4147_, lean_object* v_mvarId_4148_, lean_object* v_x_4149_, lean_object* v___y_4150_, lean_object* v___y_4151_, lean_object* v___y_4152_, lean_object* v___y_4153_, lean_object* v___y_4154_, lean_object* v___y_4155_){
_start:
{
lean_object* v___x_4157_; 
v___x_4157_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__2___redArg(v_mvarId_4148_, v_x_4149_, v___y_4150_, v___y_4151_, v___y_4152_, v___y_4153_, v___y_4154_, v___y_4155_);
return v___x_4157_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__2___boxed(lean_object* v_00_u03b1_4158_, lean_object* v_mvarId_4159_, lean_object* v_x_4160_, lean_object* v___y_4161_, lean_object* v___y_4162_, lean_object* v___y_4163_, lean_object* v___y_4164_, lean_object* v___y_4165_, lean_object* v___y_4166_, lean_object* v___y_4167_){
_start:
{
lean_object* v_res_4168_; 
v_res_4168_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__2(v_00_u03b1_4158_, v_mvarId_4159_, v_x_4160_, v___y_4161_, v___y_4162_, v___y_4163_, v___y_4164_, v___y_4165_, v___y_4166_);
lean_dec(v___y_4166_);
lean_dec_ref(v___y_4165_);
lean_dec(v___y_4164_);
lean_dec_ref(v___y_4163_);
lean_dec(v___y_4162_);
lean_dec_ref(v___y_4161_);
return v_res_4168_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__1(size_t v_sz_4169_, size_t v_i_4170_, lean_object* v_bs_4171_, lean_object* v___y_4172_, lean_object* v___y_4173_, lean_object* v___y_4174_, lean_object* v___y_4175_, lean_object* v___y_4176_, lean_object* v___y_4177_, lean_object* v___y_4178_, lean_object* v___y_4179_){
_start:
{
uint8_t v___x_4181_; 
v___x_4181_ = lean_usize_dec_lt(v_i_4170_, v_sz_4169_);
if (v___x_4181_ == 0)
{
lean_object* v___x_4182_; 
v___x_4182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4182_, 0, v_bs_4171_);
return v___x_4182_;
}
else
{
lean_object* v_v_4183_; lean_object* v___x_4184_; lean_object* v_bs_x27_4185_; lean_object* v___x_4186_; 
v_v_4183_ = lean_array_uget(v_bs_4171_, v_i_4170_);
v___x_4184_ = lean_unsigned_to_nat(0u);
v_bs_x27_4185_ = lean_array_uset(v_bs_4171_, v_i_4170_, v___x_4184_);
v___x_4186_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified(v_v_4183_, v___y_4172_, v___y_4173_, v___y_4174_, v___y_4175_, v___y_4176_, v___y_4177_, v___y_4178_, v___y_4179_);
if (lean_obj_tag(v___x_4186_) == 0)
{
lean_object* v_a_4187_; size_t v___x_4188_; size_t v___x_4189_; lean_object* v___x_4190_; 
v_a_4187_ = lean_ctor_get(v___x_4186_, 0);
lean_inc(v_a_4187_);
lean_dec_ref_known(v___x_4186_, 1);
v___x_4188_ = ((size_t)1ULL);
v___x_4189_ = lean_usize_add(v_i_4170_, v___x_4188_);
v___x_4190_ = lean_array_uset(v_bs_x27_4185_, v_i_4170_, v_a_4187_);
v_i_4170_ = v___x_4189_;
v_bs_4171_ = v___x_4190_;
goto _start;
}
else
{
lean_object* v_a_4192_; lean_object* v___x_4194_; uint8_t v_isShared_4195_; uint8_t v_isSharedCheck_4199_; 
lean_dec_ref(v_bs_x27_4185_);
v_a_4192_ = lean_ctor_get(v___x_4186_, 0);
v_isSharedCheck_4199_ = !lean_is_exclusive(v___x_4186_);
if (v_isSharedCheck_4199_ == 0)
{
v___x_4194_ = v___x_4186_;
v_isShared_4195_ = v_isSharedCheck_4199_;
goto v_resetjp_4193_;
}
else
{
lean_inc(v_a_4192_);
lean_dec(v___x_4186_);
v___x_4194_ = lean_box(0);
v_isShared_4195_ = v_isSharedCheck_4199_;
goto v_resetjp_4193_;
}
v_resetjp_4193_:
{
lean_object* v___x_4197_; 
if (v_isShared_4195_ == 0)
{
v___x_4197_ = v___x_4194_;
goto v_reusejp_4196_;
}
else
{
lean_object* v_reuseFailAlloc_4198_; 
v_reuseFailAlloc_4198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4198_, 0, v_a_4192_);
v___x_4197_ = v_reuseFailAlloc_4198_;
goto v_reusejp_4196_;
}
v_reusejp_4196_:
{
return v___x_4197_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__1___boxed(lean_object* v_sz_4200_, lean_object* v_i_4201_, lean_object* v_bs_4202_, lean_object* v___y_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_, lean_object* v___y_4206_, lean_object* v___y_4207_, lean_object* v___y_4208_, lean_object* v___y_4209_, lean_object* v___y_4210_, lean_object* v___y_4211_){
_start:
{
size_t v_sz_boxed_4212_; size_t v_i_boxed_4213_; lean_object* v_res_4214_; 
v_sz_boxed_4212_ = lean_unbox_usize(v_sz_4200_);
lean_dec(v_sz_4200_);
v_i_boxed_4213_ = lean_unbox_usize(v_i_4201_);
lean_dec(v_i_4201_);
v_res_4214_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__1(v_sz_boxed_4212_, v_i_boxed_4213_, v_bs_4202_, v___y_4203_, v___y_4204_, v___y_4205_, v___y_4206_, v___y_4207_, v___y_4208_, v___y_4209_, v___y_4210_);
lean_dec(v___y_4210_);
lean_dec_ref(v___y_4209_);
lean_dec(v___y_4208_);
lean_dec_ref(v___y_4207_);
lean_dec(v___y_4206_);
lean_dec_ref(v___y_4205_);
lean_dec(v___y_4204_);
lean_dec_ref(v___y_4203_);
return v_res_4214_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__0(size_t v_sz_4215_, size_t v_i_4216_, lean_object* v_bs_4217_, lean_object* v___y_4218_, lean_object* v___y_4219_, lean_object* v___y_4220_, lean_object* v___y_4221_, lean_object* v___y_4222_, lean_object* v___y_4223_, lean_object* v___y_4224_, lean_object* v___y_4225_){
_start:
{
uint8_t v___x_4227_; 
v___x_4227_ = lean_usize_dec_lt(v_i_4216_, v_sz_4215_);
if (v___x_4227_ == 0)
{
lean_object* v___x_4228_; 
v___x_4228_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4228_, 0, v_bs_4217_);
return v___x_4228_;
}
else
{
lean_object* v_v_4229_; lean_object* v___x_4230_; lean_object* v_bs_x27_4231_; lean_object* v___x_4232_; 
v_v_4229_ = lean_array_uget(v_bs_4217_, v_i_4216_);
v___x_4230_ = lean_unsigned_to_nat(0u);
v_bs_x27_4231_ = lean_array_uset(v_bs_4217_, v_i_4216_, v___x_4230_);
v___x_4232_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateGround(v_v_4229_, v___y_4218_, v___y_4219_, v___y_4220_, v___y_4221_, v___y_4222_, v___y_4223_, v___y_4224_, v___y_4225_);
if (lean_obj_tag(v___x_4232_) == 0)
{
lean_object* v_a_4233_; size_t v___x_4234_; size_t v___x_4235_; lean_object* v___x_4236_; 
v_a_4233_ = lean_ctor_get(v___x_4232_, 0);
lean_inc(v_a_4233_);
lean_dec_ref_known(v___x_4232_, 1);
v___x_4234_ = ((size_t)1ULL);
v___x_4235_ = lean_usize_add(v_i_4216_, v___x_4234_);
v___x_4236_ = lean_array_uset(v_bs_x27_4231_, v_i_4216_, v_a_4233_);
v_i_4216_ = v___x_4235_;
v_bs_4217_ = v___x_4236_;
goto _start;
}
else
{
lean_object* v_a_4238_; lean_object* v___x_4240_; uint8_t v_isShared_4241_; uint8_t v_isSharedCheck_4245_; 
lean_dec_ref(v_bs_x27_4231_);
v_a_4238_ = lean_ctor_get(v___x_4232_, 0);
v_isSharedCheck_4245_ = !lean_is_exclusive(v___x_4232_);
if (v_isSharedCheck_4245_ == 0)
{
v___x_4240_ = v___x_4232_;
v_isShared_4241_ = v_isSharedCheck_4245_;
goto v_resetjp_4239_;
}
else
{
lean_inc(v_a_4238_);
lean_dec(v___x_4232_);
v___x_4240_ = lean_box(0);
v_isShared_4241_ = v_isSharedCheck_4245_;
goto v_resetjp_4239_;
}
v_resetjp_4239_:
{
lean_object* v___x_4243_; 
if (v_isShared_4241_ == 0)
{
v___x_4243_ = v___x_4240_;
goto v_reusejp_4242_;
}
else
{
lean_object* v_reuseFailAlloc_4244_; 
v_reuseFailAlloc_4244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4244_, 0, v_a_4238_);
v___x_4243_ = v_reuseFailAlloc_4244_;
goto v_reusejp_4242_;
}
v_reusejp_4242_:
{
return v___x_4243_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__0___boxed(lean_object* v_sz_4246_, lean_object* v_i_4247_, lean_object* v_bs_4248_, lean_object* v___y_4249_, lean_object* v___y_4250_, lean_object* v___y_4251_, lean_object* v___y_4252_, lean_object* v___y_4253_, lean_object* v___y_4254_, lean_object* v___y_4255_, lean_object* v___y_4256_, lean_object* v___y_4257_){
_start:
{
size_t v_sz_boxed_4258_; size_t v_i_boxed_4259_; lean_object* v_res_4260_; 
v_sz_boxed_4258_ = lean_unbox_usize(v_sz_4246_);
lean_dec(v_sz_4246_);
v_i_boxed_4259_ = lean_unbox_usize(v_i_4247_);
lean_dec(v_i_4247_);
v_res_4260_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__0(v_sz_boxed_4258_, v_i_boxed_4259_, v_bs_4248_, v___y_4249_, v___y_4250_, v___y_4251_, v___y_4252_, v___y_4253_, v___y_4254_, v___y_4255_, v___y_4256_);
lean_dec(v___y_4256_);
lean_dec_ref(v___y_4255_);
lean_dec(v___y_4254_);
lean_dec_ref(v___y_4253_);
lean_dec(v___y_4252_);
lean_dec_ref(v___y_4251_);
lean_dec(v___y_4250_);
lean_dec_ref(v___y_4249_);
return v_res_4260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec___lam__0(size_t v_sz_4261_, size_t v___x_4262_, lean_object* v_groundFacts_4263_, lean_object* v_quantifiedFacts_4264_, lean_object* v_snd_4265_, lean_object* v_fst_4266_, lean_object* v_sortMap_4267_, lean_object* v_a_4268_, lean_object* v___y_4269_, lean_object* v___y_4270_, lean_object* v___y_4271_, lean_object* v___y_4272_, lean_object* v___y_4273_, lean_object* v___y_4274_, lean_object* v___y_4275_, lean_object* v___y_4276_){
_start:
{
lean_object* v___x_4278_; 
v___x_4278_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__0(v_sz_4261_, v___x_4262_, v_groundFacts_4263_, v___y_4269_, v___y_4270_, v___y_4271_, v___y_4272_, v___y_4273_, v___y_4274_, v___y_4275_, v___y_4276_);
if (lean_obj_tag(v___x_4278_) == 0)
{
lean_object* v_a_4279_; size_t v_sz_4280_; lean_object* v___x_4281_; 
v_a_4279_ = lean_ctor_get(v___x_4278_, 0);
lean_inc(v_a_4279_);
lean_dec_ref_known(v___x_4278_, 1);
v_sz_4280_ = lean_array_size(v_quantifiedFacts_4264_);
v___x_4281_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__1(v_sz_4280_, v___x_4262_, v_quantifiedFacts_4264_, v___y_4269_, v___y_4270_, v___y_4271_, v___y_4272_, v___y_4273_, v___y_4274_, v___y_4275_, v___y_4276_);
if (lean_obj_tag(v___x_4281_) == 0)
{
lean_object* v_a_4282_; lean_object* v___x_4284_; uint8_t v_isShared_4285_; uint8_t v_isSharedCheck_4291_; 
v_a_4282_ = lean_ctor_get(v___x_4281_, 0);
v_isSharedCheck_4291_ = !lean_is_exclusive(v___x_4281_);
if (v_isSharedCheck_4291_ == 0)
{
v___x_4284_ = v___x_4281_;
v_isShared_4285_ = v_isSharedCheck_4291_;
goto v_resetjp_4283_;
}
else
{
lean_inc(v_a_4282_);
lean_dec(v___x_4281_);
v___x_4284_ = lean_box(0);
v_isShared_4285_ = v_isSharedCheck_4291_;
goto v_resetjp_4283_;
}
v_resetjp_4283_:
{
lean_object* v___x_4286_; lean_object* v___x_4287_; lean_object* v___x_4289_; 
v___x_4286_ = l_Array_append___redArg(v_a_4279_, v_snd_4265_);
v___x_4287_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4287_, 0, v_fst_4266_);
lean_ctor_set(v___x_4287_, 1, v_sortMap_4267_);
lean_ctor_set(v___x_4287_, 2, v_a_4268_);
lean_ctor_set(v___x_4287_, 3, v___x_4286_);
lean_ctor_set(v___x_4287_, 4, v_a_4282_);
if (v_isShared_4285_ == 0)
{
lean_ctor_set(v___x_4284_, 0, v___x_4287_);
v___x_4289_ = v___x_4284_;
goto v_reusejp_4288_;
}
else
{
lean_object* v_reuseFailAlloc_4290_; 
v_reuseFailAlloc_4290_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4290_, 0, v___x_4287_);
v___x_4289_ = v_reuseFailAlloc_4290_;
goto v_reusejp_4288_;
}
v_reusejp_4288_:
{
return v___x_4289_;
}
}
}
else
{
lean_object* v_a_4292_; lean_object* v___x_4294_; uint8_t v_isShared_4295_; uint8_t v_isSharedCheck_4299_; 
lean_dec(v_a_4279_);
lean_dec_ref(v_a_4268_);
lean_dec_ref(v_sortMap_4267_);
lean_dec_ref(v_fst_4266_);
v_a_4292_ = lean_ctor_get(v___x_4281_, 0);
v_isSharedCheck_4299_ = !lean_is_exclusive(v___x_4281_);
if (v_isSharedCheck_4299_ == 0)
{
v___x_4294_ = v___x_4281_;
v_isShared_4295_ = v_isSharedCheck_4299_;
goto v_resetjp_4293_;
}
else
{
lean_inc(v_a_4292_);
lean_dec(v___x_4281_);
v___x_4294_ = lean_box(0);
v_isShared_4295_ = v_isSharedCheck_4299_;
goto v_resetjp_4293_;
}
v_resetjp_4293_:
{
lean_object* v___x_4297_; 
if (v_isShared_4295_ == 0)
{
v___x_4297_ = v___x_4294_;
goto v_reusejp_4296_;
}
else
{
lean_object* v_reuseFailAlloc_4298_; 
v_reuseFailAlloc_4298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4298_, 0, v_a_4292_);
v___x_4297_ = v_reuseFailAlloc_4298_;
goto v_reusejp_4296_;
}
v_reusejp_4296_:
{
return v___x_4297_;
}
}
}
}
else
{
lean_object* v_a_4300_; lean_object* v___x_4302_; uint8_t v_isShared_4303_; uint8_t v_isSharedCheck_4307_; 
lean_dec_ref(v_a_4268_);
lean_dec_ref(v_sortMap_4267_);
lean_dec_ref(v_fst_4266_);
lean_dec_ref(v_quantifiedFacts_4264_);
v_a_4300_ = lean_ctor_get(v___x_4278_, 0);
v_isSharedCheck_4307_ = !lean_is_exclusive(v___x_4278_);
if (v_isSharedCheck_4307_ == 0)
{
v___x_4302_ = v___x_4278_;
v_isShared_4303_ = v_isSharedCheck_4307_;
goto v_resetjp_4301_;
}
else
{
lean_inc(v_a_4300_);
lean_dec(v___x_4278_);
v___x_4302_ = lean_box(0);
v_isShared_4303_ = v_isSharedCheck_4307_;
goto v_resetjp_4301_;
}
v_resetjp_4301_:
{
lean_object* v___x_4305_; 
if (v_isShared_4303_ == 0)
{
v___x_4305_ = v___x_4302_;
goto v_reusejp_4304_;
}
else
{
lean_object* v_reuseFailAlloc_4306_; 
v_reuseFailAlloc_4306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4306_, 0, v_a_4300_);
v___x_4305_ = v_reuseFailAlloc_4306_;
goto v_reusejp_4304_;
}
v_reusejp_4304_:
{
return v___x_4305_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec___lam__0___boxed(lean_object** _args){
lean_object* v_sz_4308_ = _args[0];
lean_object* v___x_4309_ = _args[1];
lean_object* v_groundFacts_4310_ = _args[2];
lean_object* v_quantifiedFacts_4311_ = _args[3];
lean_object* v_snd_4312_ = _args[4];
lean_object* v_fst_4313_ = _args[5];
lean_object* v_sortMap_4314_ = _args[6];
lean_object* v_a_4315_ = _args[7];
lean_object* v___y_4316_ = _args[8];
lean_object* v___y_4317_ = _args[9];
lean_object* v___y_4318_ = _args[10];
lean_object* v___y_4319_ = _args[11];
lean_object* v___y_4320_ = _args[12];
lean_object* v___y_4321_ = _args[13];
lean_object* v___y_4322_ = _args[14];
lean_object* v___y_4323_ = _args[15];
lean_object* v___y_4324_ = _args[16];
_start:
{
size_t v_sz_boxed_4325_; size_t v___x_3862__boxed_4326_; lean_object* v_res_4327_; 
v_sz_boxed_4325_ = lean_unbox_usize(v_sz_4308_);
lean_dec(v_sz_4308_);
v___x_3862__boxed_4326_ = lean_unbox_usize(v___x_4309_);
lean_dec(v___x_4309_);
v_res_4327_ = l_Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec___lam__0(v_sz_boxed_4325_, v___x_3862__boxed_4326_, v_groundFacts_4310_, v_quantifiedFacts_4311_, v_snd_4312_, v_fst_4313_, v_sortMap_4314_, v_a_4315_, v___y_4316_, v___y_4317_, v___y_4318_, v___y_4319_, v___y_4320_, v___y_4321_, v___y_4322_, v___y_4323_);
lean_dec(v___y_4323_);
lean_dec_ref(v___y_4322_);
lean_dec(v___y_4321_);
lean_dec_ref(v___y_4320_);
lean_dec(v___y_4319_);
lean_dec_ref(v___y_4318_);
lean_dec(v___y_4317_);
lean_dec_ref(v___y_4316_);
lean_dec_ref(v_snd_4312_);
return v_res_4327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec___lam__1(lean_object* v_sortInfo_4328_, uint8_t v_symBreak_4329_, lean_object* v_predInfo_4330_, lean_object* v_sortMap_4331_, lean_object* v_groundFacts_4332_, lean_object* v_quantifiedFacts_4333_, lean_object* v___y_4334_, lean_object* v___y_4335_, lean_object* v___y_4336_, lean_object* v___y_4337_, lean_object* v___y_4338_, lean_object* v___y_4339_){
_start:
{
lean_object* v___x_4341_; 
v___x_4341_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateSorts(v_sortInfo_4328_, v_symBreak_4329_, v___y_4334_, v___y_4335_, v___y_4336_, v___y_4337_, v___y_4338_, v___y_4339_);
if (lean_obj_tag(v___x_4341_) == 0)
{
lean_object* v_a_4342_; lean_object* v_fst_4343_; lean_object* v_snd_4344_; lean_object* v___x_4345_; 
v_a_4342_ = lean_ctor_get(v___x_4341_, 0);
lean_inc(v_a_4342_);
lean_dec_ref_known(v___x_4341_, 1);
v_fst_4343_ = lean_ctor_get(v_a_4342_, 0);
lean_inc(v_fst_4343_);
v_snd_4344_ = lean_ctor_get(v_a_4342_, 1);
lean_inc(v_snd_4344_);
lean_dec(v_a_4342_);
v___x_4345_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds(v_predInfo_4330_, v_fst_4343_, v___y_4334_, v___y_4335_, v___y_4336_, v___y_4337_, v___y_4338_, v___y_4339_);
if (lean_obj_tag(v___x_4345_) == 0)
{
lean_object* v_a_4346_; lean_object* v___x_4347_; lean_object* v___x_4348_; size_t v_sz_4349_; lean_object* v___x_4350_; lean_object* v___x_4351_; lean_object* v___f_4352_; lean_object* v___x_4353_; 
v_a_4346_ = lean_ctor_get(v___x_4345_, 0);
lean_inc_n(v_a_4346_, 2);
lean_dec_ref_known(v___x_4345_, 1);
v___x_4347_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds___closed__0, &l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds___closed__0_once, _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translatePreds___closed__0);
lean_inc_ref(v_sortMap_4331_);
lean_inc(v_fst_4343_);
v___x_4348_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4348_, 0, v_a_4346_);
lean_ctor_set(v___x_4348_, 1, v_fst_4343_);
lean_ctor_set(v___x_4348_, 2, v_sortMap_4331_);
lean_ctor_set(v___x_4348_, 3, v___x_4347_);
v_sz_4349_ = lean_array_size(v_groundFacts_4332_);
v___x_4350_ = lean_box_usize(v_sz_4349_);
v___x_4351_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_translateQuantified___lam__2___boxed__const__1));
v___f_4352_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec___lam__0___boxed), 17, 8);
lean_closure_set(v___f_4352_, 0, v___x_4350_);
lean_closure_set(v___f_4352_, 1, v___x_4351_);
lean_closure_set(v___f_4352_, 2, v_groundFacts_4332_);
lean_closure_set(v___f_4352_, 3, v_quantifiedFacts_4333_);
lean_closure_set(v___f_4352_, 4, v_snd_4344_);
lean_closure_set(v___f_4352_, 5, v_fst_4343_);
lean_closure_set(v___f_4352_, 6, v_sortMap_4331_);
lean_closure_set(v___f_4352_, 7, v_a_4346_);
v___x_4353_ = l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_TranslateExprM_run___redArg(v___x_4348_, v___f_4352_, v___y_4334_, v___y_4335_, v___y_4336_, v___y_4337_, v___y_4338_, v___y_4339_);
return v___x_4353_;
}
else
{
lean_object* v_a_4354_; lean_object* v___x_4356_; uint8_t v_isShared_4357_; uint8_t v_isSharedCheck_4361_; 
lean_dec(v_snd_4344_);
lean_dec(v_fst_4343_);
lean_dec_ref(v_quantifiedFacts_4333_);
lean_dec_ref(v_groundFacts_4332_);
lean_dec_ref(v_sortMap_4331_);
v_a_4354_ = lean_ctor_get(v___x_4345_, 0);
v_isSharedCheck_4361_ = !lean_is_exclusive(v___x_4345_);
if (v_isSharedCheck_4361_ == 0)
{
v___x_4356_ = v___x_4345_;
v_isShared_4357_ = v_isSharedCheck_4361_;
goto v_resetjp_4355_;
}
else
{
lean_inc(v_a_4354_);
lean_dec(v___x_4345_);
v___x_4356_ = lean_box(0);
v_isShared_4357_ = v_isSharedCheck_4361_;
goto v_resetjp_4355_;
}
v_resetjp_4355_:
{
lean_object* v___x_4359_; 
if (v_isShared_4357_ == 0)
{
v___x_4359_ = v___x_4356_;
goto v_reusejp_4358_;
}
else
{
lean_object* v_reuseFailAlloc_4360_; 
v_reuseFailAlloc_4360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4360_, 0, v_a_4354_);
v___x_4359_ = v_reuseFailAlloc_4360_;
goto v_reusejp_4358_;
}
v_reusejp_4358_:
{
return v___x_4359_;
}
}
}
}
else
{
lean_object* v_a_4362_; lean_object* v___x_4364_; uint8_t v_isShared_4365_; uint8_t v_isSharedCheck_4369_; 
lean_dec_ref(v_quantifiedFacts_4333_);
lean_dec_ref(v_groundFacts_4332_);
lean_dec_ref(v_sortMap_4331_);
v_a_4362_ = lean_ctor_get(v___x_4341_, 0);
v_isSharedCheck_4369_ = !lean_is_exclusive(v___x_4341_);
if (v_isSharedCheck_4369_ == 0)
{
v___x_4364_ = v___x_4341_;
v_isShared_4365_ = v_isSharedCheck_4369_;
goto v_resetjp_4363_;
}
else
{
lean_inc(v_a_4362_);
lean_dec(v___x_4341_);
v___x_4364_ = lean_box(0);
v_isShared_4365_ = v_isSharedCheck_4369_;
goto v_resetjp_4363_;
}
v_resetjp_4363_:
{
lean_object* v___x_4367_; 
if (v_isShared_4365_ == 0)
{
v___x_4367_ = v___x_4364_;
goto v_reusejp_4366_;
}
else
{
lean_object* v_reuseFailAlloc_4368_; 
v_reuseFailAlloc_4368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4368_, 0, v_a_4362_);
v___x_4367_ = v_reuseFailAlloc_4368_;
goto v_reusejp_4366_;
}
v_reusejp_4366_:
{
return v___x_4367_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec___lam__1___boxed(lean_object* v_sortInfo_4370_, lean_object* v_symBreak_4371_, lean_object* v_predInfo_4372_, lean_object* v_sortMap_4373_, lean_object* v_groundFacts_4374_, lean_object* v_quantifiedFacts_4375_, lean_object* v___y_4376_, lean_object* v___y_4377_, lean_object* v___y_4378_, lean_object* v___y_4379_, lean_object* v___y_4380_, lean_object* v___y_4381_, lean_object* v___y_4382_){
_start:
{
uint8_t v_symBreak_boxed_4383_; lean_object* v_res_4384_; 
v_symBreak_boxed_4383_ = lean_unbox(v_symBreak_4371_);
v_res_4384_ = l_Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec___lam__1(v_sortInfo_4370_, v_symBreak_boxed_4383_, v_predInfo_4372_, v_sortMap_4373_, v_groundFacts_4374_, v_quantifiedFacts_4375_, v___y_4376_, v___y_4377_, v___y_4378_, v___y_4379_, v___y_4380_, v___y_4381_);
lean_dec(v___y_4381_);
lean_dec_ref(v___y_4380_);
lean_dec(v___y_4379_);
lean_dec_ref(v___y_4378_);
lean_dec(v___y_4377_);
lean_dec_ref(v___y_4376_);
lean_dec_ref(v_predInfo_4372_);
return v_res_4384_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec(lean_object* v_problem_4385_, lean_object* v_g_4386_, uint8_t v_symBreak_4387_, lean_object* v_a_4388_, lean_object* v_a_4389_, lean_object* v_a_4390_, lean_object* v_a_4391_, lean_object* v_a_4392_, lean_object* v_a_4393_){
_start:
{
lean_object* v_sortInfo_4395_; lean_object* v_sortMap_4396_; lean_object* v_predInfo_4397_; lean_object* v_groundFacts_4398_; lean_object* v_quantifiedFacts_4399_; lean_object* v___x_4400_; lean_object* v___f_4401_; lean_object* v___x_4402_; 
v_sortInfo_4395_ = lean_ctor_get(v_problem_4385_, 0);
lean_inc_ref(v_sortInfo_4395_);
v_sortMap_4396_ = lean_ctor_get(v_problem_4385_, 1);
lean_inc_ref(v_sortMap_4396_);
v_predInfo_4397_ = lean_ctor_get(v_problem_4385_, 2);
lean_inc_ref(v_predInfo_4397_);
v_groundFacts_4398_ = lean_ctor_get(v_problem_4385_, 3);
lean_inc_ref(v_groundFacts_4398_);
v_quantifiedFacts_4399_ = lean_ctor_get(v_problem_4385_, 4);
lean_inc_ref(v_quantifiedFacts_4399_);
lean_dec_ref(v_problem_4385_);
v___x_4400_ = lean_box(v_symBreak_4387_);
v___f_4401_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec___lam__1___boxed), 13, 6);
lean_closure_set(v___f_4401_, 0, v_sortInfo_4395_);
lean_closure_set(v___f_4401_, 1, v___x_4400_);
lean_closure_set(v___f_4401_, 2, v_predInfo_4397_);
lean_closure_set(v___f_4401_, 3, v_sortMap_4396_);
lean_closure_set(v___f_4401_, 4, v_groundFacts_4398_);
lean_closure_set(v___f_4401_, 5, v_quantifiedFacts_4399_);
v___x_4402_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec_spec__2___redArg(v_g_4386_, v___f_4401_, v_a_4388_, v_a_4389_, v_a_4390_, v_a_4391_, v_a_4392_, v_a_4393_);
return v___x_4402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec___boxed(lean_object* v_problem_4403_, lean_object* v_g_4404_, lean_object* v_symBreak_4405_, lean_object* v_a_4406_, lean_object* v_a_4407_, lean_object* v_a_4408_, lean_object* v_a_4409_, lean_object* v_a_4410_, lean_object* v_a_4411_, lean_object* v_a_4412_){
_start:
{
uint8_t v_symBreak_boxed_4413_; lean_object* v_res_4414_; 
v_symBreak_boxed_4413_ = lean_unbox(v_symBreak_4405_);
v_res_4414_ = l_Lean_Meta_Tactic_BVDecide_EPR_epr2BitVec(v_problem_4403_, v_g_4404_, v_symBreak_boxed_4413_, v_a_4406_, v_a_4407_, v_a_4408_, v_a_4409_, v_a_4410_, v_a_4411_);
lean_dec(v_a_4411_);
lean_dec_ref(v_a_4410_);
lean_dec(v_a_4409_);
lean_dec_ref(v_a_4408_);
lean_dec(v_a_4407_);
lean_dec_ref(v_a_4406_);
return v_res_4414_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_EPR_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Tactic_BVDecide_Syntax(uint8_t builtin);
lean_object* runtime_initialize_Std_Tactic_BVDecide_EPR_BitVec(uint8_t builtin);
lean_object* runtime_initialize_Std_Tactic_BVDecide_Normalize_Prop(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Rewrite(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AbstractS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_EPR_BitVec(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_EPR_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Tactic_BVDecide_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Tactic_BVDecide_EPR_BitVec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Tactic_BVDecide_Normalize_Prop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AbstractS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default);
l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm = _init_l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm();
lean_mark_persistent(l___private_Lean_Meta_Tactic_BVDecide_EPR_BitVec_0__Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_BVDecide_EPR_BitVec(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_BVDecide_EPR_Basic(uint8_t builtin);
lean_object* initialize_Std_Tactic_BVDecide_Syntax(uint8_t builtin);
lean_object* initialize_Std_Tactic_BVDecide_EPR_BitVec(uint8_t builtin);
lean_object* initialize_Std_Tactic_BVDecide_Normalize_Prop(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Rewrite(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AbstractS(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_BVDecide_EPR_BitVec(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_BVDecide_EPR_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Tactic_BVDecide_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Tactic_BVDecide_EPR_BitVec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Tactic_BVDecide_Normalize_Prop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AbstractS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_EPR_BitVec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_BVDecide_EPR_BitVec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_BVDecide_EPR_BitVec(builtin);
}
#ifdef __cplusplus
}
#endif
