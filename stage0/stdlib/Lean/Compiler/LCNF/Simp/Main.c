// Lean compiler output
// Module: Lean.Compiler.LCNF.Simp.Main
// Imports: public import Lean.Compiler.LCNF.Simp.InlineCandidate public import Lean.Compiler.LCNF.Simp.InlineProj public import Lean.Compiler.LCNF.Simp.Used public import Lean.Compiler.LCNF.Simp.DefaultAlt public import Lean.Compiler.LCNF.Simp.SimpValue public import Lean.Compiler.LCNF.Simp.ConstantFold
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_shouldInlineLocal___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_betaReduce(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_replaceExprFVars___redArg(uint8_t, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Compiler_LCNF_mkAuxParam(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_isInstanceReducibleCore(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Compiler_LCNF_eraseParam___redArg(uint8_t, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Compiler_LCNF_Simp_markUsedArg___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_isUsed___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
lean_object* l_Lean_Compiler_LCNF_isInductiveWithNoCtors___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Compiler_LCNF_instInhabitedAlt_default__1___redArg();
size_t lean_usize_mul(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_InlineCandidateInfo_arity(lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_eraseFunDecl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_markUsedFunDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(uint8_t, lean_object*, uint8_t, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_isOnceOrMustInline___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_Code_isFun___redArg(lean_object*);
uint8_t l_Lean_Compiler_LCNF_isEtaExpandCandidateCore(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_normFunDeclImp(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_FunDecl_etaExpand(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_ConstantFold_foldConstants(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_attachCodeDecls(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
lean_object* l_Lean_Compiler_LCNF_hasLocalInst___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_getPhase___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_getDeclAt_x3f(lean_object*, uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_Phase_toPurity(uint8_t);
lean_object* l_Lean_Compiler_LCNF_Decl_getArity___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_mkNewParams(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Compiler_LCNF_mkAuxLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_mkAuxFunDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_inlineProjInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_markUsedLetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isErased(lean_object*);
uint8_t l_Lean_Compiler_LCNF_instBEqLetValue_beq(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_simpValue_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Alt_getParams(lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(uint8_t, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_instBEqLetDecl_beq(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_normFVarImp___redArg(lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(uint8_t, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Compiler_LCNF_mkReturnErased(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
lean_object* l_Lean_Compiler_LCNF_Simp_findCtor_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_CtorInfo_getName(lean_object*);
lean_object* l_Lean_Compiler_LCNF_Cases_extractAlt_x21(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_eraseCode___redArg(uint8_t, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_eraseParams___redArg(uint8_t, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Simp_DiscrM_0__Lean_Compiler_LCNF_Simp_withDiscrCtorImp_updateCtx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Code_inferType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_addDefaultAlt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_incVisited___redArg(lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_inferAppType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* l_Lean_Compiler_LCNF_mkAuxJpDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_CompilerM_codeBind(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
uint8_t l_Lean_Compiler_LCNF_Code_isReturnOf___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Code_internalize(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick_go___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick_go___closed__0;
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick_go(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick_go___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__1;
static const lean_array_object l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__2_value;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_f"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__3_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(253, 65, 185, 154, 193, 83, 240, 170)}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_specializePartialApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_specializePartialApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineJp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineJp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_x"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 1, 28, 251, 11, 9, 217, 106)}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1(uint8_t, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isReturnOf___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isReturnOf___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isReturnOf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isReturnOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_elimVar_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_elimVar_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_elimVar_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_elimVar_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5___redArg(uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__11(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8_spec__19___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Compiler_LCNF_Simp_simp_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Compiler_LCNF_Simp_simp_spec__3___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Simp_simp_spec__3(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simp___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simp___closed__2_value;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateFunImp"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simp___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simp___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Compiler.LCNF.Basic"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simp___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simp___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_simp___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_simp___closed__3;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "_jp"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(89, 69, 15, 56, 172, 246, 212, 179)}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f___closed__0;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Simp_simp_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simp___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "LCNF simp"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simp___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simp___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpFunDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Simp_simp_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8_spec__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick_go___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_Lean_Compiler_LCNF_instInhabitedAlt_default__1___redArg();
return v___x_1_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick_go(lean_object* v_c_2_){
_start:
{
switch(lean_ptr_tag(v_c_2_))
{
case 0:
{
lean_object* v_k_3_; 
v_k_3_ = lean_ctor_get(v_c_2_, 1);
v_c_2_ = v_k_3_;
goto _start;
}
case 1:
{
lean_object* v_k_5_; 
v_k_5_ = lean_ctor_get(v_c_2_, 1);
v_c_2_ = v_k_5_;
goto _start;
}
case 4:
{
lean_object* v_cases_7_; lean_object* v_alts_8_; lean_object* v___x_9_; lean_object* v___x_10_; uint8_t v___x_11_; 
v_cases_7_ = lean_ctor_get(v_c_2_, 0);
v_alts_8_ = lean_ctor_get(v_cases_7_, 3);
v___x_9_ = lean_array_get_size(v_alts_8_);
v___x_10_ = lean_unsigned_to_nat(1u);
v___x_11_ = lean_nat_dec_eq(v___x_9_, v___x_10_);
if (v___x_11_ == 0)
{
return v___x_11_;
}
else
{
lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; 
v___x_12_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick_go___closed__0, &l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick_go___closed__0_once, _init_l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick_go___closed__0);
v___x_13_ = lean_unsigned_to_nat(0u);
v___x_14_ = lean_array_get_borrowed(v___x_12_, v_alts_8_, v___x_13_);
switch(lean_obj_tag(v___x_14_))
{
case 0:
{
lean_object* v_code_15_; 
v_code_15_ = lean_ctor_get(v___x_14_, 2);
v_c_2_ = v_code_15_;
goto _start;
}
case 1:
{
lean_object* v_code_17_; 
v_code_17_ = lean_ctor_get(v___x_14_, 1);
v_c_2_ = v_code_17_;
goto _start;
}
case 2:
{
lean_object* v_code_19_; 
v_code_19_ = lean_ctor_get(v___x_14_, 0);
v_c_2_ = v_code_19_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
}
case 5:
{
uint8_t v___x_21_; 
v___x_21_ = 1;
return v___x_21_;
}
default: 
{
uint8_t v___x_22_; 
v___x_22_ = 0;
return v___x_22_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick_go___boxed(lean_object* v_c_23_){
_start:
{
uint8_t v_res_24_; lean_object* v_r_25_; 
v_res_24_ = l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick_go(v_c_23_);
lean_dec_ref(v_c_23_);
v_r_25_ = lean_box(v_res_24_);
return v_r_25_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick(lean_object* v_c_26_){
_start:
{
uint8_t v___x_27_; 
v___x_27_ = l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick_go(v_c_26_);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick___boxed(lean_object* v_c_28_){
_start:
{
uint8_t v_res_29_; lean_object* v_r_30_; 
v_res_29_ = l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick(v_c_28_);
lean_dec_ref(v_c_28_);
v_r_30_ = lean_box(v_res_29_);
return v_r_30_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__0___redArg(lean_object* v_a_31_, lean_object* v_x_32_){
_start:
{
if (!lean_is_scalar(v_x_32_))
{
lean_object* v_key_34_; lean_object* v_tail_35_; uint8_t v___x_36_; 
v_key_34_ = lean_ctor_get(v_x_32_, 0);
v_tail_35_ = lean_ctor_get(v_x_32_, 2);
v___x_36_ = l_Lean_instBEqFVarId_beq(v_key_34_, v_a_31_);
if (v___x_36_ == 0)
{
v_x_32_ = v_tail_35_;
goto _start;
}
else
{
return v___x_36_;
}
}
else
{
uint8_t v___x_33_; 
v___x_33_ = 0;
return v___x_33_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__0___redArg___boxed(lean_object* v_a_38_, lean_object* v_x_39_){
_start:
{
uint8_t v_res_40_; lean_object* v_r_41_; 
v_res_40_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__0___redArg(v_a_38_, v_x_39_);
lean_dec(v_x_39_);
lean_dec(v_a_38_);
v_r_41_ = lean_box(v_res_40_);
return v_r_41_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1_spec__2_spec__5___redArg(lean_object* v_x_42_, lean_object* v_x_43_){
_start:
{
if (!lean_is_scalar(v_x_43_))
{
lean_object* v_key_44_; lean_object* v_value_45_; lean_object* v_tail_46_; lean_object* v___x_48_; uint8_t v_isShared_49_; uint8_t v_isSharedCheck_69_; 
v_key_44_ = lean_ctor_get(v_x_43_, 0);
v_value_45_ = lean_ctor_get(v_x_43_, 1);
v_tail_46_ = lean_ctor_get(v_x_43_, 2);
v_isSharedCheck_69_ = !lean_is_exclusive(v_x_43_);
if (v_isSharedCheck_69_ == 0)
{
v___x_48_ = v_x_43_;
v_isShared_49_ = v_isSharedCheck_69_;
goto v_resetjp_47_;
}
else
{
lean_inc(v_tail_46_);
lean_inc(v_value_45_);
lean_inc(v_key_44_);
lean_dec(v_x_43_);
v___x_48_ = lean_box(0);
v_isShared_49_ = v_isSharedCheck_69_;
goto v_resetjp_47_;
}
v_resetjp_47_:
{
lean_object* v___x_50_; uint64_t v___x_51_; uint64_t v___x_52_; uint64_t v___x_53_; uint64_t v_fold_54_; uint64_t v___x_55_; uint64_t v___x_56_; uint64_t v___x_57_; size_t v___x_58_; size_t v___x_59_; size_t v___x_60_; size_t v___x_61_; size_t v___x_62_; lean_object* v___x_63_; lean_object* v___x_65_; 
v___x_50_ = lean_array_get_size(v_x_42_);
v___x_51_ = l_Lean_instHashableFVarId_hash(v_key_44_);
v___x_52_ = 32ULL;
v___x_53_ = lean_uint64_shift_right(v___x_51_, v___x_52_);
v_fold_54_ = lean_uint64_xor(v___x_51_, v___x_53_);
v___x_55_ = 16ULL;
v___x_56_ = lean_uint64_shift_right(v_fold_54_, v___x_55_);
v___x_57_ = lean_uint64_xor(v_fold_54_, v___x_56_);
v___x_58_ = lean_uint64_to_usize(v___x_57_);
v___x_59_ = lean_usize_of_nat(v___x_50_);
v___x_60_ = ((size_t)1ULL);
v___x_61_ = lean_usize_sub(v___x_59_, v___x_60_);
v___x_62_ = lean_usize_land(v___x_58_, v___x_61_);
v___x_63_ = lean_array_uget_borrowed(v_x_42_, v___x_62_);
lean_inc(v___x_63_);
if (v_isShared_49_ == 0)
{
lean_ctor_set(v___x_48_, 2, v___x_63_);
v___x_65_ = v___x_48_;
goto v_reusejp_64_;
}
else
{
lean_object* v_reuseFailAlloc_68_; 
v_reuseFailAlloc_68_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_68_, 0, v_key_44_);
lean_ctor_set(v_reuseFailAlloc_68_, 1, v_value_45_);
lean_ctor_set(v_reuseFailAlloc_68_, 2, v___x_63_);
v___x_65_ = v_reuseFailAlloc_68_;
goto v_reusejp_64_;
}
v_reusejp_64_:
{
lean_object* v___x_66_; 
v___x_66_ = lean_array_uset(v_x_42_, v___x_62_, v___x_65_);
v_x_42_ = v___x_66_;
v_x_43_ = v_tail_46_;
goto _start;
}
}
}
else
{
return v_x_42_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1_spec__2___redArg(lean_object* v_i_70_, lean_object* v_source_71_, lean_object* v_target_72_){
_start:
{
lean_object* v___x_73_; uint8_t v___x_74_; 
v___x_73_ = lean_array_get_size(v_source_71_);
v___x_74_ = lean_nat_dec_lt(v_i_70_, v___x_73_);
if (v___x_74_ == 0)
{
lean_dec_ref(v_source_71_);
lean_dec(v_i_70_);
return v_target_72_;
}
else
{
lean_object* v_xs_75_; lean_object* v_es_76_; lean_object* v___x_77_; lean_object* v_source_78_; lean_object* v_target_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
v_xs_75_ = lean_ensure_exclusive_array(v_source_71_);
v_es_76_ = lean_array_fget_borrowed(v_xs_75_, v_i_70_);
v___x_77_ = lean_box(0);
v_source_78_ = lean_array_fset_exclusive_no_dec(v_xs_75_, v_i_70_, v___x_77_);
v_target_79_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1_spec__2_spec__5___redArg(v_target_72_, v_es_76_);
v___x_80_ = lean_unsigned_to_nat(1u);
v___x_81_ = lean_nat_add(v_i_70_, v___x_80_);
lean_dec(v_i_70_);
v_i_70_ = v___x_81_;
v_source_71_ = v_source_78_;
v_target_72_ = v_target_79_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1___redArg(lean_object* v_data_83_){
_start:
{
lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v_nbuckets_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_84_ = lean_array_get_size(v_data_83_);
v___x_85_ = lean_unsigned_to_nat(2u);
v_nbuckets_86_ = lean_nat_mul(v___x_84_, v___x_85_);
v___x_87_ = lean_unsigned_to_nat(0u);
v___x_88_ = lean_box(0);
v___x_89_ = lean_mk_array(v_nbuckets_86_, v___x_88_);
v___x_90_ = lean_array_propagate_mark(v_data_83_, v___x_89_);
v___x_91_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1_spec__2___redArg(v___x_87_, v_data_83_, v___x_90_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__2___redArg(lean_object* v_a_92_, lean_object* v_b_93_, lean_object* v_x_94_){
_start:
{
if (!lean_is_scalar(v_x_94_))
{
lean_object* v_key_95_; lean_object* v_value_96_; lean_object* v_tail_97_; lean_object* v___x_99_; uint8_t v_isShared_100_; uint8_t v_isSharedCheck_109_; 
v_key_95_ = lean_ctor_get(v_x_94_, 0);
v_value_96_ = lean_ctor_get(v_x_94_, 1);
v_tail_97_ = lean_ctor_get(v_x_94_, 2);
v_isSharedCheck_109_ = !lean_is_exclusive(v_x_94_);
if (v_isSharedCheck_109_ == 0)
{
v___x_99_ = v_x_94_;
v_isShared_100_ = v_isSharedCheck_109_;
goto v_resetjp_98_;
}
else
{
lean_inc(v_tail_97_);
lean_inc(v_value_96_);
lean_inc(v_key_95_);
lean_dec(v_x_94_);
v___x_99_ = lean_box(0);
v_isShared_100_ = v_isSharedCheck_109_;
goto v_resetjp_98_;
}
v_resetjp_98_:
{
uint8_t v___x_101_; 
v___x_101_ = l_Lean_instBEqFVarId_beq(v_key_95_, v_a_92_);
if (v___x_101_ == 0)
{
lean_object* v___x_102_; lean_object* v___x_104_; 
v___x_102_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__2___redArg(v_a_92_, v_b_93_, v_tail_97_);
if (v_isShared_100_ == 0)
{
lean_ctor_set(v___x_99_, 2, v___x_102_);
v___x_104_ = v___x_99_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_105_; 
v_reuseFailAlloc_105_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_105_, 0, v_key_95_);
lean_ctor_set(v_reuseFailAlloc_105_, 1, v_value_96_);
lean_ctor_set(v_reuseFailAlloc_105_, 2, v___x_102_);
v___x_104_ = v_reuseFailAlloc_105_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
return v___x_104_;
}
}
else
{
lean_object* v___x_107_; 
lean_dec(v_value_96_);
lean_dec(v_key_95_);
if (v_isShared_100_ == 0)
{
lean_ctor_set(v___x_99_, 1, v_b_93_);
lean_ctor_set(v___x_99_, 0, v_a_92_);
v___x_107_ = v___x_99_;
goto v_reusejp_106_;
}
else
{
lean_object* v_reuseFailAlloc_108_; 
v_reuseFailAlloc_108_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_108_, 0, v_a_92_);
lean_ctor_set(v_reuseFailAlloc_108_, 1, v_b_93_);
lean_ctor_set(v_reuseFailAlloc_108_, 2, v_tail_97_);
v___x_107_ = v_reuseFailAlloc_108_;
goto v_reusejp_106_;
}
v_reusejp_106_:
{
return v___x_107_;
}
}
}
}
else
{
lean_dec(v_b_93_);
lean_dec(v_a_92_);
return v_x_94_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0___redArg(lean_object* v_m_110_, lean_object* v_a_111_, lean_object* v_b_112_){
_start:
{
lean_object* v_size_113_; lean_object* v_buckets_114_; lean_object* v___x_116_; uint8_t v_isShared_117_; uint8_t v_isSharedCheck_157_; 
v_size_113_ = lean_ctor_get(v_m_110_, 0);
v_buckets_114_ = lean_ctor_get(v_m_110_, 1);
v_isSharedCheck_157_ = !lean_is_exclusive(v_m_110_);
if (v_isSharedCheck_157_ == 0)
{
v___x_116_ = v_m_110_;
v_isShared_117_ = v_isSharedCheck_157_;
goto v_resetjp_115_;
}
else
{
lean_inc(v_buckets_114_);
lean_inc(v_size_113_);
lean_dec(v_m_110_);
v___x_116_ = lean_box(0);
v_isShared_117_ = v_isSharedCheck_157_;
goto v_resetjp_115_;
}
v_resetjp_115_:
{
lean_object* v___x_118_; uint64_t v___x_119_; uint64_t v___x_120_; uint64_t v___x_121_; uint64_t v_fold_122_; uint64_t v___x_123_; uint64_t v___x_124_; uint64_t v___x_125_; size_t v___x_126_; size_t v___x_127_; size_t v___x_128_; size_t v___x_129_; size_t v___x_130_; lean_object* v_bkt_131_; uint8_t v___x_132_; 
v___x_118_ = lean_array_get_size(v_buckets_114_);
v___x_119_ = l_Lean_instHashableFVarId_hash(v_a_111_);
v___x_120_ = 32ULL;
v___x_121_ = lean_uint64_shift_right(v___x_119_, v___x_120_);
v_fold_122_ = lean_uint64_xor(v___x_119_, v___x_121_);
v___x_123_ = 16ULL;
v___x_124_ = lean_uint64_shift_right(v_fold_122_, v___x_123_);
v___x_125_ = lean_uint64_xor(v_fold_122_, v___x_124_);
v___x_126_ = lean_uint64_to_usize(v___x_125_);
v___x_127_ = lean_usize_of_nat(v___x_118_);
v___x_128_ = ((size_t)1ULL);
v___x_129_ = lean_usize_sub(v___x_127_, v___x_128_);
v___x_130_ = lean_usize_land(v___x_126_, v___x_129_);
v_bkt_131_ = lean_array_uget_borrowed(v_buckets_114_, v___x_130_);
v___x_132_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__0___redArg(v_a_111_, v_bkt_131_);
if (v___x_132_ == 0)
{
lean_object* v___x_133_; lean_object* v_size_x27_134_; lean_object* v___x_135_; lean_object* v_buckets_x27_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; uint8_t v___x_142_; 
v___x_133_ = lean_unsigned_to_nat(1u);
v_size_x27_134_ = lean_nat_add(v_size_113_, v___x_133_);
lean_dec(v_size_113_);
lean_inc(v_bkt_131_);
v___x_135_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_135_, 0, v_a_111_);
lean_ctor_set(v___x_135_, 1, v_b_112_);
lean_ctor_set(v___x_135_, 2, v_bkt_131_);
v_buckets_x27_136_ = lean_array_uset(v_buckets_114_, v___x_130_, v___x_135_);
v___x_137_ = lean_unsigned_to_nat(4u);
v___x_138_ = lean_nat_mul(v_size_x27_134_, v___x_137_);
v___x_139_ = lean_unsigned_to_nat(3u);
v___x_140_ = lean_nat_div(v___x_138_, v___x_139_);
lean_dec(v___x_138_);
v___x_141_ = lean_array_get_size(v_buckets_x27_136_);
v___x_142_ = lean_nat_dec_le(v___x_140_, v___x_141_);
lean_dec(v___x_140_);
if (v___x_142_ == 0)
{
lean_object* v_val_143_; lean_object* v___x_145_; 
v_val_143_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1___redArg(v_buckets_x27_136_);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 1, v_val_143_);
lean_ctor_set(v___x_116_, 0, v_size_x27_134_);
v___x_145_ = v___x_116_;
goto v_reusejp_144_;
}
else
{
lean_object* v_reuseFailAlloc_146_; 
v_reuseFailAlloc_146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_146_, 0, v_size_x27_134_);
lean_ctor_set(v_reuseFailAlloc_146_, 1, v_val_143_);
v___x_145_ = v_reuseFailAlloc_146_;
goto v_reusejp_144_;
}
v_reusejp_144_:
{
return v___x_145_;
}
}
else
{
lean_object* v___x_148_; 
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 1, v_buckets_x27_136_);
lean_ctor_set(v___x_116_, 0, v_size_x27_134_);
v___x_148_ = v___x_116_;
goto v_reusejp_147_;
}
else
{
lean_object* v_reuseFailAlloc_149_; 
v_reuseFailAlloc_149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_149_, 0, v_size_x27_134_);
lean_ctor_set(v_reuseFailAlloc_149_, 1, v_buckets_x27_136_);
v___x_148_ = v_reuseFailAlloc_149_;
goto v_reusejp_147_;
}
v_reusejp_147_:
{
return v___x_148_;
}
}
}
else
{
lean_object* v___x_150_; lean_object* v_buckets_x27_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_155_; 
lean_inc(v_bkt_131_);
v___x_150_ = lean_box(0);
v_buckets_x27_151_ = lean_array_uset(v_buckets_114_, v___x_130_, v___x_150_);
v___x_152_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__2___redArg(v_a_111_, v_b_112_, v_bkt_131_);
v___x_153_ = lean_array_uset(v_buckets_x27_151_, v___x_130_, v___x_152_);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 1, v___x_153_);
v___x_155_ = v___x_116_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_156_; 
v_reuseFailAlloc_156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_156_, 0, v_size_113_);
lean_ctor_set(v_reuseFailAlloc_156_, 1, v___x_153_);
v___x_155_ = v_reuseFailAlloc_156_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
return v___x_155_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1___redArg(lean_object* v_as_158_, size_t v_sz_159_, size_t v_i_160_, lean_object* v_b_161_){
_start:
{
uint8_t v___x_163_; 
v___x_163_ = lean_usize_dec_lt(v_i_160_, v_sz_159_);
if (v___x_163_ == 0)
{
lean_object* v___x_164_; 
v___x_164_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_164_, 0, v_b_161_);
return v___x_164_;
}
else
{
lean_object* v_snd_165_; lean_object* v_fst_166_; lean_object* v___x_168_; uint8_t v_isShared_169_; uint8_t v_isSharedCheck_200_; 
v_snd_165_ = lean_ctor_get(v_b_161_, 1);
v_fst_166_ = lean_ctor_get(v_b_161_, 0);
v_isSharedCheck_200_ = !lean_is_exclusive(v_b_161_);
if (v_isSharedCheck_200_ == 0)
{
v___x_168_ = v_b_161_;
v_isShared_169_ = v_isSharedCheck_200_;
goto v_resetjp_167_;
}
else
{
lean_inc(v_snd_165_);
lean_inc(v_fst_166_);
lean_dec(v_b_161_);
v___x_168_ = lean_box(0);
v_isShared_169_ = v_isSharedCheck_200_;
goto v_resetjp_167_;
}
v_resetjp_167_:
{
lean_object* v_array_170_; lean_object* v_start_171_; lean_object* v_stop_172_; uint8_t v___x_173_; 
v_array_170_ = lean_ctor_get(v_snd_165_, 0);
v_start_171_ = lean_ctor_get(v_snd_165_, 1);
v_stop_172_ = lean_ctor_get(v_snd_165_, 2);
v___x_173_ = lean_nat_dec_lt(v_start_171_, v_stop_172_);
if (v___x_173_ == 0)
{
lean_object* v___x_175_; 
if (v_isShared_169_ == 0)
{
v___x_175_ = v___x_168_;
goto v_reusejp_174_;
}
else
{
lean_object* v_reuseFailAlloc_177_; 
v_reuseFailAlloc_177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_177_, 0, v_fst_166_);
lean_ctor_set(v_reuseFailAlloc_177_, 1, v_snd_165_);
v___x_175_ = v_reuseFailAlloc_177_;
goto v_reusejp_174_;
}
v_reusejp_174_:
{
lean_object* v___x_176_; 
v___x_176_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_176_, 0, v___x_175_);
return v___x_176_;
}
}
else
{
lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_196_; 
lean_inc(v_stop_172_);
lean_inc(v_start_171_);
lean_inc_ref(v_array_170_);
v_isSharedCheck_196_ = !lean_is_exclusive(v_snd_165_);
if (v_isSharedCheck_196_ == 0)
{
lean_object* v_unused_197_; lean_object* v_unused_198_; lean_object* v_unused_199_; 
v_unused_197_ = lean_ctor_get(v_snd_165_, 2);
lean_dec(v_unused_197_);
v_unused_198_ = lean_ctor_get(v_snd_165_, 1);
lean_dec(v_unused_198_);
v_unused_199_ = lean_ctor_get(v_snd_165_, 0);
lean_dec(v_unused_199_);
v___x_179_ = v_snd_165_;
v_isShared_180_ = v_isSharedCheck_196_;
goto v_resetjp_178_;
}
else
{
lean_dec(v_snd_165_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_196_;
goto v_resetjp_178_;
}
v_resetjp_178_:
{
lean_object* v_a_181_; lean_object* v_fvarId_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_187_; 
v_a_181_ = lean_array_uget_borrowed(v_as_158_, v_i_160_);
v_fvarId_182_ = lean_ctor_get(v_a_181_, 0);
v___x_183_ = lean_array_fget(v_array_170_, v_start_171_);
v___x_184_ = lean_unsigned_to_nat(1u);
v___x_185_ = lean_nat_add(v_start_171_, v___x_184_);
lean_dec(v_start_171_);
if (v_isShared_180_ == 0)
{
lean_ctor_set(v___x_179_, 1, v___x_185_);
v___x_187_ = v___x_179_;
goto v_reusejp_186_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v_array_170_);
lean_ctor_set(v_reuseFailAlloc_195_, 1, v___x_185_);
lean_ctor_set(v_reuseFailAlloc_195_, 2, v_stop_172_);
v___x_187_ = v_reuseFailAlloc_195_;
goto v_reusejp_186_;
}
v_reusejp_186_:
{
lean_object* v___x_188_; lean_object* v___x_190_; 
lean_inc(v_fvarId_182_);
v___x_188_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0___redArg(v_fst_166_, v_fvarId_182_, v___x_183_);
if (v_isShared_169_ == 0)
{
lean_ctor_set(v___x_168_, 1, v___x_187_);
lean_ctor_set(v___x_168_, 0, v___x_188_);
v___x_190_ = v___x_168_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v___x_188_);
lean_ctor_set(v_reuseFailAlloc_194_, 1, v___x_187_);
v___x_190_ = v_reuseFailAlloc_194_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
size_t v___x_191_; size_t v___x_192_; 
v___x_191_ = ((size_t)1ULL);
v___x_192_ = lean_usize_add(v_i_160_, v___x_191_);
v_i_160_ = v___x_192_;
v_b_161_ = v___x_190_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1___redArg___boxed(lean_object* v_as_201_, lean_object* v_sz_202_, lean_object* v_i_203_, lean_object* v_b_204_, lean_object* v___y_205_){
_start:
{
size_t v_sz_boxed_206_; size_t v_i_boxed_207_; lean_object* v_res_208_; 
v_sz_boxed_206_ = lean_unbox_usize(v_sz_202_);
lean_dec(v_sz_202_);
v_i_boxed_207_ = lean_unbox_usize(v_i_203_);
lean_dec(v_i_203_);
v_res_208_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1___redArg(v_as_201_, v_sz_boxed_206_, v_i_boxed_207_, v_b_204_);
lean_dec_ref(v_as_201_);
return v_res_208_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2___redArg(lean_object* v_a_209_, lean_object* v_b_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_){
_start:
{
lean_object* v_array_216_; lean_object* v_start_217_; lean_object* v_stop_218_; lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_268_; 
v_array_216_ = lean_ctor_get(v_a_209_, 0);
v_start_217_ = lean_ctor_get(v_a_209_, 1);
v_stop_218_ = lean_ctor_get(v_a_209_, 2);
v_isSharedCheck_268_ = !lean_is_exclusive(v_a_209_);
if (v_isSharedCheck_268_ == 0)
{
v___x_220_ = v_a_209_;
v_isShared_221_ = v_isSharedCheck_268_;
goto v_resetjp_219_;
}
else
{
lean_inc(v_stop_218_);
lean_inc(v_start_217_);
lean_inc(v_array_216_);
lean_dec(v_a_209_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_268_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
uint8_t v___x_222_; 
v___x_222_ = lean_nat_dec_lt(v_start_217_, v_stop_218_);
if (v___x_222_ == 0)
{
lean_object* v___x_223_; 
lean_del_object(v___x_220_);
lean_dec(v_stop_218_);
lean_dec(v_start_217_);
lean_dec_ref(v_array_216_);
v___x_223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_223_, 0, v_b_210_);
return v___x_223_;
}
else
{
lean_object* v_fst_224_; lean_object* v_snd_225_; lean_object* v___x_227_; uint8_t v_isShared_228_; uint8_t v_isSharedCheck_267_; 
v_fst_224_ = lean_ctor_get(v_b_210_, 0);
v_snd_225_ = lean_ctor_get(v_b_210_, 1);
v_isSharedCheck_267_ = !lean_is_exclusive(v_b_210_);
if (v_isSharedCheck_267_ == 0)
{
v___x_227_ = v_b_210_;
v_isShared_228_ = v_isSharedCheck_267_;
goto v_resetjp_226_;
}
else
{
lean_inc(v_snd_225_);
lean_inc(v_fst_224_);
lean_dec(v_b_210_);
v___x_227_ = lean_box(0);
v_isShared_228_ = v_isSharedCheck_267_;
goto v_resetjp_226_;
}
v_resetjp_226_:
{
lean_object* v___x_229_; lean_object* v_fvarId_230_; lean_object* v_type_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_235_; 
v___x_229_ = lean_array_fget_borrowed(v_array_216_, v_start_217_);
v_fvarId_230_ = lean_ctor_get(v___x_229_, 0);
lean_inc(v_fvarId_230_);
v_type_231_ = lean_ctor_get(v___x_229_, 2);
lean_inc_ref(v_type_231_);
v___x_232_ = lean_unsigned_to_nat(1u);
v___x_233_ = lean_nat_add(v_start_217_, v___x_232_);
lean_dec(v_start_217_);
if (v_isShared_221_ == 0)
{
lean_ctor_set(v___x_220_, 1, v___x_233_);
v___x_235_ = v___x_220_;
goto v_reusejp_234_;
}
else
{
lean_object* v_reuseFailAlloc_266_; 
v_reuseFailAlloc_266_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_266_, 0, v_array_216_);
lean_ctor_set(v_reuseFailAlloc_266_, 1, v___x_233_);
lean_ctor_set(v_reuseFailAlloc_266_, 2, v_stop_218_);
v___x_235_ = v_reuseFailAlloc_266_;
goto v_reusejp_234_;
}
v_reusejp_234_:
{
uint8_t v___x_236_; lean_object* v___x_237_; 
v___x_236_ = 0;
v___x_237_ = l_Lean_Compiler_LCNF_replaceExprFVars___redArg(v___x_236_, v_type_231_, v_fst_224_, v___x_222_);
if (lean_ptr_tag(v___x_237_) == 0)
{
lean_object* v_a_238_; uint8_t v___x_239_; lean_object* v___x_240_; 
v_a_238_ = lean_ctor_get(v___x_237_, 0);
lean_inc(v_a_238_);
lean_dec_ref_known(v___x_237_, 1);
v___x_239_ = 0;
v___x_240_ = l_Lean_Compiler_LCNF_mkAuxParam(v___x_236_, v_a_238_, v___x_239_, v___y_211_, v___y_212_, v___y_213_, v___y_214_);
if (lean_ptr_tag(v___x_240_) == 0)
{
lean_object* v_a_241_; lean_object* v_fvarId_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_247_; 
v_a_241_ = lean_ctor_get(v___x_240_, 0);
lean_inc(v_a_241_);
lean_dec_ref_known(v___x_240_, 1);
v_fvarId_242_ = lean_ctor_get(v_a_241_, 0);
lean_inc(v_fvarId_242_);
v___x_243_ = lean_array_push(v_snd_225_, v_a_241_);
v___x_244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_244_, 0, v_fvarId_242_);
v___x_245_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0___redArg(v_fst_224_, v_fvarId_230_, v___x_244_);
if (v_isShared_228_ == 0)
{
lean_ctor_set(v___x_227_, 1, v___x_243_);
lean_ctor_set(v___x_227_, 0, v___x_245_);
v___x_247_ = v___x_227_;
goto v_reusejp_246_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v___x_245_);
lean_ctor_set(v_reuseFailAlloc_249_, 1, v___x_243_);
v___x_247_ = v_reuseFailAlloc_249_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
v_a_209_ = v___x_235_;
v_b_210_ = v___x_247_;
goto _start;
}
}
else
{
lean_object* v_a_250_; lean_object* v___x_252_; uint8_t v_isShared_253_; uint8_t v_isSharedCheck_257_; 
lean_dec_ref(v___x_235_);
lean_dec(v_fvarId_230_);
lean_del_object(v___x_227_);
lean_dec(v_snd_225_);
lean_dec(v_fst_224_);
v_a_250_ = lean_ctor_get(v___x_240_, 0);
v_isSharedCheck_257_ = !lean_is_exclusive(v___x_240_);
if (v_isSharedCheck_257_ == 0)
{
v___x_252_ = v___x_240_;
v_isShared_253_ = v_isSharedCheck_257_;
goto v_resetjp_251_;
}
else
{
lean_inc(v_a_250_);
lean_dec(v___x_240_);
v___x_252_ = lean_box(0);
v_isShared_253_ = v_isSharedCheck_257_;
goto v_resetjp_251_;
}
v_resetjp_251_:
{
lean_object* v___x_255_; 
if (v_isShared_253_ == 0)
{
v___x_255_ = v___x_252_;
goto v_reusejp_254_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v_a_250_);
v___x_255_ = v_reuseFailAlloc_256_;
goto v_reusejp_254_;
}
v_reusejp_254_:
{
return v___x_255_;
}
}
}
}
else
{
lean_object* v_a_258_; lean_object* v___x_260_; uint8_t v_isShared_261_; uint8_t v_isSharedCheck_265_; 
lean_dec_ref(v___x_235_);
lean_dec(v_fvarId_230_);
lean_del_object(v___x_227_);
lean_dec(v_snd_225_);
lean_dec(v_fst_224_);
v_a_258_ = lean_ctor_get(v___x_237_, 0);
v_isSharedCheck_265_ = !lean_is_exclusive(v___x_237_);
if (v_isSharedCheck_265_ == 0)
{
v___x_260_ = v___x_237_;
v_isShared_261_ = v_isSharedCheck_265_;
goto v_resetjp_259_;
}
else
{
lean_inc(v_a_258_);
lean_dec(v___x_237_);
v___x_260_ = lean_box(0);
v_isShared_261_ = v_isSharedCheck_265_;
goto v_resetjp_259_;
}
v_resetjp_259_:
{
lean_object* v___x_263_; 
if (v_isShared_261_ == 0)
{
v___x_263_ = v___x_260_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v_a_258_);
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
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2___redArg___boxed(lean_object* v_a_269_, lean_object* v_b_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_){
_start:
{
lean_object* v_res_276_; 
v_res_276_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2___redArg(v_a_269_, v_b_270_, v___y_271_, v___y_272_, v___y_273_, v___y_274_);
lean_dec(v___y_274_);
lean_dec_ref(v___y_273_);
lean_dec(v___y_272_);
lean_dec_ref(v___y_271_);
return v_res_276_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__0(void){
_start:
{
lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; 
v___x_277_ = lean_box(0);
v___x_278_ = lean_unsigned_to_nat(16u);
v___x_279_ = lean_mk_array(v___x_278_, v___x_277_);
return v___x_279_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__1(void){
_start:
{
lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v_subst_282_; 
v___x_280_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__0, &l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__0_once, _init_l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__0);
v___x_281_ = lean_unsigned_to_nat(0u);
v_subst_282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_subst_282_, 0, v___x_281_);
lean_ctor_set(v_subst_282_, 1, v___x_280_);
return v_subst_282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_specializePartialApp(lean_object* v_info_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_){
_start:
{
lean_object* v_params_297_; lean_object* v_value_298_; lean_object* v_args_299_; lean_object* v___x_300_; lean_object* v_subst_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; size_t v_sz_305_; size_t v___x_306_; lean_object* v___x_307_; 
v_params_297_ = lean_ctor_get(v_info_288_, 0);
lean_inc_ref(v_params_297_);
v_value_298_ = lean_ctor_get(v_info_288_, 1);
lean_inc_ref(v_value_298_);
v_args_299_ = lean_ctor_get(v_info_288_, 3);
lean_inc_ref(v_args_299_);
lean_dec_ref(v_info_288_);
v___x_300_ = lean_unsigned_to_nat(0u);
v_subst_301_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__1, &l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__1_once, _init_l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__1);
v___x_302_ = lean_array_get_size(v_args_299_);
v___x_303_ = l_Array_toSubarray___redArg(v_args_299_, v___x_300_, v___x_302_);
v___x_304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_304_, 0, v_subst_301_);
lean_ctor_set(v___x_304_, 1, v___x_303_);
v_sz_305_ = lean_array_size(v_params_297_);
v___x_306_ = ((size_t)0ULL);
v___x_307_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1___redArg(v_params_297_, v_sz_305_, v___x_306_, v___x_304_);
if (lean_ptr_tag(v___x_307_) == 0)
{
lean_object* v_a_308_; lean_object* v_fst_309_; lean_object* v___x_311_; uint8_t v_isShared_312_; uint8_t v_isSharedCheck_358_; 
v_a_308_ = lean_ctor_get(v___x_307_, 0);
lean_inc(v_a_308_);
lean_dec_ref_known(v___x_307_, 1);
v_fst_309_ = lean_ctor_get(v_a_308_, 0);
v_isSharedCheck_358_ = !lean_is_exclusive(v_a_308_);
if (v_isSharedCheck_358_ == 0)
{
lean_object* v_unused_359_; 
v_unused_359_ = lean_ctor_get(v_a_308_, 1);
lean_dec(v_unused_359_);
v___x_311_ = v_a_308_;
v_isShared_312_ = v_isSharedCheck_358_;
goto v_resetjp_310_;
}
else
{
lean_inc(v_fst_309_);
lean_dec(v_a_308_);
v___x_311_ = lean_box(0);
v_isShared_312_ = v_isSharedCheck_358_;
goto v_resetjp_310_;
}
v_resetjp_310_:
{
lean_object* v___x_313_; lean_object* v_lower_315_; lean_object* v_upper_316_; lean_object* v___x_356_; uint8_t v___x_357_; 
v___x_313_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__2));
v___x_356_ = lean_array_get_size(v_params_297_);
v___x_357_ = lean_nat_dec_le(v___x_302_, v___x_300_);
if (v___x_357_ == 0)
{
v_lower_315_ = v___x_302_;
v_upper_316_ = v___x_356_;
goto v___jp_314_;
}
else
{
v_lower_315_ = v___x_300_;
v_upper_316_ = v___x_356_;
goto v___jp_314_;
}
v___jp_314_:
{
lean_object* v___x_317_; lean_object* v___x_319_; 
v___x_317_ = l_Array_toSubarray___redArg(v_params_297_, v_lower_315_, v_upper_316_);
if (v_isShared_312_ == 0)
{
lean_ctor_set(v___x_311_, 1, v___x_313_);
v___x_319_ = v___x_311_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_355_; 
v_reuseFailAlloc_355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_355_, 0, v_fst_309_);
lean_ctor_set(v_reuseFailAlloc_355_, 1, v___x_313_);
v___x_319_ = v_reuseFailAlloc_355_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
lean_object* v___x_320_; 
v___x_320_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2___redArg(v___x_317_, v___x_319_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
if (lean_ptr_tag(v___x_320_) == 0)
{
lean_object* v_a_321_; lean_object* v_fst_322_; lean_object* v_snd_323_; uint8_t v___x_324_; uint8_t v___x_325_; lean_object* v___x_326_; 
v_a_321_ = lean_ctor_get(v___x_320_, 0);
lean_inc(v_a_321_);
lean_dec_ref_known(v___x_320_, 1);
v_fst_322_ = lean_ctor_get(v_a_321_, 0);
lean_inc(v_fst_322_);
v_snd_323_ = lean_ctor_get(v_a_321_, 1);
lean_inc(v_snd_323_);
lean_dec(v_a_321_);
v___x_324_ = 0;
v___x_325_ = 0;
v___x_326_ = l_Lean_Compiler_LCNF_Code_internalize(v___x_324_, v_value_298_, v_fst_322_, v___x_325_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
if (lean_ptr_tag(v___x_326_) == 0)
{
lean_object* v_a_327_; lean_object* v___x_328_; 
v_a_327_ = lean_ctor_get(v___x_326_, 0);
lean_inc_n(v_a_327_, 2);
lean_dec_ref_known(v___x_326_, 1);
v___x_328_ = l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg(v_a_327_, v___x_325_, v_a_290_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
if (lean_ptr_tag(v___x_328_) == 0)
{
lean_object* v___x_329_; lean_object* v___x_330_; 
lean_dec_ref_known(v___x_328_, 1);
v___x_329_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__4));
v___x_330_ = l_Lean_Compiler_LCNF_mkAuxFunDecl(v_snd_323_, v_a_327_, v___x_329_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
return v___x_330_;
}
else
{
lean_object* v_a_331_; lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_338_; 
lean_dec(v_a_327_);
lean_dec(v_snd_323_);
v_a_331_ = lean_ctor_get(v___x_328_, 0);
v_isSharedCheck_338_ = !lean_is_exclusive(v___x_328_);
if (v_isSharedCheck_338_ == 0)
{
v___x_333_ = v___x_328_;
v_isShared_334_ = v_isSharedCheck_338_;
goto v_resetjp_332_;
}
else
{
lean_inc(v_a_331_);
lean_dec(v___x_328_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_338_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
lean_object* v___x_336_; 
if (v_isShared_334_ == 0)
{
v___x_336_ = v___x_333_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v_a_331_);
v___x_336_ = v_reuseFailAlloc_337_;
goto v_reusejp_335_;
}
v_reusejp_335_:
{
return v___x_336_;
}
}
}
}
else
{
lean_object* v_a_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_346_; 
lean_dec(v_snd_323_);
v_a_339_ = lean_ctor_get(v___x_326_, 0);
v_isSharedCheck_346_ = !lean_is_exclusive(v___x_326_);
if (v_isSharedCheck_346_ == 0)
{
v___x_341_ = v___x_326_;
v_isShared_342_ = v_isSharedCheck_346_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_a_339_);
lean_dec(v___x_326_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_346_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
lean_object* v___x_344_; 
if (v_isShared_342_ == 0)
{
v___x_344_ = v___x_341_;
goto v_reusejp_343_;
}
else
{
lean_object* v_reuseFailAlloc_345_; 
v_reuseFailAlloc_345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_345_, 0, v_a_339_);
v___x_344_ = v_reuseFailAlloc_345_;
goto v_reusejp_343_;
}
v_reusejp_343_:
{
return v___x_344_;
}
}
}
}
else
{
lean_object* v_a_347_; lean_object* v___x_349_; uint8_t v_isShared_350_; uint8_t v_isSharedCheck_354_; 
lean_dec_ref(v_value_298_);
v_a_347_ = lean_ctor_get(v___x_320_, 0);
v_isSharedCheck_354_ = !lean_is_exclusive(v___x_320_);
if (v_isSharedCheck_354_ == 0)
{
v___x_349_ = v___x_320_;
v_isShared_350_ = v_isSharedCheck_354_;
goto v_resetjp_348_;
}
else
{
lean_inc(v_a_347_);
lean_dec(v___x_320_);
v___x_349_ = lean_box(0);
v_isShared_350_ = v_isSharedCheck_354_;
goto v_resetjp_348_;
}
v_resetjp_348_:
{
lean_object* v___x_352_; 
if (v_isShared_350_ == 0)
{
v___x_352_ = v___x_349_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_353_; 
v_reuseFailAlloc_353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_353_, 0, v_a_347_);
v___x_352_ = v_reuseFailAlloc_353_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
return v___x_352_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_360_; lean_object* v___x_362_; uint8_t v_isShared_363_; uint8_t v_isSharedCheck_367_; 
lean_dec_ref(v_value_298_);
lean_dec_ref(v_params_297_);
v_a_360_ = lean_ctor_get(v___x_307_, 0);
v_isSharedCheck_367_ = !lean_is_exclusive(v___x_307_);
if (v_isSharedCheck_367_ == 0)
{
v___x_362_ = v___x_307_;
v_isShared_363_ = v_isSharedCheck_367_;
goto v_resetjp_361_;
}
else
{
lean_inc(v_a_360_);
lean_dec(v___x_307_);
v___x_362_ = lean_box(0);
v_isShared_363_ = v_isSharedCheck_367_;
goto v_resetjp_361_;
}
v_resetjp_361_:
{
lean_object* v___x_365_; 
if (v_isShared_363_ == 0)
{
v___x_365_ = v___x_362_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_366_; 
v_reuseFailAlloc_366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_366_, 0, v_a_360_);
v___x_365_ = v_reuseFailAlloc_366_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
return v___x_365_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_specializePartialApp___boxed(lean_object* v_info_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_){
_start:
{
lean_object* v_res_377_; 
v_res_377_ = l_Lean_Compiler_LCNF_Simp_specializePartialApp(v_info_368_, v_a_369_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_);
lean_dec(v_a_375_);
lean_dec_ref(v_a_374_);
lean_dec(v_a_373_);
lean_dec_ref(v_a_372_);
lean_dec_ref(v_a_371_);
lean_dec(v_a_370_);
lean_dec_ref(v_a_369_);
return v_res_377_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0(lean_object* v_00_u03b2_378_, lean_object* v_m_379_, lean_object* v_a_380_, lean_object* v_b_381_){
_start:
{
lean_object* v___x_382_; 
v___x_382_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0___redArg(v_m_379_, v_a_380_, v_b_381_);
return v___x_382_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1(lean_object* v_as_383_, size_t v_sz_384_, size_t v_i_385_, lean_object* v_b_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_){
_start:
{
lean_object* v___x_395_; 
v___x_395_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1___redArg(v_as_383_, v_sz_384_, v_i_385_, v_b_386_);
return v___x_395_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1___boxed(lean_object* v_as_396_, lean_object* v_sz_397_, lean_object* v_i_398_, lean_object* v_b_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_){
_start:
{
size_t v_sz_boxed_408_; size_t v_i_boxed_409_; lean_object* v_res_410_; 
v_sz_boxed_408_ = lean_unbox_usize(v_sz_397_);
lean_dec(v_sz_397_);
v_i_boxed_409_ = lean_unbox_usize(v_i_398_);
lean_dec(v_i_398_);
v_res_410_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1(v_as_396_, v_sz_boxed_408_, v_i_boxed_409_, v_b_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_);
lean_dec(v___y_406_);
lean_dec_ref(v___y_405_);
lean_dec(v___y_404_);
lean_dec_ref(v___y_403_);
lean_dec_ref(v___y_402_);
lean_dec(v___y_401_);
lean_dec_ref(v___y_400_);
lean_dec_ref(v_as_396_);
return v_res_410_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2(lean_object* v_inst_411_, lean_object* v_R_412_, lean_object* v_a_413_, lean_object* v_b_414_, lean_object* v_c_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_){
_start:
{
lean_object* v___x_424_; 
v___x_424_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2___redArg(v_a_413_, v_b_414_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2___boxed(lean_object* v_inst_425_, lean_object* v_R_426_, lean_object* v_a_427_, lean_object* v_b_428_, lean_object* v_c_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_){
_start:
{
lean_object* v_res_438_; 
v_res_438_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2(v_inst_425_, v_R_426_, v_a_427_, v_b_428_, v_c_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_);
lean_dec(v___y_436_);
lean_dec_ref(v___y_435_);
lean_dec(v___y_434_);
lean_dec_ref(v___y_433_);
lean_dec_ref(v___y_432_);
lean_dec(v___y_431_);
lean_dec_ref(v___y_430_);
return v_res_438_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__0(lean_object* v_00_u03b2_439_, lean_object* v_a_440_, lean_object* v_x_441_){
_start:
{
uint8_t v___x_442_; 
v___x_442_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__0___redArg(v_a_440_, v_x_441_);
return v___x_442_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__0___boxed(lean_object* v_00_u03b2_443_, lean_object* v_a_444_, lean_object* v_x_445_){
_start:
{
uint8_t v_res_446_; lean_object* v_r_447_; 
v_res_446_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__0(v_00_u03b2_443_, v_a_444_, v_x_445_);
lean_dec(v_x_445_);
lean_dec(v_a_444_);
v_r_447_ = lean_box(v_res_446_);
return v_r_447_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1(lean_object* v_00_u03b2_448_, lean_object* v_data_449_){
_start:
{
lean_object* v___x_450_; 
v___x_450_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1___redArg(v_data_449_);
return v___x_450_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__2(lean_object* v_00_u03b2_451_, lean_object* v_a_452_, lean_object* v_b_453_, lean_object* v_x_454_){
_start:
{
lean_object* v___x_455_; 
v___x_455_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__2___redArg(v_a_452_, v_b_453_, v_x_454_);
return v___x_455_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_456_, lean_object* v_i_457_, lean_object* v_source_458_, lean_object* v_target_459_){
_start:
{
lean_object* v___x_460_; 
v___x_460_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1_spec__2___redArg(v_i_457_, v_source_458_, v_target_459_);
return v___x_460_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_461_, lean_object* v_x_462_, lean_object* v_x_463_){
_start:
{
lean_object* v___x_464_; 
v___x_464_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1_spec__2_spec__5___redArg(v_x_462_, v_x_463_);
return v___x_464_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineJp_x3f(lean_object* v_fvarId_465_, lean_object* v_args_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_){
_start:
{
uint8_t v___x_475_; lean_object* v___x_476_; 
v___x_475_ = 0;
v___x_476_ = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_475_, v_fvarId_465_, v_a_471_);
if (lean_ptr_tag(v___x_476_) == 0)
{
lean_object* v_a_477_; lean_object* v___x_479_; uint8_t v_isShared_480_; uint8_t v_isSharedCheck_541_; 
v_a_477_ = lean_ctor_get(v___x_476_, 0);
v_isSharedCheck_541_ = !lean_is_exclusive(v___x_476_);
if (v_isSharedCheck_541_ == 0)
{
v___x_479_ = v___x_476_;
v_isShared_480_ = v_isSharedCheck_541_;
goto v_resetjp_478_;
}
else
{
lean_inc(v_a_477_);
lean_dec(v___x_476_);
v___x_479_ = lean_box(0);
v_isShared_480_ = v_isSharedCheck_541_;
goto v_resetjp_478_;
}
v_resetjp_478_:
{
if (lean_obj_tag(v_a_477_) == 1)
{
lean_object* v_val_481_; lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_536_; 
lean_del_object(v___x_479_);
v_val_481_ = lean_ctor_get(v_a_477_, 0);
v_isSharedCheck_536_ = !lean_is_exclusive(v_a_477_);
if (v_isSharedCheck_536_ == 0)
{
v___x_483_ = v_a_477_;
v_isShared_484_ = v_isSharedCheck_536_;
goto v_resetjp_482_;
}
else
{
lean_inc(v_val_481_);
lean_dec(v_a_477_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_536_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
lean_object* v___x_485_; 
v___x_485_ = l_Lean_Compiler_LCNF_Simp_shouldInlineLocal___redArg(v_val_481_, v_a_468_, v_a_470_);
if (lean_ptr_tag(v___x_485_) == 0)
{
lean_object* v_a_486_; lean_object* v___x_488_; uint8_t v_isShared_489_; uint8_t v_isSharedCheck_527_; 
v_a_486_ = lean_ctor_get(v___x_485_, 0);
v_isSharedCheck_527_ = !lean_is_exclusive(v___x_485_);
if (v_isSharedCheck_527_ == 0)
{
v___x_488_ = v___x_485_;
v_isShared_489_ = v_isSharedCheck_527_;
goto v_resetjp_487_;
}
else
{
lean_inc(v_a_486_);
lean_dec(v___x_485_);
v___x_488_ = lean_box(0);
v_isShared_489_ = v_isSharedCheck_527_;
goto v_resetjp_487_;
}
v_resetjp_487_:
{
uint8_t v___x_490_; 
v___x_490_ = lean_unbox(v_a_486_);
lean_dec(v_a_486_);
if (v___x_490_ == 0)
{
lean_object* v___x_491_; lean_object* v___x_493_; 
lean_del_object(v___x_483_);
lean_dec(v_val_481_);
lean_dec_ref(v_args_466_);
v___x_491_ = lean_box(0);
if (v_isShared_489_ == 0)
{
lean_ctor_set(v___x_488_, 0, v___x_491_);
v___x_493_ = v___x_488_;
goto v_reusejp_492_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v___x_491_);
v___x_493_ = v_reuseFailAlloc_494_;
goto v_reusejp_492_;
}
v_reusejp_492_:
{
return v___x_493_;
}
}
else
{
lean_object* v___x_495_; 
lean_del_object(v___x_488_);
v___x_495_ = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v_a_468_);
if (lean_ptr_tag(v___x_495_) == 0)
{
lean_object* v_params_496_; lean_object* v_value_497_; uint8_t v___x_498_; lean_object* v___x_499_; 
lean_dec_ref_known(v___x_495_, 1);
v_params_496_ = lean_ctor_get(v_val_481_, 2);
lean_inc_ref(v_params_496_);
v_value_497_ = lean_ctor_get(v_val_481_, 4);
lean_inc_ref(v_value_497_);
lean_dec(v_val_481_);
v___x_498_ = 0;
v___x_499_ = l_Lean_Compiler_LCNF_Simp_betaReduce(v_params_496_, v_value_497_, v_args_466_, v___x_498_, v_a_467_, v_a_468_, v_a_469_, v_a_470_, v_a_471_, v_a_472_, v_a_473_);
lean_dec_ref(v_params_496_);
if (lean_ptr_tag(v___x_499_) == 0)
{
lean_object* v_a_500_; lean_object* v___x_502_; uint8_t v_isShared_503_; uint8_t v_isSharedCheck_510_; 
v_a_500_ = lean_ctor_get(v___x_499_, 0);
v_isSharedCheck_510_ = !lean_is_exclusive(v___x_499_);
if (v_isSharedCheck_510_ == 0)
{
v___x_502_ = v___x_499_;
v_isShared_503_ = v_isSharedCheck_510_;
goto v_resetjp_501_;
}
else
{
lean_inc(v_a_500_);
lean_dec(v___x_499_);
v___x_502_ = lean_box(0);
v_isShared_503_ = v_isSharedCheck_510_;
goto v_resetjp_501_;
}
v_resetjp_501_:
{
lean_object* v___x_505_; 
if (v_isShared_484_ == 0)
{
lean_ctor_set(v___x_483_, 0, v_a_500_);
v___x_505_ = v___x_483_;
goto v_reusejp_504_;
}
else
{
lean_object* v_reuseFailAlloc_509_; 
v_reuseFailAlloc_509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_509_, 0, v_a_500_);
v___x_505_ = v_reuseFailAlloc_509_;
goto v_reusejp_504_;
}
v_reusejp_504_:
{
lean_object* v___x_507_; 
if (v_isShared_503_ == 0)
{
lean_ctor_set(v___x_502_, 0, v___x_505_);
v___x_507_ = v___x_502_;
goto v_reusejp_506_;
}
else
{
lean_object* v_reuseFailAlloc_508_; 
v_reuseFailAlloc_508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_508_, 0, v___x_505_);
v___x_507_ = v_reuseFailAlloc_508_;
goto v_reusejp_506_;
}
v_reusejp_506_:
{
return v___x_507_;
}
}
}
}
else
{
lean_object* v_a_511_; lean_object* v___x_513_; uint8_t v_isShared_514_; uint8_t v_isSharedCheck_518_; 
lean_del_object(v___x_483_);
v_a_511_ = lean_ctor_get(v___x_499_, 0);
v_isSharedCheck_518_ = !lean_is_exclusive(v___x_499_);
if (v_isSharedCheck_518_ == 0)
{
v___x_513_ = v___x_499_;
v_isShared_514_ = v_isSharedCheck_518_;
goto v_resetjp_512_;
}
else
{
lean_inc(v_a_511_);
lean_dec(v___x_499_);
v___x_513_ = lean_box(0);
v_isShared_514_ = v_isSharedCheck_518_;
goto v_resetjp_512_;
}
v_resetjp_512_:
{
lean_object* v___x_516_; 
if (v_isShared_514_ == 0)
{
v___x_516_ = v___x_513_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v_a_511_);
v___x_516_ = v_reuseFailAlloc_517_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
return v___x_516_;
}
}
}
}
else
{
lean_object* v_a_519_; lean_object* v___x_521_; uint8_t v_isShared_522_; uint8_t v_isSharedCheck_526_; 
lean_del_object(v___x_483_);
lean_dec(v_val_481_);
lean_dec_ref(v_args_466_);
v_a_519_ = lean_ctor_get(v___x_495_, 0);
v_isSharedCheck_526_ = !lean_is_exclusive(v___x_495_);
if (v_isSharedCheck_526_ == 0)
{
v___x_521_ = v___x_495_;
v_isShared_522_ = v_isSharedCheck_526_;
goto v_resetjp_520_;
}
else
{
lean_inc(v_a_519_);
lean_dec(v___x_495_);
v___x_521_ = lean_box(0);
v_isShared_522_ = v_isSharedCheck_526_;
goto v_resetjp_520_;
}
v_resetjp_520_:
{
lean_object* v___x_524_; 
if (v_isShared_522_ == 0)
{
v___x_524_ = v___x_521_;
goto v_reusejp_523_;
}
else
{
lean_object* v_reuseFailAlloc_525_; 
v_reuseFailAlloc_525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_525_, 0, v_a_519_);
v___x_524_ = v_reuseFailAlloc_525_;
goto v_reusejp_523_;
}
v_reusejp_523_:
{
return v___x_524_;
}
}
}
}
}
}
else
{
lean_object* v_a_528_; lean_object* v___x_530_; uint8_t v_isShared_531_; uint8_t v_isSharedCheck_535_; 
lean_del_object(v___x_483_);
lean_dec(v_val_481_);
lean_dec_ref(v_args_466_);
v_a_528_ = lean_ctor_get(v___x_485_, 0);
v_isSharedCheck_535_ = !lean_is_exclusive(v___x_485_);
if (v_isSharedCheck_535_ == 0)
{
v___x_530_ = v___x_485_;
v_isShared_531_ = v_isSharedCheck_535_;
goto v_resetjp_529_;
}
else
{
lean_inc(v_a_528_);
lean_dec(v___x_485_);
v___x_530_ = lean_box(0);
v_isShared_531_ = v_isSharedCheck_535_;
goto v_resetjp_529_;
}
v_resetjp_529_:
{
lean_object* v___x_533_; 
if (v_isShared_531_ == 0)
{
v___x_533_ = v___x_530_;
goto v_reusejp_532_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v_a_528_);
v___x_533_ = v_reuseFailAlloc_534_;
goto v_reusejp_532_;
}
v_reusejp_532_:
{
return v___x_533_;
}
}
}
}
}
else
{
lean_object* v___x_537_; lean_object* v___x_539_; 
lean_dec(v_a_477_);
lean_dec_ref(v_args_466_);
v___x_537_ = lean_box(0);
if (v_isShared_480_ == 0)
{
lean_ctor_set(v___x_479_, 0, v___x_537_);
v___x_539_ = v___x_479_;
goto v_reusejp_538_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v___x_537_);
v___x_539_ = v_reuseFailAlloc_540_;
goto v_reusejp_538_;
}
v_reusejp_538_:
{
return v___x_539_;
}
}
}
}
else
{
lean_object* v_a_542_; lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_549_; 
lean_dec_ref(v_args_466_);
v_a_542_ = lean_ctor_get(v___x_476_, 0);
v_isSharedCheck_549_ = !lean_is_exclusive(v___x_476_);
if (v_isSharedCheck_549_ == 0)
{
v___x_544_ = v___x_476_;
v_isShared_545_ = v_isSharedCheck_549_;
goto v_resetjp_543_;
}
else
{
lean_inc(v_a_542_);
lean_dec(v___x_476_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_549_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
lean_object* v___x_547_; 
if (v_isShared_545_ == 0)
{
v___x_547_ = v___x_544_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v_a_542_);
v___x_547_ = v_reuseFailAlloc_548_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
return v___x_547_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineJp_x3f___boxed(lean_object* v_fvarId_550_, lean_object* v_args_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_){
_start:
{
lean_object* v_res_560_; 
v_res_560_ = l_Lean_Compiler_LCNF_Simp_inlineJp_x3f(v_fvarId_550_, v_args_551_, v_a_552_, v_a_553_, v_a_554_, v_a_555_, v_a_556_, v_a_557_, v_a_558_);
lean_dec(v_a_558_);
lean_dec_ref(v_a_557_);
lean_dec(v_a_556_);
lean_dec_ref(v_a_555_);
lean_dec_ref(v_a_554_);
lean_dec(v_a_553_);
lean_dec_ref(v_a_552_);
lean_dec(v_fvarId_550_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0___redArg(lean_object* v_declName_561_, lean_object* v___y_562_){
_start:
{
lean_object* v___x_564_; lean_object* v_env_565_; uint8_t v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_564_ = lean_st_ref_get(v___y_562_);
v_env_565_ = lean_ctor_get(v___x_564_, 0);
lean_inc_ref(v_env_565_);
lean_dec(v___x_564_);
v___x_566_ = l_Lean_isInstanceReducibleCore(v_env_565_, v_declName_561_);
lean_dec_ref(v_env_565_);
v___x_567_ = lean_box(v___x_566_);
v___x_568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_568_, 0, v___x_567_);
v___x_569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_569_, 0, v___x_568_);
return v___x_569_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0___redArg___boxed(lean_object* v_declName_570_, lean_object* v___y_571_, lean_object* v___y_572_){
_start:
{
lean_object* v_res_573_; 
v_res_573_ = l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0___redArg(v_declName_570_, v___y_571_);
lean_dec(v___y_571_);
return v_res_573_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0(lean_object* v_declName_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_){
_start:
{
lean_object* v___x_583_; 
v___x_583_ = l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0___redArg(v_declName_574_, v___y_581_);
return v___x_583_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0___boxed(lean_object* v_declName_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0(v_declName_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_, v___y_591_);
lean_dec(v___y_591_);
lean_dec_ref(v___y_590_);
lean_dec(v___y_589_);
lean_dec_ref(v___y_588_);
lean_dec_ref(v___y_587_);
lean_dec(v___y_586_);
lean_dec_ref(v___y_585_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1___redArg(size_t v_sz_594_, size_t v_i_595_, lean_object* v_bs_596_){
_start:
{
uint8_t v___x_597_; 
v___x_597_ = lean_usize_dec_lt(v_i_595_, v_sz_594_);
if (v___x_597_ == 0)
{
return v_bs_596_;
}
else
{
lean_object* v_v_598_; lean_object* v_fvarId_599_; lean_object* v___x_600_; lean_object* v_bs_x27_601_; lean_object* v___x_602_; size_t v___x_603_; size_t v___x_604_; lean_object* v___x_605_; 
v_v_598_ = lean_array_uget_borrowed(v_bs_596_, v_i_595_);
v_fvarId_599_ = lean_ctor_get(v_v_598_, 0);
lean_inc(v_fvarId_599_);
v___x_600_ = lean_unsigned_to_nat(0u);
v_bs_x27_601_ = lean_array_uset(v_bs_596_, v_i_595_, v___x_600_);
v___x_602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_602_, 0, v_fvarId_599_);
v___x_603_ = ((size_t)1ULL);
v___x_604_ = lean_usize_add(v_i_595_, v___x_603_);
v___x_605_ = lean_array_uset(v_bs_x27_601_, v_i_595_, v___x_602_);
v_i_595_ = v___x_604_;
v_bs_596_ = v___x_605_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1___redArg___boxed(lean_object* v_sz_607_, lean_object* v_i_608_, lean_object* v_bs_609_){
_start:
{
size_t v_sz_boxed_610_; size_t v_i_boxed_611_; lean_object* v_res_612_; 
v_sz_boxed_610_ = lean_unbox_usize(v_sz_607_);
lean_dec(v_sz_607_);
v_i_boxed_611_ = lean_unbox_usize(v_i_608_);
lean_dec(v_i_608_);
v_res_612_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1___redArg(v_sz_boxed_610_, v_i_boxed_611_, v_bs_609_);
return v_res_612_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f(lean_object* v_letDecl_616_, lean_object* v_a_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_){
_start:
{
lean_object* v_config_628_; uint8_t v_etaPoly_629_; 
v_config_628_ = lean_ctor_get(v_a_617_, 1);
v_etaPoly_629_ = lean_ctor_get_uint8(v_config_628_, 0);
if (v_etaPoly_629_ == 0)
{
lean_object* v___x_630_; lean_object* v___x_631_; 
lean_dec_ref(v_letDecl_616_);
v___x_630_ = lean_box(0);
v___x_631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_631_, 0, v___x_630_);
return v___x_631_;
}
else
{
lean_object* v_value_632_; 
v_value_632_ = lean_ctor_get(v_letDecl_616_, 3);
lean_inc(v_value_632_);
if (lean_obj_tag(v_value_632_) == 3)
{
lean_object* v_fvarId_633_; lean_object* v_type_634_; lean_object* v_declName_635_; lean_object* v_us_636_; lean_object* v_args_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_797_; 
v_fvarId_633_ = lean_ctor_get(v_letDecl_616_, 0);
v_type_634_ = lean_ctor_get(v_letDecl_616_, 2);
v_declName_635_ = lean_ctor_get(v_value_632_, 0);
v_us_636_ = lean_ctor_get(v_value_632_, 1);
v_args_637_ = lean_ctor_get(v_value_632_, 2);
v_isSharedCheck_797_ = !lean_is_exclusive(v_value_632_);
if (v_isSharedCheck_797_ == 0)
{
v___x_639_ = v_value_632_;
v_isShared_640_ = v_isSharedCheck_797_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_args_637_);
lean_inc(v_us_636_);
lean_inc(v_declName_635_);
lean_dec(v_value_632_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_797_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v___x_641_; lean_object* v_env_642_; uint8_t v___x_643_; lean_object* v___x_644_; 
v___x_641_ = lean_st_ref_get(v_a_623_);
v_env_642_ = lean_ctor_get(v___x_641_, 0);
lean_inc_ref(v_env_642_);
lean_dec(v___x_641_);
v___x_643_ = 0;
v___x_644_ = l_Lean_Environment_find_x3f(v_env_642_, v_declName_635_, v___x_643_);
lean_dec_ref(v_env_642_);
if (lean_obj_tag(v___x_644_) == 1)
{
lean_object* v_val_645_; lean_object* v___x_646_; lean_object* v___x_647_; 
v_val_645_ = lean_ctor_get(v___x_644_, 0);
lean_inc(v_val_645_);
lean_dec_ref_known(v___x_644_, 1);
v___x_646_ = l_Lean_ConstantInfo_type(v_val_645_);
lean_dec(v_val_645_);
v___x_647_ = l_Lean_Compiler_LCNF_hasLocalInst___redArg(v___x_646_, v_a_623_);
if (lean_ptr_tag(v___x_647_) == 0)
{
lean_object* v_a_648_; lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_786_; 
v_a_648_ = lean_ctor_get(v___x_647_, 0);
v_isSharedCheck_786_ = !lean_is_exclusive(v___x_647_);
if (v_isSharedCheck_786_ == 0)
{
v___x_650_ = v___x_647_;
v_isShared_651_ = v_isSharedCheck_786_;
goto v_resetjp_649_;
}
else
{
lean_inc(v_a_648_);
lean_dec(v___x_647_);
v___x_650_ = lean_box(0);
v_isShared_651_ = v_isSharedCheck_786_;
goto v_resetjp_649_;
}
v_resetjp_649_:
{
uint8_t v___x_652_; 
v___x_652_ = lean_unbox(v_a_648_);
lean_dec(v_a_648_);
if (v___x_652_ == 0)
{
lean_object* v___x_653_; lean_object* v___x_655_; 
lean_del_object(v___x_639_);
lean_dec_ref(v_args_637_);
lean_dec(v_us_636_);
lean_dec(v_declName_635_);
lean_dec_ref(v_letDecl_616_);
v___x_653_ = lean_box(0);
if (v_isShared_651_ == 0)
{
lean_ctor_set(v___x_650_, 0, v___x_653_);
v___x_655_ = v___x_650_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_656_; 
v_reuseFailAlloc_656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_656_, 0, v___x_653_);
v___x_655_ = v_reuseFailAlloc_656_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
return v___x_655_;
}
}
else
{
lean_object* v___x_657_; lean_object* v_a_658_; lean_object* v___x_660_; uint8_t v_isShared_661_; uint8_t v_isSharedCheck_785_; 
lean_del_object(v___x_650_);
lean_inc(v_declName_635_);
v___x_657_ = l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0___redArg(v_declName_635_, v_a_623_);
v_a_658_ = lean_ctor_get(v___x_657_, 0);
v_isSharedCheck_785_ = !lean_is_exclusive(v___x_657_);
if (v_isSharedCheck_785_ == 0)
{
v___x_660_ = v___x_657_;
v_isShared_661_ = v_isSharedCheck_785_;
goto v_resetjp_659_;
}
else
{
lean_inc(v_a_658_);
lean_dec(v___x_657_);
v___x_660_ = lean_box(0);
v_isShared_661_ = v_isSharedCheck_785_;
goto v_resetjp_659_;
}
v_resetjp_659_:
{
lean_object* v_val_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_784_; 
v_val_662_ = lean_ctor_get(v_a_658_, 0);
v_isSharedCheck_784_ = !lean_is_exclusive(v_a_658_);
if (v_isSharedCheck_784_ == 0)
{
v___x_664_ = v_a_658_;
v_isShared_665_ = v_isSharedCheck_784_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_val_662_);
lean_dec(v_a_658_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_784_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
uint8_t v___x_666_; 
v___x_666_ = lean_unbox(v_val_662_);
lean_dec(v_val_662_);
if (v___x_666_ == 0)
{
lean_object* v___x_667_; 
lean_del_object(v___x_660_);
v___x_667_ = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_620_);
if (lean_ptr_tag(v___x_667_) == 0)
{
lean_object* v_a_668_; uint8_t v___x_669_; lean_object* v___x_670_; 
v_a_668_ = lean_ctor_get(v___x_667_, 0);
lean_inc(v_a_668_);
lean_dec_ref_known(v___x_667_, 1);
v___x_669_ = lean_unbox(v_a_668_);
lean_inc(v_declName_635_);
v___x_670_ = l_Lean_Compiler_LCNF_getDeclAt_x3f(v_declName_635_, v___x_669_, v_a_622_, v_a_623_);
if (lean_ptr_tag(v___x_670_) == 0)
{
lean_object* v_a_671_; lean_object* v___x_673_; uint8_t v_isShared_674_; uint8_t v_isSharedCheck_763_; 
v_a_671_ = lean_ctor_get(v___x_670_, 0);
v_isSharedCheck_763_ = !lean_is_exclusive(v___x_670_);
if (v_isSharedCheck_763_ == 0)
{
v___x_673_ = v___x_670_;
v_isShared_674_ = v_isSharedCheck_763_;
goto v_resetjp_672_;
}
else
{
lean_inc(v_a_671_);
lean_dec(v___x_670_);
v___x_673_ = lean_box(0);
v_isShared_674_ = v_isSharedCheck_763_;
goto v_resetjp_672_;
}
v_resetjp_672_:
{
if (lean_obj_tag(v_a_671_) == 1)
{
lean_object* v_val_675_; lean_object* v___x_677_; uint8_t v_isShared_678_; uint8_t v_isSharedCheck_762_; 
v_val_675_ = lean_ctor_get(v_a_671_, 0);
v_isSharedCheck_762_ = !lean_is_exclusive(v_a_671_);
if (v_isSharedCheck_762_ == 0)
{
v___x_677_ = v_a_671_;
v_isShared_678_ = v_isSharedCheck_762_;
goto v_resetjp_676_;
}
else
{
lean_inc(v_val_675_);
lean_dec(v_a_671_);
v___x_677_ = lean_box(0);
v_isShared_678_ = v_isSharedCheck_762_;
goto v_resetjp_676_;
}
v_resetjp_676_:
{
uint8_t v___x_679_; uint8_t v___x_680_; 
v___x_679_ = lean_unbox(v_a_668_);
lean_dec(v_a_668_);
v___x_680_ = l_Lean_Compiler_LCNF_Phase_toPurity(v___x_679_);
if (v___x_680_ == 0)
{
lean_object* v___x_681_; lean_object* v___x_682_; uint8_t v___x_683_; 
v___x_681_ = lean_array_get_size(v_args_637_);
v___x_682_ = l_Lean_Compiler_LCNF_Decl_getArity___redArg(v_val_675_);
lean_dec(v_val_675_);
v___x_683_ = lean_nat_dec_lt(v___x_681_, v___x_682_);
lean_dec(v___x_682_);
if (v___x_683_ == 0)
{
lean_object* v___x_684_; lean_object* v___x_686_; 
lean_del_object(v___x_677_);
lean_del_object(v___x_664_);
lean_del_object(v___x_639_);
lean_dec_ref(v_args_637_);
lean_dec(v_us_636_);
lean_dec(v_declName_635_);
lean_dec_ref(v_letDecl_616_);
v___x_684_ = lean_box(0);
if (v_isShared_674_ == 0)
{
lean_ctor_set(v___x_673_, 0, v___x_684_);
v___x_686_ = v___x_673_;
goto v_reusejp_685_;
}
else
{
lean_object* v_reuseFailAlloc_687_; 
v_reuseFailAlloc_687_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_687_, 0, v___x_684_);
v___x_686_ = v_reuseFailAlloc_687_;
goto v_reusejp_685_;
}
v_reusejp_685_:
{
return v___x_686_;
}
}
else
{
lean_object* v___x_688_; 
lean_del_object(v___x_673_);
lean_inc_ref(v_type_634_);
v___x_688_ = l_Lean_Compiler_LCNF_mkNewParams(v___x_680_, v_type_634_, v_a_620_, v_a_621_, v_a_622_, v_a_623_);
if (lean_ptr_tag(v___x_688_) == 0)
{
lean_object* v_a_689_; size_t v_sz_690_; size_t v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_695_; 
v_a_689_ = lean_ctor_get(v___x_688_, 0);
lean_inc_n(v_a_689_, 2);
lean_dec_ref_known(v___x_688_, 1);
v_sz_690_ = lean_array_size(v_a_689_);
v___x_691_ = ((size_t)0ULL);
v___x_692_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1___redArg(v_sz_690_, v___x_691_, v_a_689_);
v___x_693_ = l_Array_append___redArg(v_args_637_, v___x_692_);
lean_dec_ref(v___x_692_);
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 2, v___x_693_);
v___x_695_ = v___x_639_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_753_; 
v_reuseFailAlloc_753_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_753_, 0, v_declName_635_);
lean_ctor_set(v_reuseFailAlloc_753_, 1, v_us_636_);
lean_ctor_set(v_reuseFailAlloc_753_, 2, v___x_693_);
v___x_695_ = v_reuseFailAlloc_753_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_696_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__1));
v___x_697_ = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_680_, v___x_695_, v___x_696_, v_a_620_, v_a_621_, v_a_622_, v_a_623_);
if (lean_ptr_tag(v___x_697_) == 0)
{
lean_object* v_a_698_; lean_object* v_fvarId_699_; lean_object* v___x_701_; 
v_a_698_ = lean_ctor_get(v___x_697_, 0);
lean_inc(v_a_698_);
lean_dec_ref_known(v___x_697_, 1);
v_fvarId_699_ = lean_ctor_get(v_a_698_, 0);
lean_inc(v_fvarId_699_);
if (v_isShared_665_ == 0)
{
lean_ctor_set_tag(v___x_664_, 5);
lean_ctor_set(v___x_664_, 0, v_fvarId_699_);
v___x_701_ = v___x_664_;
goto v_reusejp_700_;
}
else
{
lean_object* v_reuseFailAlloc_744_; 
v_reuseFailAlloc_744_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_744_, 0, v_fvarId_699_);
v___x_701_ = v_reuseFailAlloc_744_;
goto v_reusejp_700_;
}
v_reusejp_700_:
{
lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; 
v___x_702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_702_, 0, v_a_698_);
lean_ctor_set(v___x_702_, 1, v___x_701_);
v___x_703_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__4));
v___x_704_ = l_Lean_Compiler_LCNF_mkAuxFunDecl(v_a_689_, v___x_702_, v___x_703_, v_a_620_, v_a_621_, v_a_622_, v_a_623_);
if (lean_ptr_tag(v___x_704_) == 0)
{
lean_object* v_a_705_; lean_object* v_fvarId_706_; lean_object* v___x_708_; 
v_a_705_ = lean_ctor_get(v___x_704_, 0);
lean_inc(v_a_705_);
lean_dec_ref_known(v___x_704_, 1);
v_fvarId_706_ = lean_ctor_get(v_a_705_, 0);
lean_inc(v_fvarId_706_);
if (v_isShared_678_ == 0)
{
lean_ctor_set(v___x_677_, 0, v_a_705_);
v___x_708_ = v___x_677_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_735_; 
v_reuseFailAlloc_735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_735_, 0, v_a_705_);
v___x_708_ = v_reuseFailAlloc_735_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
lean_object* v___x_709_; 
lean_inc(v_fvarId_633_);
v___x_709_ = l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(v_fvarId_633_, v_fvarId_706_, v_a_618_, v_a_620_, v_a_621_, v_a_622_, v_a_623_);
if (lean_ptr_tag(v___x_709_) == 0)
{
lean_object* v___x_710_; 
lean_dec_ref_known(v___x_709_, 1);
v___x_710_ = l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg(v_letDecl_616_, v_a_618_, v_a_621_);
lean_dec_ref(v_letDecl_616_);
if (lean_ptr_tag(v___x_710_) == 0)
{
lean_object* v___x_712_; uint8_t v_isShared_713_; uint8_t v_isSharedCheck_717_; 
v_isSharedCheck_717_ = !lean_is_exclusive(v___x_710_);
if (v_isSharedCheck_717_ == 0)
{
lean_object* v_unused_718_; 
v_unused_718_ = lean_ctor_get(v___x_710_, 0);
lean_dec(v_unused_718_);
v___x_712_ = v___x_710_;
v_isShared_713_ = v_isSharedCheck_717_;
goto v_resetjp_711_;
}
else
{
lean_dec(v___x_710_);
v___x_712_ = lean_box(0);
v_isShared_713_ = v_isSharedCheck_717_;
goto v_resetjp_711_;
}
v_resetjp_711_:
{
lean_object* v___x_715_; 
if (v_isShared_713_ == 0)
{
lean_ctor_set(v___x_712_, 0, v___x_708_);
v___x_715_ = v___x_712_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v___x_708_);
v___x_715_ = v_reuseFailAlloc_716_;
goto v_reusejp_714_;
}
v_reusejp_714_:
{
return v___x_715_;
}
}
}
else
{
lean_object* v_a_719_; lean_object* v___x_721_; uint8_t v_isShared_722_; uint8_t v_isSharedCheck_726_; 
lean_dec_ref(v___x_708_);
v_a_719_ = lean_ctor_get(v___x_710_, 0);
v_isSharedCheck_726_ = !lean_is_exclusive(v___x_710_);
if (v_isSharedCheck_726_ == 0)
{
v___x_721_ = v___x_710_;
v_isShared_722_ = v_isSharedCheck_726_;
goto v_resetjp_720_;
}
else
{
lean_inc(v_a_719_);
lean_dec(v___x_710_);
v___x_721_ = lean_box(0);
v_isShared_722_ = v_isSharedCheck_726_;
goto v_resetjp_720_;
}
v_resetjp_720_:
{
lean_object* v___x_724_; 
if (v_isShared_722_ == 0)
{
v___x_724_ = v___x_721_;
goto v_reusejp_723_;
}
else
{
lean_object* v_reuseFailAlloc_725_; 
v_reuseFailAlloc_725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_725_, 0, v_a_719_);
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
else
{
lean_object* v_a_727_; lean_object* v___x_729_; uint8_t v_isShared_730_; uint8_t v_isSharedCheck_734_; 
lean_dec_ref(v___x_708_);
lean_dec_ref(v_letDecl_616_);
v_a_727_ = lean_ctor_get(v___x_709_, 0);
v_isSharedCheck_734_ = !lean_is_exclusive(v___x_709_);
if (v_isSharedCheck_734_ == 0)
{
v___x_729_ = v___x_709_;
v_isShared_730_ = v_isSharedCheck_734_;
goto v_resetjp_728_;
}
else
{
lean_inc(v_a_727_);
lean_dec(v___x_709_);
v___x_729_ = lean_box(0);
v_isShared_730_ = v_isSharedCheck_734_;
goto v_resetjp_728_;
}
v_resetjp_728_:
{
lean_object* v___x_732_; 
if (v_isShared_730_ == 0)
{
v___x_732_ = v___x_729_;
goto v_reusejp_731_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v_a_727_);
v___x_732_ = v_reuseFailAlloc_733_;
goto v_reusejp_731_;
}
v_reusejp_731_:
{
return v___x_732_;
}
}
}
}
}
else
{
lean_object* v_a_736_; lean_object* v___x_738_; uint8_t v_isShared_739_; uint8_t v_isSharedCheck_743_; 
lean_del_object(v___x_677_);
lean_dec_ref(v_letDecl_616_);
v_a_736_ = lean_ctor_get(v___x_704_, 0);
v_isSharedCheck_743_ = !lean_is_exclusive(v___x_704_);
if (v_isSharedCheck_743_ == 0)
{
v___x_738_ = v___x_704_;
v_isShared_739_ = v_isSharedCheck_743_;
goto v_resetjp_737_;
}
else
{
lean_inc(v_a_736_);
lean_dec(v___x_704_);
v___x_738_ = lean_box(0);
v_isShared_739_ = v_isSharedCheck_743_;
goto v_resetjp_737_;
}
v_resetjp_737_:
{
lean_object* v___x_741_; 
if (v_isShared_739_ == 0)
{
v___x_741_ = v___x_738_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v_a_736_);
v___x_741_ = v_reuseFailAlloc_742_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
return v___x_741_;
}
}
}
}
}
else
{
lean_object* v_a_745_; lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_752_; 
lean_dec(v_a_689_);
lean_del_object(v___x_677_);
lean_del_object(v___x_664_);
lean_dec_ref(v_letDecl_616_);
v_a_745_ = lean_ctor_get(v___x_697_, 0);
v_isSharedCheck_752_ = !lean_is_exclusive(v___x_697_);
if (v_isSharedCheck_752_ == 0)
{
v___x_747_ = v___x_697_;
v_isShared_748_ = v_isSharedCheck_752_;
goto v_resetjp_746_;
}
else
{
lean_inc(v_a_745_);
lean_dec(v___x_697_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_752_;
goto v_resetjp_746_;
}
v_resetjp_746_:
{
lean_object* v___x_750_; 
if (v_isShared_748_ == 0)
{
v___x_750_ = v___x_747_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_751_; 
v_reuseFailAlloc_751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_751_, 0, v_a_745_);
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
}
else
{
lean_object* v_a_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_761_; 
lean_del_object(v___x_677_);
lean_del_object(v___x_664_);
lean_del_object(v___x_639_);
lean_dec_ref(v_args_637_);
lean_dec(v_us_636_);
lean_dec(v_declName_635_);
lean_dec_ref(v_letDecl_616_);
v_a_754_ = lean_ctor_get(v___x_688_, 0);
v_isSharedCheck_761_ = !lean_is_exclusive(v___x_688_);
if (v_isSharedCheck_761_ == 0)
{
v___x_756_ = v___x_688_;
v_isShared_757_ = v_isSharedCheck_761_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_a_754_);
lean_dec(v___x_688_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_761_;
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
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v_a_754_);
v___x_759_ = v_reuseFailAlloc_760_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
return v___x_759_;
}
}
}
}
}
else
{
lean_del_object(v___x_677_);
lean_dec(v_val_675_);
lean_del_object(v___x_673_);
lean_del_object(v___x_664_);
lean_del_object(v___x_639_);
lean_dec_ref(v_args_637_);
lean_dec(v_us_636_);
lean_dec(v_declName_635_);
lean_dec_ref(v_letDecl_616_);
goto v___jp_625_;
}
}
}
else
{
lean_del_object(v___x_673_);
lean_dec(v_a_671_);
lean_dec(v_a_668_);
lean_del_object(v___x_664_);
lean_del_object(v___x_639_);
lean_dec_ref(v_args_637_);
lean_dec(v_us_636_);
lean_dec(v_declName_635_);
lean_dec_ref(v_letDecl_616_);
goto v___jp_625_;
}
}
}
else
{
lean_object* v_a_764_; lean_object* v___x_766_; uint8_t v_isShared_767_; uint8_t v_isSharedCheck_771_; 
lean_dec(v_a_668_);
lean_del_object(v___x_664_);
lean_del_object(v___x_639_);
lean_dec_ref(v_args_637_);
lean_dec(v_us_636_);
lean_dec(v_declName_635_);
lean_dec_ref(v_letDecl_616_);
v_a_764_ = lean_ctor_get(v___x_670_, 0);
v_isSharedCheck_771_ = !lean_is_exclusive(v___x_670_);
if (v_isSharedCheck_771_ == 0)
{
v___x_766_ = v___x_670_;
v_isShared_767_ = v_isSharedCheck_771_;
goto v_resetjp_765_;
}
else
{
lean_inc(v_a_764_);
lean_dec(v___x_670_);
v___x_766_ = lean_box(0);
v_isShared_767_ = v_isSharedCheck_771_;
goto v_resetjp_765_;
}
v_resetjp_765_:
{
lean_object* v___x_769_; 
if (v_isShared_767_ == 0)
{
v___x_769_ = v___x_766_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_770_; 
v_reuseFailAlloc_770_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_770_, 0, v_a_764_);
v___x_769_ = v_reuseFailAlloc_770_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
return v___x_769_;
}
}
}
}
else
{
lean_object* v_a_772_; lean_object* v___x_774_; uint8_t v_isShared_775_; uint8_t v_isSharedCheck_779_; 
lean_del_object(v___x_664_);
lean_del_object(v___x_639_);
lean_dec_ref(v_args_637_);
lean_dec(v_us_636_);
lean_dec(v_declName_635_);
lean_dec_ref(v_letDecl_616_);
v_a_772_ = lean_ctor_get(v___x_667_, 0);
v_isSharedCheck_779_ = !lean_is_exclusive(v___x_667_);
if (v_isSharedCheck_779_ == 0)
{
v___x_774_ = v___x_667_;
v_isShared_775_ = v_isSharedCheck_779_;
goto v_resetjp_773_;
}
else
{
lean_inc(v_a_772_);
lean_dec(v___x_667_);
v___x_774_ = lean_box(0);
v_isShared_775_ = v_isSharedCheck_779_;
goto v_resetjp_773_;
}
v_resetjp_773_:
{
lean_object* v___x_777_; 
if (v_isShared_775_ == 0)
{
v___x_777_ = v___x_774_;
goto v_reusejp_776_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v_a_772_);
v___x_777_ = v_reuseFailAlloc_778_;
goto v_reusejp_776_;
}
v_reusejp_776_:
{
return v___x_777_;
}
}
}
}
else
{
lean_object* v___x_780_; lean_object* v___x_782_; 
lean_del_object(v___x_664_);
lean_del_object(v___x_639_);
lean_dec_ref(v_args_637_);
lean_dec(v_us_636_);
lean_dec(v_declName_635_);
lean_dec_ref(v_letDecl_616_);
v___x_780_ = lean_box(0);
if (v_isShared_661_ == 0)
{
lean_ctor_set(v___x_660_, 0, v___x_780_);
v___x_782_ = v___x_660_;
goto v_reusejp_781_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v___x_780_);
v___x_782_ = v_reuseFailAlloc_783_;
goto v_reusejp_781_;
}
v_reusejp_781_:
{
return v___x_782_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_787_; lean_object* v___x_789_; uint8_t v_isShared_790_; uint8_t v_isSharedCheck_794_; 
lean_del_object(v___x_639_);
lean_dec_ref(v_args_637_);
lean_dec(v_us_636_);
lean_dec(v_declName_635_);
lean_dec_ref(v_letDecl_616_);
v_a_787_ = lean_ctor_get(v___x_647_, 0);
v_isSharedCheck_794_ = !lean_is_exclusive(v___x_647_);
if (v_isSharedCheck_794_ == 0)
{
v___x_789_ = v___x_647_;
v_isShared_790_ = v_isSharedCheck_794_;
goto v_resetjp_788_;
}
else
{
lean_inc(v_a_787_);
lean_dec(v___x_647_);
v___x_789_ = lean_box(0);
v_isShared_790_ = v_isSharedCheck_794_;
goto v_resetjp_788_;
}
v_resetjp_788_:
{
lean_object* v___x_792_; 
if (v_isShared_790_ == 0)
{
v___x_792_ = v___x_789_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v_a_787_);
v___x_792_ = v_reuseFailAlloc_793_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
return v___x_792_;
}
}
}
}
else
{
lean_object* v___x_795_; lean_object* v___x_796_; 
lean_dec(v___x_644_);
lean_del_object(v___x_639_);
lean_dec_ref(v_args_637_);
lean_dec(v_us_636_);
lean_dec(v_declName_635_);
lean_dec_ref(v_letDecl_616_);
v___x_795_ = lean_box(0);
v___x_796_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_796_, 0, v___x_795_);
return v___x_796_;
}
}
}
else
{
lean_object* v___x_798_; lean_object* v___x_799_; 
lean_dec(v_value_632_);
lean_dec_ref(v_letDecl_616_);
v___x_798_ = lean_box(0);
v___x_799_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_799_, 0, v___x_798_);
return v___x_799_;
}
}
v___jp_625_:
{
lean_object* v___x_626_; lean_object* v___x_627_; 
v___x_626_ = lean_box(0);
v___x_627_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_627_, 0, v___x_626_);
return v___x_627_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___boxed(lean_object* v_letDecl_800_, lean_object* v_a_801_, lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_, lean_object* v_a_808_){
_start:
{
lean_object* v_res_809_; 
v_res_809_ = l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f(v_letDecl_800_, v_a_801_, v_a_802_, v_a_803_, v_a_804_, v_a_805_, v_a_806_, v_a_807_);
lean_dec(v_a_807_);
lean_dec_ref(v_a_806_);
lean_dec(v_a_805_);
lean_dec_ref(v_a_804_);
lean_dec_ref(v_a_803_);
lean_dec(v_a_802_);
lean_dec_ref(v_a_801_);
return v_res_809_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1(uint8_t v___x_810_, size_t v_sz_811_, size_t v_i_812_, lean_object* v_bs_813_){
_start:
{
lean_object* v___x_814_; 
v___x_814_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1___redArg(v_sz_811_, v_i_812_, v_bs_813_);
return v___x_814_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1___boxed(lean_object* v___x_815_, lean_object* v_sz_816_, lean_object* v_i_817_, lean_object* v_bs_818_){
_start:
{
uint8_t v___x_20250__boxed_819_; size_t v_sz_boxed_820_; size_t v_i_boxed_821_; lean_object* v_res_822_; 
v___x_20250__boxed_819_ = lean_unbox(v___x_815_);
v_sz_boxed_820_ = lean_unbox_usize(v_sz_816_);
lean_dec(v_sz_816_);
v_i_boxed_821_ = lean_unbox_usize(v_i_817_);
lean_dec(v_i_817_);
v_res_822_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1(v___x_20250__boxed_819_, v_sz_boxed_820_, v_i_boxed_821_, v_bs_818_);
return v_res_822_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isReturnOf___redArg(lean_object* v_c_823_, lean_object* v_fvarId_824_, lean_object* v_a_825_){
_start:
{
if (lean_ptr_tag(v_c_823_) == 5)
{
lean_object* v_fvarId_827_; lean_object* v___x_829_; uint8_t v_isShared_830_; uint8_t v_isSharedCheck_849_; 
v_fvarId_827_ = lean_ctor_get(v_c_823_, 0);
v_isSharedCheck_849_ = !lean_is_exclusive(v_c_823_);
if (v_isSharedCheck_849_ == 0)
{
v___x_829_ = v_c_823_;
v_isShared_830_ = v_isSharedCheck_849_;
goto v_resetjp_828_;
}
else
{
lean_inc(v_fvarId_827_);
lean_dec(v_c_823_);
v___x_829_ = lean_box(0);
v_isShared_830_ = v_isSharedCheck_849_;
goto v_resetjp_828_;
}
v_resetjp_828_:
{
uint8_t v___x_831_; lean_object* v___x_832_; lean_object* v_subst_833_; lean_object* v___x_834_; 
v___x_831_ = 0;
v___x_832_ = lean_st_ref_get(v_a_825_);
v_subst_833_ = lean_ctor_get(v___x_832_, 0);
lean_inc_ref(v_subst_833_);
lean_dec(v___x_832_);
v___x_834_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_833_, v_fvarId_827_, v___x_831_);
lean_dec_ref(v_subst_833_);
if (!lean_is_scalar(v___x_834_))
{
lean_object* v_fvarId_835_; lean_object* v___x_837_; uint8_t v_isShared_838_; uint8_t v_isSharedCheck_844_; 
lean_del_object(v___x_829_);
v_fvarId_835_ = lean_ctor_get(v___x_834_, 0);
v_isSharedCheck_844_ = !lean_is_exclusive(v___x_834_);
if (v_isSharedCheck_844_ == 0)
{
v___x_837_ = v___x_834_;
v_isShared_838_ = v_isSharedCheck_844_;
goto v_resetjp_836_;
}
else
{
lean_inc(v_fvarId_835_);
lean_dec(v___x_834_);
v___x_837_ = lean_box(0);
v_isShared_838_ = v_isSharedCheck_844_;
goto v_resetjp_836_;
}
v_resetjp_836_:
{
uint8_t v___x_839_; lean_object* v___x_840_; lean_object* v___x_842_; 
v___x_839_ = l_Lean_instBEqFVarId_beq(v_fvarId_835_, v_fvarId_824_);
lean_dec(v_fvarId_835_);
v___x_840_ = lean_box(v___x_839_);
if (v_isShared_838_ == 0)
{
lean_ctor_set(v___x_837_, 0, v___x_840_);
v___x_842_ = v___x_837_;
goto v_reusejp_841_;
}
else
{
lean_object* v_reuseFailAlloc_843_; 
v_reuseFailAlloc_843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_843_, 0, v___x_840_);
v___x_842_ = v_reuseFailAlloc_843_;
goto v_reusejp_841_;
}
v_reusejp_841_:
{
return v___x_842_;
}
}
}
else
{
lean_object* v___x_845_; lean_object* v___x_847_; 
v___x_845_ = lean_box(v___x_831_);
if (v_isShared_830_ == 0)
{
lean_ctor_set_tag(v___x_829_, 0);
lean_ctor_set(v___x_829_, 0, v___x_845_);
v___x_847_ = v___x_829_;
goto v_reusejp_846_;
}
else
{
lean_object* v_reuseFailAlloc_848_; 
v_reuseFailAlloc_848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_848_, 0, v___x_845_);
v___x_847_ = v_reuseFailAlloc_848_;
goto v_reusejp_846_;
}
v_reusejp_846_:
{
return v___x_847_;
}
}
}
}
else
{
uint8_t v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; 
lean_dec_ref(v_c_823_);
v___x_850_ = 0;
v___x_851_ = lean_box(v___x_850_);
v___x_852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_852_, 0, v___x_851_);
return v___x_852_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isReturnOf___redArg___boxed(lean_object* v_c_853_, lean_object* v_fvarId_854_, lean_object* v_a_855_, lean_object* v_a_856_){
_start:
{
lean_object* v_res_857_; 
v_res_857_ = l_Lean_Compiler_LCNF_Simp_isReturnOf___redArg(v_c_853_, v_fvarId_854_, v_a_855_);
lean_dec(v_a_855_);
lean_dec(v_fvarId_854_);
return v_res_857_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isReturnOf(lean_object* v_c_858_, lean_object* v_fvarId_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_){
_start:
{
lean_object* v___x_868_; 
v___x_868_ = l_Lean_Compiler_LCNF_Simp_isReturnOf___redArg(v_c_858_, v_fvarId_859_, v_a_861_);
return v___x_868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isReturnOf___boxed(lean_object* v_c_869_, lean_object* v_fvarId_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_, lean_object* v_a_875_, lean_object* v_a_876_, lean_object* v_a_877_, lean_object* v_a_878_){
_start:
{
lean_object* v_res_879_; 
v_res_879_ = l_Lean_Compiler_LCNF_Simp_isReturnOf(v_c_869_, v_fvarId_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_, v_a_877_);
lean_dec(v_a_877_);
lean_dec_ref(v_a_876_);
lean_dec(v_a_875_);
lean_dec_ref(v_a_874_);
lean_dec_ref(v_a_873_);
lean_dec(v_a_872_);
lean_dec_ref(v_a_871_);
lean_dec(v_fvarId_870_);
return v_res_879_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_elimVar_x3f___redArg(lean_object* v_value_880_){
_start:
{
if (lean_obj_tag(v_value_880_) == 4)
{
lean_object* v_fvarId_885_; lean_object* v_args_886_; lean_object* v___x_887_; lean_object* v___x_888_; uint8_t v___x_889_; 
v_fvarId_885_ = lean_ctor_get(v_value_880_, 0);
v_args_886_ = lean_ctor_get(v_value_880_, 1);
v___x_887_ = lean_array_get_size(v_args_886_);
v___x_888_ = lean_unsigned_to_nat(0u);
v___x_889_ = lean_nat_dec_eq(v___x_887_, v___x_888_);
if (v___x_889_ == 0)
{
goto v___jp_882_;
}
else
{
lean_object* v___x_890_; lean_object* v___x_891_; 
lean_inc(v_fvarId_885_);
v___x_890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_890_, 0, v_fvarId_885_);
v___x_891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_891_, 0, v___x_890_);
return v___x_891_;
}
}
else
{
goto v___jp_882_;
}
v___jp_882_:
{
lean_object* v___x_883_; lean_object* v___x_884_; 
v___x_883_ = lean_box(0);
v___x_884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_884_, 0, v___x_883_);
return v___x_884_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_elimVar_x3f___redArg___boxed(lean_object* v_value_892_, lean_object* v_a_893_){
_start:
{
lean_object* v_res_894_; 
v_res_894_ = l_Lean_Compiler_LCNF_Simp_elimVar_x3f___redArg(v_value_892_);
lean_dec(v_value_892_);
return v_res_894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_elimVar_x3f(lean_object* v_value_895_, lean_object* v_a_896_, lean_object* v_a_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_){
_start:
{
lean_object* v___x_904_; 
v___x_904_ = l_Lean_Compiler_LCNF_Simp_elimVar_x3f___redArg(v_value_895_);
return v___x_904_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_elimVar_x3f___boxed(lean_object* v_value_905_, lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_, lean_object* v_a_913_){
_start:
{
lean_object* v_res_914_; 
v_res_914_ = l_Lean_Compiler_LCNF_Simp_elimVar_x3f(v_value_905_, v_a_906_, v_a_907_, v_a_908_, v_a_909_, v_a_910_, v_a_911_, v_a_912_);
lean_dec(v_a_912_);
lean_dec_ref(v_a_911_);
lean_dec(v_a_910_);
lean_dec_ref(v_a_909_);
lean_dec_ref(v_a_908_);
lean_dec(v_a_907_);
lean_dec_ref(v_a_906_);
lean_dec(v_value_905_);
return v_res_914_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__0(lean_object* v_a_915_, lean_object* v___x_916_, lean_object* v_fvarId_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_){
_start:
{
lean_object* v_fvarId_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; 
v_fvarId_923_ = lean_ctor_get(v_a_915_, 0);
v___x_924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_924_, 0, v_fvarId_917_);
v___x_925_ = lean_mk_empty_array_with_capacity(v___x_916_);
v___x_926_ = lean_array_push(v___x_925_, v___x_924_);
lean_inc(v_fvarId_923_);
v___x_927_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_927_, 0, v_fvarId_923_);
lean_ctor_set(v___x_927_, 1, v___x_926_);
v___x_928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_928_, 0, v___x_927_);
return v___x_928_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__0___boxed(lean_object* v_a_929_, lean_object* v___x_930_, lean_object* v_fvarId_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_){
_start:
{
lean_object* v_res_937_; 
v_res_937_ = l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__0(v_a_929_, v___x_930_, v_fvarId_931_, v___y_932_, v___y_933_, v___y_934_, v___y_935_);
lean_dec(v___y_935_);
lean_dec_ref(v___y_934_);
lean_dec(v___y_933_);
lean_dec_ref(v___y_932_);
lean_dec(v___x_930_);
lean_dec_ref(v_a_929_);
return v_res_937_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5___redArg(uint8_t v_pu_938_, uint8_t v_t_939_, lean_object* v_args_940_, lean_object* v___y_941_){
_start:
{
lean_object* v___x_943_; lean_object* v_subst_944_; lean_object* v___x_945_; lean_object* v___x_946_; 
v___x_943_ = lean_st_ref_get(v___y_941_);
v_subst_944_ = lean_ctor_get(v___x_943_, 0);
lean_inc_ref(v_subst_944_);
lean_dec(v___x_943_);
v___x_945_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_938_, v_subst_944_, v_args_940_, v_t_939_);
lean_dec_ref(v_subst_944_);
v___x_946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_946_, 0, v___x_945_);
return v___x_946_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5___redArg___boxed(lean_object* v_pu_947_, lean_object* v_t_948_, lean_object* v_args_949_, lean_object* v___y_950_, lean_object* v___y_951_){
_start:
{
uint8_t v_pu_boxed_952_; uint8_t v_t_boxed_953_; lean_object* v_res_954_; 
v_pu_boxed_952_ = lean_unbox(v_pu_947_);
v_t_boxed_953_ = lean_unbox(v_t_948_);
v_res_954_ = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5___redArg(v_pu_boxed_952_, v_t_boxed_953_, v_args_949_, v___y_950_);
lean_dec(v___y_950_);
return v_res_954_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6___redArg(lean_object* v_as_955_, size_t v_i_956_, size_t v_stop_957_, lean_object* v_b_958_, lean_object* v___y_959_){
_start:
{
uint8_t v___x_961_; 
v___x_961_ = lean_usize_dec_eq(v_i_956_, v_stop_957_);
if (v___x_961_ == 0)
{
lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_962_ = lean_array_uget_borrowed(v_as_955_, v_i_956_);
lean_inc(v___x_962_);
v___x_963_ = l_Lean_Compiler_LCNF_Simp_markUsedArg___redArg(v___x_962_, v___y_959_);
if (lean_ptr_tag(v___x_963_) == 0)
{
lean_object* v_a_964_; size_t v___x_965_; size_t v___x_966_; 
v_a_964_ = lean_ctor_get(v___x_963_, 0);
lean_inc(v_a_964_);
lean_dec_ref_known(v___x_963_, 1);
v___x_965_ = ((size_t)1ULL);
v___x_966_ = lean_usize_add(v_i_956_, v___x_965_);
v_i_956_ = v___x_966_;
v_b_958_ = v_a_964_;
goto _start;
}
else
{
return v___x_963_;
}
}
else
{
lean_object* v___x_968_; 
v___x_968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_968_, 0, v_b_958_);
return v___x_968_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6___redArg___boxed(lean_object* v_as_969_, lean_object* v_i_970_, lean_object* v_stop_971_, lean_object* v_b_972_, lean_object* v___y_973_, lean_object* v___y_974_){
_start:
{
size_t v_i_boxed_975_; size_t v_stop_boxed_976_; lean_object* v_res_977_; 
v_i_boxed_975_ = lean_unbox_usize(v_i_970_);
lean_dec(v_i_970_);
v_stop_boxed_976_ = lean_unbox_usize(v_stop_971_);
lean_dec(v_stop_971_);
v_res_977_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6___redArg(v_as_969_, v_i_boxed_975_, v_stop_boxed_976_, v_b_972_, v___y_973_);
lean_dec(v___y_973_);
lean_dec_ref(v_as_969_);
return v_res_977_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__11(lean_object* v_as_978_, size_t v_i_979_, size_t v_stop_980_){
_start:
{
uint8_t v___x_981_; 
v___x_981_ = lean_usize_dec_eq(v_i_979_, v_stop_980_);
if (v___x_981_ == 0)
{
uint8_t v___x_982_; lean_object* v___y_984_; lean_object* v___x_988_; 
v___x_982_ = 1;
v___x_988_ = lean_array_uget_borrowed(v_as_978_, v_i_979_);
switch(lean_obj_tag(v___x_988_))
{
case 0:
{
lean_object* v_code_989_; 
v_code_989_ = lean_ctor_get(v___x_988_, 2);
v___y_984_ = v_code_989_;
goto v___jp_983_;
}
case 1:
{
lean_object* v_code_990_; 
v_code_990_ = lean_ctor_get(v___x_988_, 1);
v___y_984_ = v_code_990_;
goto v___jp_983_;
}
case 2:
{
lean_object* v_code_991_; 
v_code_991_ = lean_ctor_get(v___x_988_, 0);
v___y_984_ = v_code_991_;
goto v___jp_983_;
}
default: LEAN_UNREACHABLE();
}
v___jp_983_:
{
if (lean_ptr_tag(v___y_984_) == 6)
{
size_t v___x_985_; size_t v___x_986_; 
v___x_985_ = ((size_t)1ULL);
v___x_986_ = lean_usize_add(v_i_979_, v___x_985_);
v_i_979_ = v___x_986_;
goto _start;
}
else
{
return v___x_982_;
}
}
}
else
{
uint8_t v___x_992_; 
v___x_992_ = 0;
return v___x_992_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__11___boxed(lean_object* v_as_993_, lean_object* v_i_994_, lean_object* v_stop_995_){
_start:
{
size_t v_i_boxed_996_; size_t v_stop_boxed_997_; uint8_t v_res_998_; lean_object* v_r_999_; 
v_i_boxed_996_ = lean_unbox_usize(v_i_994_);
lean_dec(v_i_994_);
v_stop_boxed_997_ = lean_unbox_usize(v_stop_995_);
lean_dec(v_stop_995_);
v_res_998_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__11(v_as_993_, v_i_boxed_996_, v_stop_boxed_997_);
lean_dec_ref(v_as_993_);
v_r_999_ = lean_box(v_res_998_);
return v_r_999_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18___redArg(uint8_t v_pu_1000_, uint8_t v_t_1001_, lean_object* v_i_1002_, lean_object* v_as_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_){
_start:
{
lean_object* v___x_1007_; uint8_t v___x_1008_; 
v___x_1007_ = lean_array_get_size(v_as_1003_);
v___x_1008_ = lean_nat_dec_lt(v_i_1002_, v___x_1007_);
if (v___x_1008_ == 0)
{
lean_object* v___x_1009_; 
lean_dec(v_i_1002_);
v___x_1009_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1009_, 0, v_as_1003_);
return v___x_1009_;
}
else
{
lean_object* v_a_1010_; lean_object* v_type_1011_; lean_object* v___x_1012_; lean_object* v_subst_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; 
v_a_1010_ = lean_array_fget_borrowed(v_as_1003_, v_i_1002_);
v_type_1011_ = lean_ctor_get(v_a_1010_, 2);
v___x_1012_ = lean_st_ref_get(v___y_1004_);
v_subst_1013_ = lean_ctor_get(v___x_1012_, 0);
lean_inc_ref(v_subst_1013_);
lean_dec(v___x_1012_);
lean_inc_ref(v_type_1011_);
v___x_1014_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1000_, v_subst_1013_, v_t_1001_, v_type_1011_);
lean_dec_ref(v_subst_1013_);
lean_inc(v_a_1010_);
v___x_1015_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(v_pu_1000_, v_a_1010_, v___x_1014_, v___y_1005_);
if (lean_ptr_tag(v___x_1015_) == 0)
{
lean_object* v_a_1016_; size_t v___x_1017_; size_t v___x_1018_; uint8_t v___x_1019_; 
v_a_1016_ = lean_ctor_get(v___x_1015_, 0);
lean_inc(v_a_1016_);
lean_dec_ref_known(v___x_1015_, 1);
v___x_1017_ = lean_ptr_addr(v_a_1010_);
v___x_1018_ = lean_ptr_addr(v_a_1016_);
v___x_1019_ = lean_usize_dec_eq(v___x_1017_, v___x_1018_);
if (v___x_1019_ == 0)
{
lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; 
v___x_1020_ = lean_unsigned_to_nat(1u);
v___x_1021_ = lean_nat_add(v_i_1002_, v___x_1020_);
v___x_1022_ = lean_array_fset(v_as_1003_, v_i_1002_, v_a_1016_);
lean_dec(v_i_1002_);
v_i_1002_ = v___x_1021_;
v_as_1003_ = v___x_1022_;
goto _start;
}
else
{
lean_object* v___x_1024_; lean_object* v___x_1025_; 
lean_dec(v_a_1016_);
v___x_1024_ = lean_unsigned_to_nat(1u);
v___x_1025_ = lean_nat_add(v_i_1002_, v___x_1024_);
lean_dec(v_i_1002_);
v_i_1002_ = v___x_1025_;
goto _start;
}
}
else
{
lean_object* v_a_1027_; lean_object* v___x_1029_; uint8_t v_isShared_1030_; uint8_t v_isSharedCheck_1034_; 
lean_dec_ref(v_as_1003_);
lean_dec(v_i_1002_);
v_a_1027_ = lean_ctor_get(v___x_1015_, 0);
v_isSharedCheck_1034_ = !lean_is_exclusive(v___x_1015_);
if (v_isSharedCheck_1034_ == 0)
{
v___x_1029_ = v___x_1015_;
v_isShared_1030_ = v_isSharedCheck_1034_;
goto v_resetjp_1028_;
}
else
{
lean_inc(v_a_1027_);
lean_dec(v___x_1015_);
v___x_1029_ = lean_box(0);
v_isShared_1030_ = v_isSharedCheck_1034_;
goto v_resetjp_1028_;
}
v_resetjp_1028_:
{
lean_object* v___x_1032_; 
if (v_isShared_1030_ == 0)
{
v___x_1032_ = v___x_1029_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v_a_1027_);
v___x_1032_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
return v___x_1032_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18___redArg___boxed(lean_object* v_pu_1035_, lean_object* v_t_1036_, lean_object* v_i_1037_, lean_object* v_as_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_){
_start:
{
uint8_t v_pu_boxed_1042_; uint8_t v_t_boxed_1043_; lean_object* v_res_1044_; 
v_pu_boxed_1042_ = lean_unbox(v_pu_1035_);
v_t_boxed_1043_ = lean_unbox(v_t_1036_);
v_res_1044_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18___redArg(v_pu_boxed_1042_, v_t_boxed_1043_, v_i_1037_, v_as_1038_, v___y_1039_, v___y_1040_);
lean_dec(v___y_1040_);
lean_dec(v___y_1039_);
return v_res_1044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17(uint8_t v_pu_1045_, uint8_t v_t_1046_, lean_object* v_ps_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_){
_start:
{
lean_object* v___x_1056_; lean_object* v___x_1057_; 
v___x_1056_ = lean_unsigned_to_nat(0u);
v___x_1057_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18___redArg(v_pu_1045_, v_t_1046_, v___x_1056_, v_ps_1047_, v___y_1049_, v___y_1052_);
return v___x_1057_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17___boxed(lean_object* v_pu_1058_, lean_object* v_t_1059_, lean_object* v_ps_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_){
_start:
{
uint8_t v_pu_boxed_1069_; uint8_t v_t_boxed_1070_; lean_object* v_res_1071_; 
v_pu_boxed_1069_ = lean_unbox(v_pu_1058_);
v_t_boxed_1070_ = lean_unbox(v_t_1059_);
v_res_1071_ = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17(v_pu_boxed_1069_, v_t_boxed_1070_, v_ps_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_);
lean_dec(v___y_1067_);
lean_dec_ref(v___y_1066_);
lean_dec(v___y_1065_);
lean_dec_ref(v___y_1064_);
lean_dec_ref(v___y_1063_);
lean_dec(v___y_1062_);
lean_dec_ref(v___y_1061_);
return v_res_1071_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4___redArg(uint8_t v_pu_1072_, uint8_t v_t_1073_, lean_object* v_decl_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_){
_start:
{
lean_object* v_type_1078_; lean_object* v_value_1079_; lean_object* v___x_1080_; lean_object* v_subst_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v_subst_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; 
v_type_1078_ = lean_ctor_get(v_decl_1074_, 2);
v_value_1079_ = lean_ctor_get(v_decl_1074_, 3);
v___x_1080_ = lean_st_ref_get(v___y_1075_);
v_subst_1081_ = lean_ctor_get(v___x_1080_, 0);
lean_inc_ref(v_subst_1081_);
lean_dec(v___x_1080_);
lean_inc_ref(v_type_1078_);
v___x_1082_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1072_, v_subst_1081_, v_t_1073_, v_type_1078_);
lean_dec_ref(v_subst_1081_);
v___x_1083_ = lean_st_ref_get(v___y_1075_);
v_subst_1084_ = lean_ctor_get(v___x_1083_, 0);
lean_inc_ref(v_subst_1084_);
lean_dec(v___x_1083_);
lean_inc(v_value_1079_);
v___x_1085_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(v_pu_1072_, v_subst_1084_, v_value_1079_, v_t_1073_);
lean_dec_ref(v_subst_1084_);
v___x_1086_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v_pu_1072_, v_decl_1074_, v___x_1082_, v___x_1085_, v___y_1076_);
return v___x_1086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4___redArg___boxed(lean_object* v_pu_1087_, lean_object* v_t_1088_, lean_object* v_decl_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_){
_start:
{
uint8_t v_pu_boxed_1093_; uint8_t v_t_boxed_1094_; lean_object* v_res_1095_; 
v_pu_boxed_1093_ = lean_unbox(v_pu_1087_);
v_t_boxed_1094_ = lean_unbox(v_t_1088_);
v_res_1095_ = l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4___redArg(v_pu_boxed_1093_, v_t_boxed_1094_, v_decl_1089_, v___y_1090_, v___y_1091_);
lean_dec(v___y_1091_);
lean_dec(v___y_1090_);
return v_res_1095_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__2(lean_object* v___y_1096_, lean_object* v___f_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v_fvarId_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_){
_start:
{
lean_object* v___x_1106_; 
lean_inc(v_fvarId_1100_);
v___x_1106_ = l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(v_fvarId_1100_, v___y_1096_);
if (lean_ptr_tag(v___x_1106_) == 0)
{
lean_object* v___x_1107_; 
lean_dec_ref_known(v___x_1106_, 1);
lean_inc(v___y_1104_);
lean_inc_ref(v___y_1103_);
lean_inc(v___y_1102_);
lean_inc_ref(v___y_1101_);
lean_inc_ref(v___y_1099_);
lean_inc(v___y_1096_);
lean_inc_ref(v___y_1098_);
v___x_1107_ = lean_apply_9(v___f_1097_, v_fvarId_1100_, v___y_1098_, v___y_1096_, v___y_1099_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_, lean_box(0));
return v___x_1107_;
}
else
{
lean_object* v_a_1108_; lean_object* v___x_1110_; uint8_t v_isShared_1111_; uint8_t v_isSharedCheck_1115_; 
lean_dec(v_fvarId_1100_);
lean_dec_ref(v___f_1097_);
v_a_1108_ = lean_ctor_get(v___x_1106_, 0);
v_isSharedCheck_1115_ = !lean_is_exclusive(v___x_1106_);
if (v_isSharedCheck_1115_ == 0)
{
v___x_1110_ = v___x_1106_;
v_isShared_1111_ = v_isSharedCheck_1115_;
goto v_resetjp_1109_;
}
else
{
lean_inc(v_a_1108_);
lean_dec(v___x_1106_);
v___x_1110_ = lean_box(0);
v_isShared_1111_ = v_isSharedCheck_1115_;
goto v_resetjp_1109_;
}
v_resetjp_1109_:
{
lean_object* v___x_1113_; 
if (v_isShared_1111_ == 0)
{
v___x_1113_ = v___x_1110_;
goto v_reusejp_1112_;
}
else
{
lean_object* v_reuseFailAlloc_1114_; 
v_reuseFailAlloc_1114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1114_, 0, v_a_1108_);
v___x_1113_ = v_reuseFailAlloc_1114_;
goto v_reusejp_1112_;
}
v_reusejp_1112_:
{
return v___x_1113_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__2___boxed(lean_object* v___y_1116_, lean_object* v___f_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v_fvarId_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_){
_start:
{
lean_object* v_res_1126_; 
v_res_1126_ = l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__2(v___y_1116_, v___f_1117_, v___y_1118_, v___y_1119_, v_fvarId_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_);
lean_dec(v___y_1124_);
lean_dec_ref(v___y_1123_);
lean_dec(v___y_1122_);
lean_dec_ref(v___y_1121_);
lean_dec_ref(v___y_1119_);
lean_dec_ref(v___y_1118_);
lean_dec(v___y_1116_);
return v_res_1126_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8_spec__19___redArg(lean_object* v_x_1127_, lean_object* v_x_1128_, lean_object* v_x_1129_, lean_object* v_x_1130_){
_start:
{
lean_object* v_ks_1131_; lean_object* v_vs_1132_; lean_object* v___x_1134_; uint8_t v_isShared_1135_; uint8_t v_isSharedCheck_1156_; 
v_ks_1131_ = lean_ctor_get(v_x_1127_, 0);
v_vs_1132_ = lean_ctor_get(v_x_1127_, 1);
v_isSharedCheck_1156_ = !lean_is_exclusive(v_x_1127_);
if (v_isSharedCheck_1156_ == 0)
{
v___x_1134_ = v_x_1127_;
v_isShared_1135_ = v_isSharedCheck_1156_;
goto v_resetjp_1133_;
}
else
{
lean_inc(v_vs_1132_);
lean_inc(v_ks_1131_);
lean_dec(v_x_1127_);
v___x_1134_ = lean_box(0);
v_isShared_1135_ = v_isSharedCheck_1156_;
goto v_resetjp_1133_;
}
v_resetjp_1133_:
{
lean_object* v___x_1136_; uint8_t v___x_1137_; 
v___x_1136_ = lean_array_get_size(v_ks_1131_);
v___x_1137_ = lean_nat_dec_lt(v_x_1128_, v___x_1136_);
if (v___x_1137_ == 0)
{
lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1141_; 
lean_dec(v_x_1128_);
v___x_1138_ = lean_array_push(v_ks_1131_, v_x_1129_);
v___x_1139_ = lean_array_push(v_vs_1132_, v_x_1130_);
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 1, v___x_1139_);
lean_ctor_set(v___x_1134_, 0, v___x_1138_);
v___x_1141_ = v___x_1134_;
goto v_reusejp_1140_;
}
else
{
lean_object* v_reuseFailAlloc_1142_; 
v_reuseFailAlloc_1142_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1142_, 0, v___x_1138_);
lean_ctor_set(v_reuseFailAlloc_1142_, 1, v___x_1139_);
v___x_1141_ = v_reuseFailAlloc_1142_;
goto v_reusejp_1140_;
}
v_reusejp_1140_:
{
return v___x_1141_;
}
}
else
{
lean_object* v_k_x27_1143_; uint8_t v___x_1144_; 
v_k_x27_1143_ = lean_array_fget_borrowed(v_ks_1131_, v_x_1128_);
v___x_1144_ = lean_name_eq(v_x_1129_, v_k_x27_1143_);
if (v___x_1144_ == 0)
{
lean_object* v___x_1146_; 
if (v_isShared_1135_ == 0)
{
v___x_1146_ = v___x_1134_;
goto v_reusejp_1145_;
}
else
{
lean_object* v_reuseFailAlloc_1150_; 
v_reuseFailAlloc_1150_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1150_, 0, v_ks_1131_);
lean_ctor_set(v_reuseFailAlloc_1150_, 1, v_vs_1132_);
v___x_1146_ = v_reuseFailAlloc_1150_;
goto v_reusejp_1145_;
}
v_reusejp_1145_:
{
lean_object* v___x_1147_; lean_object* v___x_1148_; 
v___x_1147_ = lean_unsigned_to_nat(1u);
v___x_1148_ = lean_nat_add(v_x_1128_, v___x_1147_);
lean_dec(v_x_1128_);
v_x_1127_ = v___x_1146_;
v_x_1128_ = v___x_1148_;
goto _start;
}
}
else
{
lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1154_; 
v___x_1151_ = lean_array_fset(v_ks_1131_, v_x_1128_, v_x_1129_);
v___x_1152_ = lean_array_fset(v_vs_1132_, v_x_1128_, v_x_1130_);
lean_dec(v_x_1128_);
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 1, v___x_1152_);
lean_ctor_set(v___x_1134_, 0, v___x_1151_);
v___x_1154_ = v___x_1134_;
goto v_reusejp_1153_;
}
else
{
lean_object* v_reuseFailAlloc_1155_; 
v_reuseFailAlloc_1155_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1155_, 0, v___x_1151_);
lean_ctor_set(v_reuseFailAlloc_1155_, 1, v___x_1152_);
v___x_1154_ = v_reuseFailAlloc_1155_;
goto v_reusejp_1153_;
}
v_reusejp_1153_:
{
return v___x_1154_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8___redArg(lean_object* v_n_1157_, lean_object* v_k_1158_, lean_object* v_v_1159_){
_start:
{
lean_object* v___x_1160_; lean_object* v___x_1161_; 
v___x_1160_ = lean_unsigned_to_nat(0u);
v___x_1161_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8_spec__19___redArg(v_n_1157_, v___x_1160_, v_k_1158_, v_v_1159_);
return v___x_1161_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_1162_; 
v___x_1162_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg(lean_object* v_x_1163_, size_t v_x_1164_, size_t v_x_1165_, lean_object* v_x_1166_, lean_object* v_x_1167_){
_start:
{
if (lean_ptr_tag(v_x_1163_) == 0)
{
lean_object* v_es_1168_; size_t v___x_1169_; size_t v___x_1170_; lean_object* v_j_1171_; lean_object* v___x_1172_; uint8_t v___x_1173_; 
v_es_1168_ = lean_ctor_get(v_x_1163_, 0);
v___x_1169_ = ((size_t)31ULL);
v___x_1170_ = lean_usize_land(v_x_1164_, v___x_1169_);
v_j_1171_ = lean_usize_to_nat(v___x_1170_);
v___x_1172_ = lean_array_get_size(v_es_1168_);
v___x_1173_ = lean_nat_dec_lt(v_j_1171_, v___x_1172_);
if (v___x_1173_ == 0)
{
lean_dec(v_j_1171_);
lean_dec(v_x_1167_);
lean_dec(v_x_1166_);
return v_x_1163_;
}
else
{
lean_object* v___x_1175_; uint8_t v_isShared_1176_; uint8_t v_isSharedCheck_1213_; 
lean_inc_ref(v_es_1168_);
v_isSharedCheck_1213_ = !lean_is_exclusive(v_x_1163_);
if (v_isSharedCheck_1213_ == 0)
{
lean_object* v_unused_1214_; 
v_unused_1214_ = lean_ctor_get(v_x_1163_, 0);
lean_dec(v_unused_1214_);
v___x_1175_ = v_x_1163_;
v_isShared_1176_ = v_isSharedCheck_1213_;
goto v_resetjp_1174_;
}
else
{
lean_dec(v_x_1163_);
v___x_1175_ = lean_box(0);
v_isShared_1176_ = v_isSharedCheck_1213_;
goto v_resetjp_1174_;
}
v_resetjp_1174_:
{
lean_object* v_xs_1177_; lean_object* v_v_1178_; lean_object* v___x_1179_; lean_object* v_xs_x27_1180_; lean_object* v___y_1182_; 
v_xs_1177_ = lean_ensure_exclusive_array(v_es_1168_);
v_v_1178_ = lean_array_fget_borrowed(v_xs_1177_, v_j_1171_);
v___x_1179_ = lean_box(0);
v_xs_x27_1180_ = lean_array_fset_exclusive_no_dec(v_xs_1177_, v_j_1171_, v___x_1179_);
switch(lean_obj_tag(v_v_1178_))
{
case 0:
{
lean_object* v_key_1187_; lean_object* v_val_1188_; lean_object* v___x_1190_; uint8_t v_isShared_1191_; uint8_t v_isSharedCheck_1198_; 
v_key_1187_ = lean_ctor_get(v_v_1178_, 0);
v_val_1188_ = lean_ctor_get(v_v_1178_, 1);
v_isSharedCheck_1198_ = !lean_is_exclusive(v_v_1178_);
if (v_isSharedCheck_1198_ == 0)
{
v___x_1190_ = v_v_1178_;
v_isShared_1191_ = v_isSharedCheck_1198_;
goto v_resetjp_1189_;
}
else
{
lean_inc(v_val_1188_);
lean_inc(v_key_1187_);
lean_dec(v_v_1178_);
v___x_1190_ = lean_box(0);
v_isShared_1191_ = v_isSharedCheck_1198_;
goto v_resetjp_1189_;
}
v_resetjp_1189_:
{
uint8_t v___x_1192_; 
v___x_1192_ = lean_name_eq(v_x_1166_, v_key_1187_);
if (v___x_1192_ == 0)
{
lean_object* v___x_1193_; lean_object* v___x_1194_; 
lean_del_object(v___x_1190_);
v___x_1193_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1187_, v_val_1188_, v_x_1166_, v_x_1167_);
v___x_1194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1194_, 0, v___x_1193_);
v___y_1182_ = v___x_1194_;
goto v___jp_1181_;
}
else
{
lean_object* v___x_1196_; 
lean_dec(v_val_1188_);
lean_dec(v_key_1187_);
if (v_isShared_1191_ == 0)
{
lean_ctor_set(v___x_1190_, 1, v_x_1167_);
lean_ctor_set(v___x_1190_, 0, v_x_1166_);
v___x_1196_ = v___x_1190_;
goto v_reusejp_1195_;
}
else
{
lean_object* v_reuseFailAlloc_1197_; 
v_reuseFailAlloc_1197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1197_, 0, v_x_1166_);
lean_ctor_set(v_reuseFailAlloc_1197_, 1, v_x_1167_);
v___x_1196_ = v_reuseFailAlloc_1197_;
goto v_reusejp_1195_;
}
v_reusejp_1195_:
{
v___y_1182_ = v___x_1196_;
goto v___jp_1181_;
}
}
}
}
case 1:
{
lean_object* v_node_1199_; lean_object* v___x_1201_; uint8_t v_isShared_1202_; uint8_t v_isSharedCheck_1211_; 
v_node_1199_ = lean_ctor_get(v_v_1178_, 0);
v_isSharedCheck_1211_ = !lean_is_exclusive(v_v_1178_);
if (v_isSharedCheck_1211_ == 0)
{
v___x_1201_ = v_v_1178_;
v_isShared_1202_ = v_isSharedCheck_1211_;
goto v_resetjp_1200_;
}
else
{
lean_inc(v_node_1199_);
lean_dec(v_v_1178_);
v___x_1201_ = lean_box(0);
v_isShared_1202_ = v_isSharedCheck_1211_;
goto v_resetjp_1200_;
}
v_resetjp_1200_:
{
size_t v___x_1203_; size_t v___x_1204_; size_t v___x_1205_; size_t v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1209_; 
v___x_1203_ = ((size_t)5ULL);
v___x_1204_ = lean_usize_shift_right(v_x_1164_, v___x_1203_);
v___x_1205_ = ((size_t)1ULL);
v___x_1206_ = lean_usize_add(v_x_1165_, v___x_1205_);
v___x_1207_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg(v_node_1199_, v___x_1204_, v___x_1206_, v_x_1166_, v_x_1167_);
if (v_isShared_1202_ == 0)
{
lean_ctor_set(v___x_1201_, 0, v___x_1207_);
v___x_1209_ = v___x_1201_;
goto v_reusejp_1208_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v___x_1207_);
v___x_1209_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1208_;
}
v_reusejp_1208_:
{
v___y_1182_ = v___x_1209_;
goto v___jp_1181_;
}
}
}
case 2:
{
lean_object* v___x_1212_; 
v___x_1212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1212_, 0, v_x_1166_);
lean_ctor_set(v___x_1212_, 1, v_x_1167_);
v___y_1182_ = v___x_1212_;
goto v___jp_1181_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1181_:
{
lean_object* v___x_1183_; lean_object* v___x_1185_; 
v___x_1183_ = lean_array_fset(v_xs_x27_1180_, v_j_1171_, v___y_1182_);
lean_dec(v_j_1171_);
if (v_isShared_1176_ == 0)
{
lean_ctor_set(v___x_1175_, 0, v___x_1183_);
v___x_1185_ = v___x_1175_;
goto v_reusejp_1184_;
}
else
{
lean_object* v_reuseFailAlloc_1186_; 
v_reuseFailAlloc_1186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1186_, 0, v___x_1183_);
v___x_1185_ = v_reuseFailAlloc_1186_;
goto v_reusejp_1184_;
}
v_reusejp_1184_:
{
return v___x_1185_;
}
}
}
}
}
else
{
lean_object* v_ks_1215_; lean_object* v_vs_1216_; lean_object* v___x_1218_; uint8_t v_isShared_1219_; uint8_t v_isSharedCheck_1234_; 
v_ks_1215_ = lean_ctor_get(v_x_1163_, 0);
v_vs_1216_ = lean_ctor_get(v_x_1163_, 1);
v_isSharedCheck_1234_ = !lean_is_exclusive(v_x_1163_);
if (v_isSharedCheck_1234_ == 0)
{
v___x_1218_ = v_x_1163_;
v_isShared_1219_ = v_isSharedCheck_1234_;
goto v_resetjp_1217_;
}
else
{
lean_inc(v_vs_1216_);
lean_inc(v_ks_1215_);
lean_dec(v_x_1163_);
v___x_1218_ = lean_box(0);
v_isShared_1219_ = v_isSharedCheck_1234_;
goto v_resetjp_1217_;
}
v_resetjp_1217_:
{
lean_object* v___x_1221_; 
if (v_isShared_1219_ == 0)
{
v___x_1221_ = v___x_1218_;
goto v_reusejp_1220_;
}
else
{
lean_object* v_reuseFailAlloc_1233_; 
v_reuseFailAlloc_1233_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1233_, 0, v_ks_1215_);
lean_ctor_set(v_reuseFailAlloc_1233_, 1, v_vs_1216_);
v___x_1221_ = v_reuseFailAlloc_1233_;
goto v_reusejp_1220_;
}
v_reusejp_1220_:
{
lean_object* v_newNode_1222_; size_t v___x_1223_; uint8_t v___x_1224_; 
v_newNode_1222_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8___redArg(v___x_1221_, v_x_1166_, v_x_1167_);
v___x_1223_ = ((size_t)7ULL);
v___x_1224_ = lean_usize_dec_le(v___x_1223_, v_x_1165_);
if (v___x_1224_ == 0)
{
lean_object* v___x_1225_; lean_object* v___x_1226_; uint8_t v___x_1227_; 
v___x_1225_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1222_);
v___x_1226_ = lean_unsigned_to_nat(4u);
v___x_1227_ = lean_nat_dec_lt(v___x_1225_, v___x_1226_);
lean_dec(v___x_1225_);
if (v___x_1227_ == 0)
{
lean_object* v_ks_1228_; lean_object* v_vs_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; 
v_ks_1228_ = lean_ctor_get(v_newNode_1222_, 0);
lean_inc_ref(v_ks_1228_);
v_vs_1229_ = lean_ctor_get(v_newNode_1222_, 1);
lean_inc_ref(v_vs_1229_);
lean_dec_ref(v_newNode_1222_);
v___x_1230_ = lean_unsigned_to_nat(0u);
v___x_1231_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg___closed__0);
v___x_1232_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9___redArg(v_x_1165_, v_ks_1228_, v_vs_1229_, v___x_1230_, v___x_1231_);
lean_dec_ref(v_vs_1229_);
lean_dec_ref(v_ks_1228_);
return v___x_1232_;
}
else
{
return v_newNode_1222_;
}
}
else
{
return v_newNode_1222_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9___redArg(size_t v_depth_1235_, lean_object* v_keys_1236_, lean_object* v_vals_1237_, lean_object* v_i_1238_, lean_object* v_entries_1239_){
_start:
{
lean_object* v___x_1240_; uint8_t v___x_1241_; 
v___x_1240_ = lean_array_get_size(v_keys_1236_);
v___x_1241_ = lean_nat_dec_lt(v_i_1238_, v___x_1240_);
if (v___x_1241_ == 0)
{
lean_dec(v_i_1238_);
return v_entries_1239_;
}
else
{
lean_object* v_k_1242_; lean_object* v_v_1243_; uint64_t v___y_1245_; 
v_k_1242_ = lean_array_fget_borrowed(v_keys_1236_, v_i_1238_);
v_v_1243_ = lean_array_fget_borrowed(v_vals_1237_, v_i_1238_);
if (lean_obj_tag(v_k_1242_) == 0)
{
uint64_t v___x_1256_; 
v___x_1256_ = 1723ULL;
v___y_1245_ = v___x_1256_;
goto v___jp_1244_;
}
else
{
uint64_t v_hash_1257_; 
v_hash_1257_ = lean_ctor_get_uint64(v_k_1242_, sizeof(void*)*2);
v___y_1245_ = v_hash_1257_;
goto v___jp_1244_;
}
v___jp_1244_:
{
size_t v_h_1246_; size_t v___x_1247_; lean_object* v___x_1248_; size_t v___x_1249_; size_t v___x_1250_; size_t v___x_1251_; size_t v_h_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; 
v_h_1246_ = lean_uint64_to_usize(v___y_1245_);
v___x_1247_ = ((size_t)5ULL);
v___x_1248_ = lean_unsigned_to_nat(1u);
v___x_1249_ = ((size_t)1ULL);
v___x_1250_ = lean_usize_sub(v_depth_1235_, v___x_1249_);
v___x_1251_ = lean_usize_mul(v___x_1247_, v___x_1250_);
v_h_1252_ = lean_usize_shift_right(v_h_1246_, v___x_1251_);
v___x_1253_ = lean_nat_add(v_i_1238_, v___x_1248_);
lean_dec(v_i_1238_);
lean_inc(v_v_1243_);
lean_inc(v_k_1242_);
v___x_1254_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg(v_entries_1239_, v_h_1252_, v_depth_1235_, v_k_1242_, v_v_1243_);
v_i_1238_ = v___x_1253_;
v_entries_1239_ = v___x_1254_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9___redArg___boxed(lean_object* v_depth_1258_, lean_object* v_keys_1259_, lean_object* v_vals_1260_, lean_object* v_i_1261_, lean_object* v_entries_1262_){
_start:
{
size_t v_depth_boxed_1263_; lean_object* v_res_1264_; 
v_depth_boxed_1263_ = lean_unbox_usize(v_depth_1258_);
lean_dec(v_depth_1258_);
v_res_1264_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9___redArg(v_depth_boxed_1263_, v_keys_1259_, v_vals_1260_, v_i_1261_, v_entries_1262_);
lean_dec_ref(v_vals_1260_);
lean_dec_ref(v_keys_1259_);
return v_res_1264_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg___boxed(lean_object* v_x_1265_, lean_object* v_x_1266_, lean_object* v_x_1267_, lean_object* v_x_1268_, lean_object* v_x_1269_){
_start:
{
size_t v_x_38597__boxed_1270_; size_t v_x_38598__boxed_1271_; lean_object* v_res_1272_; 
v_x_38597__boxed_1270_ = lean_unbox_usize(v_x_1266_);
lean_dec(v_x_1266_);
v_x_38598__boxed_1271_ = lean_unbox_usize(v_x_1267_);
lean_dec(v_x_1267_);
v_res_1272_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg(v_x_1265_, v_x_38597__boxed_1270_, v_x_38598__boxed_1271_, v_x_1268_, v_x_1269_);
return v_res_1272_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1___redArg(lean_object* v_x_1273_, lean_object* v_x_1274_, lean_object* v_x_1275_){
_start:
{
uint64_t v___y_1277_; 
if (lean_obj_tag(v_x_1274_) == 0)
{
uint64_t v___x_1281_; 
v___x_1281_ = 1723ULL;
v___y_1277_ = v___x_1281_;
goto v___jp_1276_;
}
else
{
uint64_t v_hash_1282_; 
v_hash_1282_ = lean_ctor_get_uint64(v_x_1274_, sizeof(void*)*2);
v___y_1277_ = v_hash_1282_;
goto v___jp_1276_;
}
v___jp_1276_:
{
size_t v___x_1278_; size_t v___x_1279_; lean_object* v___x_1280_; 
v___x_1278_ = lean_uint64_to_usize(v___y_1277_);
v___x_1279_ = ((size_t)1ULL);
v___x_1280_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg(v_x_1273_, v___x_1278_, v___x_1279_, v_x_1274_, v_x_1275_);
return v___x_1280_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__0___redArg(lean_object* v_a_1283_, lean_object* v_b_1284_){
_start:
{
lean_object* v_array_1285_; lean_object* v_start_1286_; lean_object* v_stop_1287_; lean_object* v___x_1289_; uint8_t v_isShared_1290_; uint8_t v_isSharedCheck_1300_; 
v_array_1285_ = lean_ctor_get(v_a_1283_, 0);
v_start_1286_ = lean_ctor_get(v_a_1283_, 1);
v_stop_1287_ = lean_ctor_get(v_a_1283_, 2);
v_isSharedCheck_1300_ = !lean_is_exclusive(v_a_1283_);
if (v_isSharedCheck_1300_ == 0)
{
v___x_1289_ = v_a_1283_;
v_isShared_1290_ = v_isSharedCheck_1300_;
goto v_resetjp_1288_;
}
else
{
lean_inc(v_stop_1287_);
lean_inc(v_start_1286_);
lean_inc(v_array_1285_);
lean_dec(v_a_1283_);
v___x_1289_ = lean_box(0);
v_isShared_1290_ = v_isSharedCheck_1300_;
goto v_resetjp_1288_;
}
v_resetjp_1288_:
{
uint8_t v___x_1291_; 
v___x_1291_ = lean_nat_dec_lt(v_start_1286_, v_stop_1287_);
if (v___x_1291_ == 0)
{
lean_del_object(v___x_1289_);
lean_dec(v_stop_1287_);
lean_dec(v_start_1286_);
lean_dec_ref(v_array_1285_);
return v_b_1284_;
}
else
{
lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1295_; 
v___x_1292_ = lean_unsigned_to_nat(1u);
v___x_1293_ = lean_nat_add(v_start_1286_, v___x_1292_);
lean_inc_ref(v_array_1285_);
if (v_isShared_1290_ == 0)
{
lean_ctor_set(v___x_1289_, 1, v___x_1293_);
v___x_1295_ = v___x_1289_;
goto v_reusejp_1294_;
}
else
{
lean_object* v_reuseFailAlloc_1299_; 
v_reuseFailAlloc_1299_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1299_, 0, v_array_1285_);
lean_ctor_set(v_reuseFailAlloc_1299_, 1, v___x_1293_);
lean_ctor_set(v_reuseFailAlloc_1299_, 2, v_stop_1287_);
v___x_1295_ = v_reuseFailAlloc_1299_;
goto v_reusejp_1294_;
}
v_reusejp_1294_:
{
lean_object* v___x_1296_; lean_object* v___x_1297_; 
v___x_1296_ = lean_array_fget(v_array_1285_, v_start_1286_);
lean_dec(v_start_1286_);
lean_dec_ref(v_array_1285_);
v___x_1297_ = lean_array_push(v_b_1284_, v___x_1296_);
v_a_1283_ = v___x_1295_;
v_b_1284_ = v___x_1297_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15___redArg(lean_object* v_as_1301_, size_t v_sz_1302_, size_t v_i_1303_, lean_object* v_b_1304_, lean_object* v___y_1305_){
_start:
{
uint8_t v___x_1307_; 
v___x_1307_ = lean_usize_dec_lt(v_i_1303_, v_sz_1302_);
if (v___x_1307_ == 0)
{
lean_object* v___x_1308_; 
v___x_1308_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1308_, 0, v_b_1304_);
return v___x_1308_;
}
else
{
lean_object* v_array_1309_; lean_object* v_start_1310_; lean_object* v_stop_1311_; uint8_t v___x_1312_; 
v_array_1309_ = lean_ctor_get(v_b_1304_, 0);
v_start_1310_ = lean_ctor_get(v_b_1304_, 1);
v_stop_1311_ = lean_ctor_get(v_b_1304_, 2);
v___x_1312_ = lean_nat_dec_lt(v_start_1310_, v_stop_1311_);
if (v___x_1312_ == 0)
{
lean_object* v___x_1313_; 
v___x_1313_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1313_, 0, v_b_1304_);
return v___x_1313_;
}
else
{
lean_object* v___x_1315_; uint8_t v_isShared_1316_; uint8_t v_isSharedCheck_1346_; 
lean_inc(v_stop_1311_);
lean_inc(v_start_1310_);
lean_inc_ref(v_array_1309_);
v_isSharedCheck_1346_ = !lean_is_exclusive(v_b_1304_);
if (v_isSharedCheck_1346_ == 0)
{
lean_object* v_unused_1347_; lean_object* v_unused_1348_; lean_object* v_unused_1349_; 
v_unused_1347_ = lean_ctor_get(v_b_1304_, 2);
lean_dec(v_unused_1347_);
v_unused_1348_ = lean_ctor_get(v_b_1304_, 1);
lean_dec(v_unused_1348_);
v_unused_1349_ = lean_ctor_get(v_b_1304_, 0);
lean_dec(v_unused_1349_);
v___x_1315_ = v_b_1304_;
v_isShared_1316_ = v_isSharedCheck_1346_;
goto v_resetjp_1314_;
}
else
{
lean_dec(v_b_1304_);
v___x_1315_ = lean_box(0);
v_isShared_1316_ = v_isSharedCheck_1346_;
goto v_resetjp_1314_;
}
v_resetjp_1314_:
{
lean_object* v_a_1317_; lean_object* v_fvarId_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1323_; 
v_a_1317_ = lean_array_uget_borrowed(v_as_1301_, v_i_1303_);
v_fvarId_1318_ = lean_ctor_get(v_a_1317_, 0);
v___x_1319_ = lean_array_fget(v_array_1309_, v_start_1310_);
v___x_1320_ = lean_unsigned_to_nat(1u);
v___x_1321_ = lean_nat_add(v_start_1310_, v___x_1320_);
lean_dec(v_start_1310_);
if (v_isShared_1316_ == 0)
{
lean_ctor_set(v___x_1315_, 1, v___x_1321_);
v___x_1323_ = v___x_1315_;
goto v_reusejp_1322_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v_array_1309_);
lean_ctor_set(v_reuseFailAlloc_1345_, 1, v___x_1321_);
lean_ctor_set(v_reuseFailAlloc_1345_, 2, v_stop_1311_);
v___x_1323_ = v_reuseFailAlloc_1345_;
goto v_reusejp_1322_;
}
v_reusejp_1322_:
{
lean_object* v___x_1324_; lean_object* v_subst_1325_; lean_object* v_used_1326_; lean_object* v_binderRenaming_1327_; lean_object* v_funDeclInfoMap_1328_; uint8_t v_simplified_1329_; lean_object* v_visited_1330_; lean_object* v_inline_1331_; lean_object* v_inlineLocal_1332_; lean_object* v___x_1334_; uint8_t v_isShared_1335_; uint8_t v_isSharedCheck_1344_; 
v___x_1324_ = lean_st_ref_take(v___y_1305_);
v_subst_1325_ = lean_ctor_get(v___x_1324_, 0);
v_used_1326_ = lean_ctor_get(v___x_1324_, 1);
v_binderRenaming_1327_ = lean_ctor_get(v___x_1324_, 2);
v_funDeclInfoMap_1328_ = lean_ctor_get(v___x_1324_, 3);
v_simplified_1329_ = lean_ctor_get_uint8(v___x_1324_, sizeof(void*)*7);
v_visited_1330_ = lean_ctor_get(v___x_1324_, 4);
v_inline_1331_ = lean_ctor_get(v___x_1324_, 5);
v_inlineLocal_1332_ = lean_ctor_get(v___x_1324_, 6);
v_isSharedCheck_1344_ = !lean_is_exclusive(v___x_1324_);
if (v_isSharedCheck_1344_ == 0)
{
v___x_1334_ = v___x_1324_;
v_isShared_1335_ = v_isSharedCheck_1344_;
goto v_resetjp_1333_;
}
else
{
lean_inc(v_inlineLocal_1332_);
lean_inc(v_inline_1331_);
lean_inc(v_visited_1330_);
lean_inc(v_funDeclInfoMap_1328_);
lean_inc(v_binderRenaming_1327_);
lean_inc(v_used_1326_);
lean_inc(v_subst_1325_);
lean_dec(v___x_1324_);
v___x_1334_ = lean_box(0);
v_isShared_1335_ = v_isSharedCheck_1344_;
goto v_resetjp_1333_;
}
v_resetjp_1333_:
{
lean_object* v___x_1336_; lean_object* v___x_1338_; 
lean_inc(v_fvarId_1318_);
v___x_1336_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0___redArg(v_subst_1325_, v_fvarId_1318_, v___x_1319_);
if (v_isShared_1335_ == 0)
{
lean_ctor_set(v___x_1334_, 0, v___x_1336_);
v___x_1338_ = v___x_1334_;
goto v_reusejp_1337_;
}
else
{
lean_object* v_reuseFailAlloc_1343_; 
v_reuseFailAlloc_1343_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_1343_, 0, v___x_1336_);
lean_ctor_set(v_reuseFailAlloc_1343_, 1, v_used_1326_);
lean_ctor_set(v_reuseFailAlloc_1343_, 2, v_binderRenaming_1327_);
lean_ctor_set(v_reuseFailAlloc_1343_, 3, v_funDeclInfoMap_1328_);
lean_ctor_set(v_reuseFailAlloc_1343_, 4, v_visited_1330_);
lean_ctor_set(v_reuseFailAlloc_1343_, 5, v_inline_1331_);
lean_ctor_set(v_reuseFailAlloc_1343_, 6, v_inlineLocal_1332_);
lean_ctor_set_uint8(v_reuseFailAlloc_1343_, sizeof(void*)*7, v_simplified_1329_);
v___x_1338_ = v_reuseFailAlloc_1343_;
goto v_reusejp_1337_;
}
v_reusejp_1337_:
{
lean_object* v___x_1339_; size_t v___x_1340_; size_t v___x_1341_; 
v___x_1339_ = lean_st_ref_put(v___y_1305_, v___x_1338_);
v___x_1340_ = ((size_t)1ULL);
v___x_1341_ = lean_usize_add(v_i_1303_, v___x_1340_);
v_i_1303_ = v___x_1341_;
v_b_1304_ = v___x_1323_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15___redArg___boxed(lean_object* v_as_1350_, lean_object* v_sz_1351_, lean_object* v_i_1352_, lean_object* v_b_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_){
_start:
{
size_t v_sz_boxed_1356_; size_t v_i_boxed_1357_; lean_object* v_res_1358_; 
v_sz_boxed_1356_ = lean_unbox_usize(v_sz_1351_);
lean_dec(v_sz_1351_);
v_i_boxed_1357_ = lean_unbox_usize(v_i_1352_);
lean_dec(v_i_1352_);
v_res_1358_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15___redArg(v_as_1350_, v_sz_boxed_1356_, v_i_boxed_1357_, v_b_1353_, v___y_1354_);
lean_dec(v___y_1354_);
lean_dec_ref(v_as_1350_);
return v_res_1358_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12___redArg(lean_object* v_as_1359_, size_t v_i_1360_, size_t v_stop_1361_, lean_object* v_b_1362_, lean_object* v___y_1363_){
_start:
{
uint8_t v___x_1365_; 
v___x_1365_ = lean_usize_dec_eq(v_i_1360_, v_stop_1361_);
if (v___x_1365_ == 0)
{
uint8_t v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; 
v___x_1366_ = 0;
v___x_1367_ = lean_array_uget_borrowed(v_as_1359_, v_i_1360_);
v___x_1368_ = l_Lean_Compiler_LCNF_eraseParam___redArg(v___x_1366_, v___x_1367_, v___y_1363_);
if (lean_ptr_tag(v___x_1368_) == 0)
{
lean_object* v_a_1369_; size_t v___x_1370_; size_t v___x_1371_; 
v_a_1369_ = lean_ctor_get(v___x_1368_, 0);
lean_inc(v_a_1369_);
lean_dec_ref_known(v___x_1368_, 1);
v___x_1370_ = ((size_t)1ULL);
v___x_1371_ = lean_usize_add(v_i_1360_, v___x_1370_);
v_i_1360_ = v___x_1371_;
v_b_1362_ = v_a_1369_;
goto _start;
}
else
{
return v___x_1368_;
}
}
else
{
lean_object* v___x_1373_; 
v___x_1373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1373_, 0, v_b_1362_);
return v___x_1373_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12___redArg___boxed(lean_object* v_as_1374_, lean_object* v_i_1375_, lean_object* v_stop_1376_, lean_object* v_b_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_){
_start:
{
size_t v_i_boxed_1380_; size_t v_stop_boxed_1381_; lean_object* v_res_1382_; 
v_i_boxed_1380_ = lean_unbox_usize(v_i_1375_);
lean_dec(v_i_1375_);
v_stop_boxed_1381_ = lean_unbox_usize(v_stop_1376_);
lean_dec(v_stop_1376_);
v_res_1382_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12___redArg(v_as_1374_, v_i_boxed_1380_, v_stop_boxed_1381_, v_b_1377_, v___y_1378_);
lean_dec(v___y_1378_);
lean_dec_ref(v_as_1374_);
return v_res_1382_;
}
}
static lean_object* _init_l_panic___at___00Lean_Compiler_LCNF_Simp_simp_spec__3___closed__0(void){
_start:
{
lean_object* v___x_1383_; 
v___x_1383_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_1383_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Simp_simp_spec__3(lean_object* v_msg_1384_){
_start:
{
lean_object* v___x_1385_; lean_object* v___x_1386_; 
v___x_1385_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Simp_simp_spec__3___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Simp_simp_spec__3___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Simp_simp_spec__3___closed__0);
v___x_1386_ = lean_panic_fn_borrowed(v___x_1385_, v_msg_1384_);
return v___x_1386_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7___redArg(lean_object* v_as_1387_, size_t v_i_1388_, size_t v_stop_1389_, lean_object* v___y_1390_){
_start:
{
uint8_t v___x_1392_; 
v___x_1392_ = lean_usize_dec_eq(v_i_1388_, v_stop_1389_);
if (v___x_1392_ == 0)
{
lean_object* v___x_1393_; lean_object* v_type_1394_; uint8_t v___x_1395_; lean_object* v___x_1396_; 
v___x_1393_ = lean_array_uget_borrowed(v_as_1387_, v_i_1388_);
v_type_1394_ = lean_ctor_get(v___x_1393_, 2);
v___x_1395_ = 1;
v___x_1396_ = l_Lean_Compiler_LCNF_isInductiveWithNoCtors___redArg(v_type_1394_, v___y_1390_);
if (lean_ptr_tag(v___x_1396_) == 0)
{
lean_object* v_a_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1409_; 
v_a_1397_ = lean_ctor_get(v___x_1396_, 0);
v_isSharedCheck_1409_ = !lean_is_exclusive(v___x_1396_);
if (v_isSharedCheck_1409_ == 0)
{
v___x_1399_ = v___x_1396_;
v_isShared_1400_ = v_isSharedCheck_1409_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_a_1397_);
lean_dec(v___x_1396_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1409_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
uint8_t v___x_1401_; 
v___x_1401_ = lean_unbox(v_a_1397_);
lean_dec(v_a_1397_);
if (v___x_1401_ == 0)
{
size_t v___x_1402_; size_t v___x_1403_; 
lean_del_object(v___x_1399_);
v___x_1402_ = ((size_t)1ULL);
v___x_1403_ = lean_usize_add(v_i_1388_, v___x_1402_);
v_i_1388_ = v___x_1403_;
goto _start;
}
else
{
lean_object* v___x_1405_; lean_object* v___x_1407_; 
v___x_1405_ = lean_box(v___x_1395_);
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 0, v___x_1405_);
v___x_1407_ = v___x_1399_;
goto v_reusejp_1406_;
}
else
{
lean_object* v_reuseFailAlloc_1408_; 
v_reuseFailAlloc_1408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1408_, 0, v___x_1405_);
v___x_1407_ = v_reuseFailAlloc_1408_;
goto v_reusejp_1406_;
}
v_reusejp_1406_:
{
return v___x_1407_;
}
}
}
}
else
{
return v___x_1396_;
}
}
else
{
uint8_t v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; 
v___x_1410_ = 0;
v___x_1411_ = lean_box(v___x_1410_);
v___x_1412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1412_, 0, v___x_1411_);
return v___x_1412_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7___redArg___boxed(lean_object* v_as_1413_, lean_object* v_i_1414_, lean_object* v_stop_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
size_t v_i_boxed_1418_; size_t v_stop_boxed_1419_; lean_object* v_res_1420_; 
v_i_boxed_1418_ = lean_unbox_usize(v_i_1414_);
lean_dec(v_i_1414_);
v_stop_boxed_1419_ = lean_unbox_usize(v_stop_1415_);
lean_dec(v_stop_1415_);
v_res_1420_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7___redArg(v_as_1413_, v_i_boxed_1418_, v_stop_boxed_1419_, v___y_1416_);
lean_dec(v___y_1416_);
lean_dec_ref(v_as_1413_);
return v_res_1420_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9___redArg(lean_object* v_as_1421_, size_t v_i_1422_, size_t v_stop_1423_, lean_object* v_b_1424_, lean_object* v___y_1425_){
_start:
{
uint8_t v___x_1427_; 
v___x_1427_ = lean_usize_dec_eq(v_i_1422_, v_stop_1423_);
if (v___x_1427_ == 0)
{
uint8_t v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; 
v___x_1428_ = 0;
v___x_1429_ = lean_array_uget_borrowed(v_as_1421_, v_i_1422_);
v___x_1430_ = l_Lean_Compiler_LCNF_eraseParam___redArg(v___x_1428_, v___x_1429_, v___y_1425_);
if (lean_ptr_tag(v___x_1430_) == 0)
{
lean_object* v_a_1431_; size_t v___x_1432_; size_t v___x_1433_; 
v_a_1431_ = lean_ctor_get(v___x_1430_, 0);
lean_inc(v_a_1431_);
lean_dec_ref_known(v___x_1430_, 1);
v___x_1432_ = ((size_t)1ULL);
v___x_1433_ = lean_usize_add(v_i_1422_, v___x_1432_);
v_i_1422_ = v___x_1433_;
v_b_1424_ = v_a_1431_;
goto _start;
}
else
{
return v___x_1430_;
}
}
else
{
lean_object* v___x_1435_; 
v___x_1435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1435_, 0, v_b_1424_);
return v___x_1435_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9___redArg___boxed(lean_object* v_as_1436_, lean_object* v_i_1437_, lean_object* v_stop_1438_, lean_object* v_b_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_){
_start:
{
size_t v_i_boxed_1442_; size_t v_stop_boxed_1443_; lean_object* v_res_1444_; 
v_i_boxed_1442_ = lean_unbox_usize(v_i_1437_);
lean_dec(v_i_1437_);
v_stop_boxed_1443_ = lean_unbox_usize(v_stop_1438_);
lean_dec(v_stop_1438_);
v_res_1444_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9___redArg(v_as_1436_, v_i_boxed_1442_, v_stop_boxed_1443_, v_b_1439_, v___y_1440_);
lean_dec(v___y_1440_);
lean_dec_ref(v_as_1436_);
return v_res_1444_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10___redArg(lean_object* v_as_1445_, size_t v_i_1446_, size_t v_stop_1447_, lean_object* v_b_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_){
_start:
{
lean_object* v_a_1455_; uint8_t v___x_1459_; 
v___x_1459_ = lean_usize_dec_eq(v_i_1446_, v_stop_1447_);
if (v___x_1459_ == 0)
{
lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; uint8_t v___x_1465_; 
v___x_1460_ = lean_unsigned_to_nat(0u);
v___x_1461_ = lean_array_uget_borrowed(v_as_1445_, v_i_1446_);
v___x_1462_ = l_Lean_Compiler_LCNF_Alt_getParams(v___x_1461_);
v___x_1463_ = lean_array_get_size(v___x_1462_);
v___x_1464_ = lean_box(0);
v___x_1465_ = lean_nat_dec_lt(v___x_1460_, v___x_1463_);
if (v___x_1465_ == 0)
{
lean_dec_ref(v___x_1462_);
v_a_1455_ = v___x_1464_;
goto v___jp_1454_;
}
else
{
size_t v___x_1466_; size_t v___x_1467_; lean_object* v___x_1468_; 
v___x_1466_ = ((size_t)0ULL);
v___x_1467_ = lean_usize_of_nat(v___x_1463_);
v___x_1468_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9___redArg(v___x_1462_, v___x_1466_, v___x_1467_, v___x_1464_, v___y_1450_);
lean_dec_ref(v___x_1462_);
if (lean_ptr_tag(v___x_1468_) == 0)
{
lean_object* v_a_1469_; 
v_a_1469_ = lean_ctor_get(v___x_1468_, 0);
lean_inc(v_a_1469_);
lean_dec_ref_known(v___x_1468_, 1);
v_a_1455_ = v_a_1469_;
goto v___jp_1454_;
}
else
{
return v___x_1468_;
}
}
}
else
{
lean_object* v___x_1470_; 
v___x_1470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1470_, 0, v_b_1448_);
return v___x_1470_;
}
v___jp_1454_:
{
size_t v___x_1456_; size_t v___x_1457_; 
v___x_1456_ = ((size_t)1ULL);
v___x_1457_ = lean_usize_add(v_i_1446_, v___x_1456_);
v_i_1446_ = v___x_1457_;
v_b_1448_ = v_a_1455_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10___redArg___boxed(lean_object* v_as_1471_, lean_object* v_i_1472_, lean_object* v_stop_1473_, lean_object* v_b_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_){
_start:
{
size_t v_i_boxed_1480_; size_t v_stop_boxed_1481_; lean_object* v_res_1482_; 
v_i_boxed_1480_ = lean_unbox_usize(v_i_1472_);
lean_dec(v_i_1472_);
v_stop_boxed_1481_ = lean_unbox_usize(v_stop_1473_);
lean_dec(v_stop_1473_);
v_res_1482_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10___redArg(v_as_1471_, v_i_boxed_1480_, v_stop_boxed_1481_, v_b_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_);
lean_dec(v___y_1478_);
lean_dec_ref(v___y_1477_);
lean_dec(v___y_1476_);
lean_dec_ref(v___y_1475_);
lean_dec_ref(v_as_1471_);
return v_res_1482_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13___redArg(lean_object* v_as_1483_, size_t v_i_1484_, size_t v_stop_1485_, lean_object* v___y_1486_){
_start:
{
uint8_t v___x_1488_; 
v___x_1488_ = lean_usize_dec_eq(v_i_1484_, v_stop_1485_);
if (v___x_1488_ == 0)
{
lean_object* v___x_1489_; lean_object* v_fvarId_1490_; uint8_t v___x_1491_; lean_object* v___x_1492_; 
v___x_1489_ = lean_array_uget_borrowed(v_as_1483_, v_i_1484_);
v_fvarId_1490_ = lean_ctor_get(v___x_1489_, 0);
v___x_1491_ = 1;
v___x_1492_ = l_Lean_Compiler_LCNF_Simp_isUsed___redArg(v_fvarId_1490_, v___y_1486_);
if (lean_ptr_tag(v___x_1492_) == 0)
{
lean_object* v_a_1493_; lean_object* v___x_1495_; uint8_t v_isShared_1496_; uint8_t v_isSharedCheck_1505_; 
v_a_1493_ = lean_ctor_get(v___x_1492_, 0);
v_isSharedCheck_1505_ = !lean_is_exclusive(v___x_1492_);
if (v_isSharedCheck_1505_ == 0)
{
v___x_1495_ = v___x_1492_;
v_isShared_1496_ = v_isSharedCheck_1505_;
goto v_resetjp_1494_;
}
else
{
lean_inc(v_a_1493_);
lean_dec(v___x_1492_);
v___x_1495_ = lean_box(0);
v_isShared_1496_ = v_isSharedCheck_1505_;
goto v_resetjp_1494_;
}
v_resetjp_1494_:
{
uint8_t v___x_1497_; 
v___x_1497_ = lean_unbox(v_a_1493_);
lean_dec(v_a_1493_);
if (v___x_1497_ == 0)
{
size_t v___x_1498_; size_t v___x_1499_; 
lean_del_object(v___x_1495_);
v___x_1498_ = ((size_t)1ULL);
v___x_1499_ = lean_usize_add(v_i_1484_, v___x_1498_);
v_i_1484_ = v___x_1499_;
goto _start;
}
else
{
lean_object* v___x_1501_; lean_object* v___x_1503_; 
v___x_1501_ = lean_box(v___x_1491_);
if (v_isShared_1496_ == 0)
{
lean_ctor_set(v___x_1495_, 0, v___x_1501_);
v___x_1503_ = v___x_1495_;
goto v_reusejp_1502_;
}
else
{
lean_object* v_reuseFailAlloc_1504_; 
v_reuseFailAlloc_1504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1504_, 0, v___x_1501_);
v___x_1503_ = v_reuseFailAlloc_1504_;
goto v_reusejp_1502_;
}
v_reusejp_1502_:
{
return v___x_1503_;
}
}
}
}
else
{
return v___x_1492_;
}
}
else
{
uint8_t v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; 
v___x_1506_ = 0;
v___x_1507_ = lean_box(v___x_1506_);
v___x_1508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1508_, 0, v___x_1507_);
return v___x_1508_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13___redArg___boxed(lean_object* v_as_1509_, lean_object* v_i_1510_, lean_object* v_stop_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_){
_start:
{
size_t v_i_boxed_1514_; size_t v_stop_boxed_1515_; lean_object* v_res_1516_; 
v_i_boxed_1514_ = lean_unbox_usize(v_i_1510_);
lean_dec(v_i_1510_);
v_stop_boxed_1515_ = lean_unbox_usize(v_stop_1511_);
lean_dec(v_stop_1511_);
v_res_1516_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13___redArg(v_as_1509_, v_i_boxed_1514_, v_stop_boxed_1515_, v___y_1512_);
lean_dec(v___y_1512_);
lean_dec_ref(v_as_1509_);
return v_res_1516_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_simp___closed__3(void){
_start:
{
lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; 
v___x_1520_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simp___closed__2));
v___x_1521_ = lean_unsigned_to_nat(9u);
v___x_1522_ = lean_unsigned_to_nat(675u);
v___x_1523_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simp___closed__1));
v___x_1524_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simp___closed__0));
v___x_1525_ = l_mkPanicMessageWithDecl(v___x_1524_, v___x_1523_, v___x_1522_, v___x_1521_, v___x_1520_);
return v___x_1525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__1(lean_object* v___x_1529_, lean_object* v___x_1530_, lean_object* v_fvarId_1531_, lean_object* v_k_1532_, lean_object* v_args_1533_, uint8_t v___x_1534_, lean_object* v___x_1535_, lean_object* v_result_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_){
_start:
{
lean_object* v_lower_1546_; lean_object* v_upper_1547_; uint8_t v___x_1574_; 
v___x_1574_ = lean_nat_dec_lt(v___x_1529_, v___x_1530_);
if (v___x_1574_ == 0)
{
lean_object* v___x_1575_; 
lean_dec(v___x_1535_);
lean_dec_ref(v_args_1533_);
lean_dec(v___x_1530_);
lean_dec(v___x_1529_);
v___x_1575_ = l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(v_fvarId_1531_, v_result_1536_, v___y_1538_, v___y_1540_, v___y_1541_, v___y_1542_, v___y_1543_);
if (lean_ptr_tag(v___x_1575_) == 0)
{
lean_object* v___x_1576_; 
lean_dec_ref_known(v___x_1575_, 1);
lean_inc_ref(v___y_1542_);
v___x_1576_ = l_Lean_Compiler_LCNF_Simp_simp(v_k_1532_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_, v___y_1543_);
return v___x_1576_;
}
else
{
lean_object* v_a_1577_; lean_object* v___x_1579_; uint8_t v_isShared_1580_; uint8_t v_isSharedCheck_1584_; 
lean_dec_ref(v_k_1532_);
v_a_1577_ = lean_ctor_get(v___x_1575_, 0);
v_isSharedCheck_1584_ = !lean_is_exclusive(v___x_1575_);
if (v_isSharedCheck_1584_ == 0)
{
v___x_1579_ = v___x_1575_;
v_isShared_1580_ = v_isSharedCheck_1584_;
goto v_resetjp_1578_;
}
else
{
lean_inc(v_a_1577_);
lean_dec(v___x_1575_);
v___x_1579_ = lean_box(0);
v_isShared_1580_ = v_isSharedCheck_1584_;
goto v_resetjp_1578_;
}
v_resetjp_1578_:
{
lean_object* v___x_1582_; 
if (v_isShared_1580_ == 0)
{
v___x_1582_ = v___x_1579_;
goto v_reusejp_1581_;
}
else
{
lean_object* v_reuseFailAlloc_1583_; 
v_reuseFailAlloc_1583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1583_, 0, v_a_1577_);
v___x_1582_ = v_reuseFailAlloc_1583_;
goto v_reusejp_1581_;
}
v_reusejp_1581_:
{
return v___x_1582_;
}
}
}
}
else
{
uint8_t v___x_1585_; 
v___x_1585_ = lean_nat_dec_le(v___x_1529_, v___x_1535_);
if (v___x_1585_ == 0)
{
lean_dec(v___x_1535_);
v_lower_1546_ = v___x_1529_;
v_upper_1547_ = v___x_1530_;
goto v___jp_1545_;
}
else
{
lean_dec(v___x_1529_);
v_lower_1546_ = v___x_1535_;
v_upper_1547_ = v___x_1530_;
goto v___jp_1545_;
}
}
v___jp_1545_:
{
lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; 
v___x_1548_ = l_Array_toSubarray___redArg(v_args_1533_, v_lower_1546_, v_upper_1547_);
v___x_1549_ = l_Subarray_copy___redArg(v___x_1548_);
v___x_1550_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1550_, 0, v_result_1536_);
lean_ctor_set(v___x_1550_, 1, v___x_1549_);
v___x_1551_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__1));
v___x_1552_ = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_1534_, v___x_1550_, v___x_1551_, v___y_1540_, v___y_1541_, v___y_1542_, v___y_1543_);
if (lean_ptr_tag(v___x_1552_) == 0)
{
lean_object* v_a_1553_; lean_object* v_fvarId_1554_; lean_object* v___x_1555_; 
v_a_1553_ = lean_ctor_get(v___x_1552_, 0);
lean_inc(v_a_1553_);
lean_dec_ref_known(v___x_1552_, 1);
v_fvarId_1554_ = lean_ctor_get(v_a_1553_, 0);
lean_inc(v_fvarId_1554_);
v___x_1555_ = l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(v_fvarId_1531_, v_fvarId_1554_, v___y_1538_, v___y_1540_, v___y_1541_, v___y_1542_, v___y_1543_);
if (lean_ptr_tag(v___x_1555_) == 0)
{
lean_object* v___x_1556_; lean_object* v___x_1557_; 
lean_dec_ref_known(v___x_1555_, 1);
v___x_1556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1556_, 0, v_a_1553_);
lean_ctor_set(v___x_1556_, 1, v_k_1532_);
lean_inc_ref(v___y_1542_);
v___x_1557_ = l_Lean_Compiler_LCNF_Simp_simp(v___x_1556_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_, v___y_1543_);
return v___x_1557_;
}
else
{
lean_object* v_a_1558_; lean_object* v___x_1560_; uint8_t v_isShared_1561_; uint8_t v_isSharedCheck_1565_; 
lean_dec(v_a_1553_);
lean_dec_ref(v_k_1532_);
v_a_1558_ = lean_ctor_get(v___x_1555_, 0);
v_isSharedCheck_1565_ = !lean_is_exclusive(v___x_1555_);
if (v_isSharedCheck_1565_ == 0)
{
v___x_1560_ = v___x_1555_;
v_isShared_1561_ = v_isSharedCheck_1565_;
goto v_resetjp_1559_;
}
else
{
lean_inc(v_a_1558_);
lean_dec(v___x_1555_);
v___x_1560_ = lean_box(0);
v_isShared_1561_ = v_isSharedCheck_1565_;
goto v_resetjp_1559_;
}
v_resetjp_1559_:
{
lean_object* v___x_1563_; 
if (v_isShared_1561_ == 0)
{
v___x_1563_ = v___x_1560_;
goto v_reusejp_1562_;
}
else
{
lean_object* v_reuseFailAlloc_1564_; 
v_reuseFailAlloc_1564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1564_, 0, v_a_1558_);
v___x_1563_ = v_reuseFailAlloc_1564_;
goto v_reusejp_1562_;
}
v_reusejp_1562_:
{
return v___x_1563_;
}
}
}
}
else
{
lean_object* v_a_1566_; lean_object* v___x_1568_; uint8_t v_isShared_1569_; uint8_t v_isSharedCheck_1573_; 
lean_dec_ref(v_k_1532_);
lean_dec(v_fvarId_1531_);
v_a_1566_ = lean_ctor_get(v___x_1552_, 0);
v_isSharedCheck_1573_ = !lean_is_exclusive(v___x_1552_);
if (v_isSharedCheck_1573_ == 0)
{
v___x_1568_ = v___x_1552_;
v_isShared_1569_ = v_isSharedCheck_1573_;
goto v_resetjp_1567_;
}
else
{
lean_inc(v_a_1566_);
lean_dec(v___x_1552_);
v___x_1568_ = lean_box(0);
v_isShared_1569_ = v_isSharedCheck_1573_;
goto v_resetjp_1567_;
}
v_resetjp_1567_:
{
lean_object* v___x_1571_; 
if (v_isShared_1569_ == 0)
{
v___x_1571_ = v___x_1568_;
goto v_reusejp_1570_;
}
else
{
lean_object* v_reuseFailAlloc_1572_; 
v_reuseFailAlloc_1572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1572_, 0, v_a_1566_);
v___x_1571_ = v_reuseFailAlloc_1572_;
goto v_reusejp_1570_;
}
v_reusejp_1570_:
{
return v___x_1571_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__1___boxed(lean_object* v___x_1586_, lean_object* v___x_1587_, lean_object* v_fvarId_1588_, lean_object* v_k_1589_, lean_object* v_args_1590_, lean_object* v___x_1591_, lean_object* v___x_1592_, lean_object* v_result_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_){
_start:
{
uint8_t v___x_39107__boxed_1602_; lean_object* v_res_1603_; 
v___x_39107__boxed_1602_ = lean_unbox(v___x_1591_);
v_res_1603_ = l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__1(v___x_1586_, v___x_1587_, v_fvarId_1588_, v_k_1589_, v_args_1590_, v___x_39107__boxed_1602_, v___x_1592_, v_result_1593_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_, v___y_1600_);
lean_dec(v___y_1600_);
lean_dec_ref(v___y_1599_);
lean_dec(v___y_1598_);
lean_dec_ref(v___y_1597_);
lean_dec_ref(v___y_1596_);
lean_dec(v___y_1595_);
lean_dec_ref(v___y_1594_);
return v_res_1603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f(lean_object* v_letDecl_1604_, lean_object* v_k_1605_, lean_object* v_a_1606_, lean_object* v_a_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_){
_start:
{
lean_object* v_fvarId_1614_; lean_object* v_value_1615_; lean_object* v___x_1617_; uint8_t v_isShared_1618_; uint8_t v_isSharedCheck_1953_; 
v_fvarId_1614_ = lean_ctor_get(v_letDecl_1604_, 0);
v_value_1615_ = lean_ctor_get(v_letDecl_1604_, 3);
v_isSharedCheck_1953_ = !lean_is_exclusive(v_letDecl_1604_);
if (v_isSharedCheck_1953_ == 0)
{
lean_object* v_unused_1954_; lean_object* v_unused_1955_; 
v_unused_1954_ = lean_ctor_get(v_letDecl_1604_, 2);
lean_dec(v_unused_1954_);
v_unused_1955_ = lean_ctor_get(v_letDecl_1604_, 1);
lean_dec(v_unused_1955_);
v___x_1617_ = v_letDecl_1604_;
v_isShared_1618_ = v_isSharedCheck_1953_;
goto v_resetjp_1616_;
}
else
{
lean_inc(v_value_1615_);
lean_inc(v_fvarId_1614_);
lean_dec(v_letDecl_1604_);
v___x_1617_ = lean_box(0);
v_isShared_1618_ = v_isSharedCheck_1953_;
goto v_resetjp_1616_;
}
v_resetjp_1616_:
{
lean_object* v___x_1619_; 
lean_inc(v_value_1615_);
v___x_1619_ = l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f(v_value_1615_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_);
if (lean_ptr_tag(v___x_1619_) == 0)
{
lean_object* v_a_1620_; lean_object* v___x_1622_; uint8_t v_isShared_1623_; uint8_t v_isSharedCheck_1944_; 
v_a_1620_ = lean_ctor_get(v___x_1619_, 0);
v_isSharedCheck_1944_ = !lean_is_exclusive(v___x_1619_);
if (v_isSharedCheck_1944_ == 0)
{
v___x_1622_ = v___x_1619_;
v_isShared_1623_ = v_isSharedCheck_1944_;
goto v_resetjp_1621_;
}
else
{
lean_inc(v_a_1620_);
lean_dec(v___x_1619_);
v___x_1622_ = lean_box(0);
v_isShared_1623_ = v_isSharedCheck_1944_;
goto v_resetjp_1621_;
}
v_resetjp_1621_:
{
if (lean_obj_tag(v_a_1620_) == 1)
{
lean_object* v_val_1624_; lean_object* v___x_1626_; uint8_t v_isShared_1627_; uint8_t v_isSharedCheck_1939_; 
lean_del_object(v___x_1622_);
v_val_1624_ = lean_ctor_get(v_a_1620_, 0);
v_isSharedCheck_1939_ = !lean_is_exclusive(v_a_1620_);
if (v_isSharedCheck_1939_ == 0)
{
v___x_1626_ = v_a_1620_;
v_isShared_1627_ = v_isSharedCheck_1939_;
goto v_resetjp_1625_;
}
else
{
lean_inc(v_val_1624_);
lean_dec(v_a_1620_);
v___x_1626_ = lean_box(0);
v_isShared_1627_ = v_isSharedCheck_1939_;
goto v_resetjp_1625_;
}
v_resetjp_1625_:
{
lean_object* v_params_1628_; lean_object* v_value_1629_; lean_object* v_fType_1630_; lean_object* v_args_1631_; uint8_t v_recursive_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; uint8_t v___x_1635_; lean_object* v___y_1637_; lean_object* v___y_1638_; lean_object* v___y_1639_; uint8_t v___y_1640_; lean_object* v___y_1641_; lean_object* v___y_1642_; lean_object* v___y_1643_; lean_object* v___y_1644_; lean_object* v___y_1645_; lean_object* v___y_1646_; lean_object* v___y_1647_; lean_object* v___y_1648_; lean_object* v___y_1649_; lean_object* v___y_1818_; lean_object* v___y_1819_; lean_object* v___y_1820_; lean_object* v___y_1821_; lean_object* v___y_1822_; lean_object* v___y_1823_; lean_object* v___y_1824_; 
v_params_1628_ = lean_ctor_get(v_val_1624_, 0);
v_value_1629_ = lean_ctor_get(v_val_1624_, 1);
v_fType_1630_ = lean_ctor_get(v_val_1624_, 2);
v_args_1631_ = lean_ctor_get(v_val_1624_, 3);
v_recursive_1632_ = lean_ctor_get_uint8(v_val_1624_, sizeof(void*)*4 + 2);
v___x_1633_ = lean_array_get_size(v_args_1631_);
v___x_1634_ = l_Lean_Compiler_LCNF_Simp_InlineCandidateInfo_arity(v_val_1624_);
v___x_1635_ = lean_nat_dec_lt(v___x_1633_, v___x_1634_);
if (lean_obj_tag(v_value_1615_) == 3)
{
lean_object* v_declName_1919_; lean_object* v___x_1920_; 
v_declName_1919_ = lean_ctor_get(v_value_1615_, 0);
lean_inc_n(v_declName_1919_, 2);
lean_dec_ref_known(v_value_1615_, 3);
v___x_1920_ = l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check(v_recursive_1632_, v_declName_1919_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_);
if (lean_ptr_tag(v___x_1920_) == 0)
{
lean_object* v_a_1921_; lean_object* v_declName_1922_; lean_object* v_config_1923_; lean_object* v_inlineStack_1924_; lean_object* v_inlineStackOccs_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1929_; 
v_a_1921_ = lean_ctor_get(v___x_1920_, 0);
lean_inc(v_a_1921_);
lean_dec_ref_known(v___x_1920_, 1);
v_declName_1922_ = lean_ctor_get(v_a_1606_, 0);
v_config_1923_ = lean_ctor_get(v_a_1606_, 1);
v_inlineStack_1924_ = lean_ctor_get(v_a_1606_, 2);
v_inlineStackOccs_1925_ = lean_ctor_get(v_a_1606_, 3);
lean_inc(v_inlineStack_1924_);
lean_inc(v_declName_1919_);
v___x_1926_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1926_, 0, v_declName_1919_);
lean_ctor_set(v___x_1926_, 1, v_inlineStack_1924_);
lean_inc_ref(v_inlineStackOccs_1925_);
v___x_1927_ = l_Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1___redArg(v_inlineStackOccs_1925_, v_declName_1919_, v_a_1921_);
lean_inc_ref(v_config_1923_);
lean_inc(v_declName_1922_);
if (v_isShared_1618_ == 0)
{
lean_ctor_set(v___x_1617_, 3, v___x_1927_);
lean_ctor_set(v___x_1617_, 2, v___x_1926_);
lean_ctor_set(v___x_1617_, 1, v_config_1923_);
lean_ctor_set(v___x_1617_, 0, v_declName_1922_);
v___x_1929_ = v___x_1617_;
goto v_reusejp_1928_;
}
else
{
lean_object* v_reuseFailAlloc_1930_; 
v_reuseFailAlloc_1930_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1930_, 0, v_declName_1922_);
lean_ctor_set(v_reuseFailAlloc_1930_, 1, v_config_1923_);
lean_ctor_set(v_reuseFailAlloc_1930_, 2, v___x_1926_);
lean_ctor_set(v_reuseFailAlloc_1930_, 3, v___x_1927_);
v___x_1929_ = v_reuseFailAlloc_1930_;
goto v_reusejp_1928_;
}
v_reusejp_1928_:
{
v___y_1818_ = v___x_1929_;
v___y_1819_ = v_a_1607_;
v___y_1820_ = v_a_1608_;
v___y_1821_ = v_a_1609_;
v___y_1822_ = v_a_1610_;
v___y_1823_ = v_a_1611_;
v___y_1824_ = v_a_1612_;
goto v___jp_1817_;
}
}
else
{
lean_object* v_a_1931_; lean_object* v___x_1933_; uint8_t v_isShared_1934_; uint8_t v_isSharedCheck_1938_; 
lean_dec(v_declName_1919_);
lean_dec(v___x_1634_);
lean_del_object(v___x_1626_);
lean_dec(v_val_1624_);
lean_del_object(v___x_1617_);
lean_dec(v_fvarId_1614_);
lean_dec_ref(v_k_1605_);
v_a_1931_ = lean_ctor_get(v___x_1920_, 0);
v_isSharedCheck_1938_ = !lean_is_exclusive(v___x_1920_);
if (v_isSharedCheck_1938_ == 0)
{
v___x_1933_ = v___x_1920_;
v_isShared_1934_ = v_isSharedCheck_1938_;
goto v_resetjp_1932_;
}
else
{
lean_inc(v_a_1931_);
lean_dec(v___x_1920_);
v___x_1933_ = lean_box(0);
v_isShared_1934_ = v_isSharedCheck_1938_;
goto v_resetjp_1932_;
}
v_resetjp_1932_:
{
lean_object* v___x_1936_; 
if (v_isShared_1934_ == 0)
{
v___x_1936_ = v___x_1933_;
goto v_reusejp_1935_;
}
else
{
lean_object* v_reuseFailAlloc_1937_; 
v_reuseFailAlloc_1937_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1937_, 0, v_a_1931_);
v___x_1936_ = v_reuseFailAlloc_1937_;
goto v_reusejp_1935_;
}
v_reusejp_1935_:
{
return v___x_1936_;
}
}
}
}
else
{
lean_del_object(v___x_1617_);
lean_dec(v_value_1615_);
lean_inc_ref(v_a_1606_);
v___y_1818_ = v_a_1606_;
v___y_1819_ = v_a_1607_;
v___y_1820_ = v_a_1608_;
v___y_1821_ = v_a_1609_;
v___y_1822_ = v_a_1610_;
v___y_1823_ = v_a_1611_;
v___y_1824_ = v_a_1612_;
goto v___jp_1817_;
}
v___jp_1636_:
{
lean_object* v___x_1650_; 
lean_inc_ref(v___y_1647_);
v___x_1650_ = l_Lean_Compiler_LCNF_Simp_simp(v___y_1646_, v___y_1638_, v___y_1645_, v___y_1642_, v___y_1641_, v___y_1643_, v___y_1647_, v___y_1639_);
if (lean_ptr_tag(v___x_1650_) == 0)
{
lean_object* v_a_1651_; lean_object* v___x_1652_; 
v_a_1651_ = lean_ctor_get(v___x_1650_, 0);
lean_inc(v_a_1651_);
lean_dec_ref_known(v___x_1650_, 1);
v___x_1652_ = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_1645_);
if (lean_ptr_tag(v___x_1652_) == 0)
{
uint8_t v___x_1653_; 
lean_dec_ref_known(v___x_1652_, 1);
v___x_1653_ = l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick_go(v_a_1651_);
if (v___x_1653_ == 0)
{
lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; 
lean_dec_ref(v___y_1648_);
v___x_1654_ = lean_mk_empty_array_with_capacity(v___y_1649_);
lean_dec(v___y_1649_);
lean_inc_ref(v___x_1654_);
v___x_1655_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__0___redArg(v___y_1637_, v___x_1654_);
v___x_1656_ = l_Lean_Compiler_LCNF_inferAppType(v___y_1640_, v_fType_1630_, v___x_1655_, v___y_1641_, v___y_1643_, v___y_1647_, v___y_1639_);
if (lean_ptr_tag(v___x_1656_) == 0)
{
lean_object* v_a_1657_; lean_object* v___x_1658_; uint8_t v___x_1659_; 
v_a_1657_ = lean_ctor_get(v___x_1656_, 0);
lean_inc(v_a_1657_);
lean_dec_ref_known(v___x_1656_, 1);
v___x_1658_ = l_Lean_Expr_headBeta(v_a_1657_);
v___x_1659_ = l_Lean_Expr_isForall(v___x_1658_);
lean_dec_ref(v___x_1658_);
if (v___x_1659_ == 0)
{
lean_object* v___x_1660_; 
lean_dec_ref(v___x_1654_);
v___x_1660_ = l_Lean_Compiler_LCNF_mkAuxParam(v___y_1640_, v_a_1657_, v___x_1635_, v___y_1641_, v___y_1643_, v___y_1647_, v___y_1639_);
if (lean_ptr_tag(v___x_1660_) == 0)
{
lean_object* v_a_1661_; lean_object* v_fvarId_1662_; lean_object* v___x_1663_; 
v_a_1661_ = lean_ctor_get(v___x_1660_, 0);
lean_inc(v_a_1661_);
lean_dec_ref_known(v___x_1660_, 1);
v_fvarId_1662_ = lean_ctor_get(v_a_1661_, 0);
lean_inc(v___y_1639_);
lean_inc_ref(v___y_1647_);
lean_inc(v___y_1643_);
lean_inc_ref(v___y_1641_);
lean_inc_ref(v___y_1642_);
lean_inc(v___y_1645_);
lean_inc(v_fvarId_1662_);
v___x_1663_ = lean_apply_9(v___y_1644_, v_fvarId_1662_, v___y_1638_, v___y_1645_, v___y_1642_, v___y_1641_, v___y_1643_, v___y_1647_, v___y_1639_, lean_box(0));
if (lean_ptr_tag(v___x_1663_) == 0)
{
lean_object* v_a_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; 
v_a_1664_ = lean_ctor_get(v___x_1663_, 0);
lean_inc(v_a_1664_);
lean_dec_ref_known(v___x_1663_, 1);
v___x_1665_ = lean_unsigned_to_nat(1u);
v___x_1666_ = lean_mk_empty_array_with_capacity(v___x_1665_);
v___x_1667_ = lean_array_push(v___x_1666_, v_a_1661_);
v___x_1668_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___closed__1));
v___x_1669_ = l_Lean_Compiler_LCNF_mkAuxJpDecl(v___y_1640_, v___x_1667_, v_a_1664_, v___x_1668_, v___y_1641_, v___y_1643_, v___y_1647_, v___y_1639_);
if (lean_ptr_tag(v___x_1669_) == 0)
{
lean_object* v_a_1670_; lean_object* v___f_1671_; lean_object* v___x_1672_; 
v_a_1670_ = lean_ctor_get(v___x_1669_, 0);
lean_inc_n(v_a_1670_, 2);
lean_dec_ref_known(v___x_1669_, 1);
v___f_1671_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1671_, 0, v_a_1670_);
lean_closure_set(v___f_1671_, 1, v___x_1665_);
v___x_1672_ = l_Lean_Compiler_LCNF_CompilerM_codeBind(v___y_1640_, v_a_1651_, v___f_1671_, v___y_1641_, v___y_1643_, v___y_1647_, v___y_1639_);
if (lean_ptr_tag(v___x_1672_) == 0)
{
lean_object* v_a_1673_; lean_object* v___x_1675_; uint8_t v_isShared_1676_; uint8_t v_isSharedCheck_1684_; 
v_a_1673_ = lean_ctor_get(v___x_1672_, 0);
v_isSharedCheck_1684_ = !lean_is_exclusive(v___x_1672_);
if (v_isSharedCheck_1684_ == 0)
{
v___x_1675_ = v___x_1672_;
v_isShared_1676_ = v_isSharedCheck_1684_;
goto v_resetjp_1674_;
}
else
{
lean_inc(v_a_1673_);
lean_dec(v___x_1672_);
v___x_1675_ = lean_box(0);
v_isShared_1676_ = v_isSharedCheck_1684_;
goto v_resetjp_1674_;
}
v_resetjp_1674_:
{
lean_object* v___x_1677_; lean_object* v___x_1679_; 
v___x_1677_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1677_, 0, v_a_1670_);
lean_ctor_set(v___x_1677_, 1, v_a_1673_);
if (v_isShared_1627_ == 0)
{
lean_ctor_set(v___x_1626_, 0, v___x_1677_);
v___x_1679_ = v___x_1626_;
goto v_reusejp_1678_;
}
else
{
lean_object* v_reuseFailAlloc_1683_; 
v_reuseFailAlloc_1683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1683_, 0, v___x_1677_);
v___x_1679_ = v_reuseFailAlloc_1683_;
goto v_reusejp_1678_;
}
v_reusejp_1678_:
{
lean_object* v___x_1681_; 
if (v_isShared_1676_ == 0)
{
lean_ctor_set(v___x_1675_, 0, v___x_1679_);
v___x_1681_ = v___x_1675_;
goto v_reusejp_1680_;
}
else
{
lean_object* v_reuseFailAlloc_1682_; 
v_reuseFailAlloc_1682_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1682_, 0, v___x_1679_);
v___x_1681_ = v_reuseFailAlloc_1682_;
goto v_reusejp_1680_;
}
v_reusejp_1680_:
{
return v___x_1681_;
}
}
}
}
else
{
lean_object* v_a_1685_; lean_object* v___x_1687_; uint8_t v_isShared_1688_; uint8_t v_isSharedCheck_1692_; 
lean_dec(v_a_1670_);
lean_del_object(v___x_1626_);
v_a_1685_ = lean_ctor_get(v___x_1672_, 0);
v_isSharedCheck_1692_ = !lean_is_exclusive(v___x_1672_);
if (v_isSharedCheck_1692_ == 0)
{
v___x_1687_ = v___x_1672_;
v_isShared_1688_ = v_isSharedCheck_1692_;
goto v_resetjp_1686_;
}
else
{
lean_inc(v_a_1685_);
lean_dec(v___x_1672_);
v___x_1687_ = lean_box(0);
v_isShared_1688_ = v_isSharedCheck_1692_;
goto v_resetjp_1686_;
}
v_resetjp_1686_:
{
lean_object* v___x_1690_; 
if (v_isShared_1688_ == 0)
{
v___x_1690_ = v___x_1687_;
goto v_reusejp_1689_;
}
else
{
lean_object* v_reuseFailAlloc_1691_; 
v_reuseFailAlloc_1691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1691_, 0, v_a_1685_);
v___x_1690_ = v_reuseFailAlloc_1691_;
goto v_reusejp_1689_;
}
v_reusejp_1689_:
{
return v___x_1690_;
}
}
}
}
else
{
lean_object* v_a_1693_; lean_object* v___x_1695_; uint8_t v_isShared_1696_; uint8_t v_isSharedCheck_1700_; 
lean_dec(v_a_1651_);
lean_del_object(v___x_1626_);
v_a_1693_ = lean_ctor_get(v___x_1669_, 0);
v_isSharedCheck_1700_ = !lean_is_exclusive(v___x_1669_);
if (v_isSharedCheck_1700_ == 0)
{
v___x_1695_ = v___x_1669_;
v_isShared_1696_ = v_isSharedCheck_1700_;
goto v_resetjp_1694_;
}
else
{
lean_inc(v_a_1693_);
lean_dec(v___x_1669_);
v___x_1695_ = lean_box(0);
v_isShared_1696_ = v_isSharedCheck_1700_;
goto v_resetjp_1694_;
}
v_resetjp_1694_:
{
lean_object* v___x_1698_; 
if (v_isShared_1696_ == 0)
{
v___x_1698_ = v___x_1695_;
goto v_reusejp_1697_;
}
else
{
lean_object* v_reuseFailAlloc_1699_; 
v_reuseFailAlloc_1699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1699_, 0, v_a_1693_);
v___x_1698_ = v_reuseFailAlloc_1699_;
goto v_reusejp_1697_;
}
v_reusejp_1697_:
{
return v___x_1698_;
}
}
}
}
else
{
lean_object* v_a_1701_; lean_object* v___x_1703_; uint8_t v_isShared_1704_; uint8_t v_isSharedCheck_1708_; 
lean_dec(v_a_1661_);
lean_dec(v_a_1651_);
lean_del_object(v___x_1626_);
v_a_1701_ = lean_ctor_get(v___x_1663_, 0);
v_isSharedCheck_1708_ = !lean_is_exclusive(v___x_1663_);
if (v_isSharedCheck_1708_ == 0)
{
v___x_1703_ = v___x_1663_;
v_isShared_1704_ = v_isSharedCheck_1708_;
goto v_resetjp_1702_;
}
else
{
lean_inc(v_a_1701_);
lean_dec(v___x_1663_);
v___x_1703_ = lean_box(0);
v_isShared_1704_ = v_isSharedCheck_1708_;
goto v_resetjp_1702_;
}
v_resetjp_1702_:
{
lean_object* v___x_1706_; 
if (v_isShared_1704_ == 0)
{
v___x_1706_ = v___x_1703_;
goto v_reusejp_1705_;
}
else
{
lean_object* v_reuseFailAlloc_1707_; 
v_reuseFailAlloc_1707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1707_, 0, v_a_1701_);
v___x_1706_ = v_reuseFailAlloc_1707_;
goto v_reusejp_1705_;
}
v_reusejp_1705_:
{
return v___x_1706_;
}
}
}
}
else
{
lean_object* v_a_1709_; lean_object* v___x_1711_; uint8_t v_isShared_1712_; uint8_t v_isSharedCheck_1716_; 
lean_dec(v_a_1651_);
lean_dec_ref(v___y_1644_);
lean_dec_ref(v___y_1638_);
lean_del_object(v___x_1626_);
v_a_1709_ = lean_ctor_get(v___x_1660_, 0);
v_isSharedCheck_1716_ = !lean_is_exclusive(v___x_1660_);
if (v_isSharedCheck_1716_ == 0)
{
v___x_1711_ = v___x_1660_;
v_isShared_1712_ = v_isSharedCheck_1716_;
goto v_resetjp_1710_;
}
else
{
lean_inc(v_a_1709_);
lean_dec(v___x_1660_);
v___x_1711_ = lean_box(0);
v_isShared_1712_ = v_isSharedCheck_1716_;
goto v_resetjp_1710_;
}
v_resetjp_1710_:
{
lean_object* v___x_1714_; 
if (v_isShared_1712_ == 0)
{
v___x_1714_ = v___x_1711_;
goto v_reusejp_1713_;
}
else
{
lean_object* v_reuseFailAlloc_1715_; 
v_reuseFailAlloc_1715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1715_, 0, v_a_1709_);
v___x_1714_ = v_reuseFailAlloc_1715_;
goto v_reusejp_1713_;
}
v_reusejp_1713_:
{
return v___x_1714_;
}
}
}
}
else
{
lean_object* v___x_1717_; lean_object* v___x_1718_; 
lean_dec(v_a_1657_);
v___x_1717_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__4));
v___x_1718_ = l_Lean_Compiler_LCNF_mkAuxFunDecl(v___x_1654_, v_a_1651_, v___x_1717_, v___y_1641_, v___y_1643_, v___y_1647_, v___y_1639_);
if (lean_ptr_tag(v___x_1718_) == 0)
{
lean_object* v_a_1719_; lean_object* v___x_1720_; 
v_a_1719_ = lean_ctor_get(v___x_1718_, 0);
lean_inc(v_a_1719_);
lean_dec_ref_known(v___x_1718_, 1);
v___x_1720_ = l_Lean_Compiler_LCNF_FunDecl_etaExpand(v_a_1719_, v___y_1641_, v___y_1643_, v___y_1647_, v___y_1639_);
if (lean_ptr_tag(v___x_1720_) == 0)
{
lean_object* v_a_1721_; lean_object* v_fvarId_1722_; lean_object* v___x_1723_; 
v_a_1721_ = lean_ctor_get(v___x_1720_, 0);
lean_inc(v_a_1721_);
lean_dec_ref_known(v___x_1720_, 1);
v_fvarId_1722_ = lean_ctor_get(v_a_1721_, 0);
lean_inc(v___y_1639_);
lean_inc_ref(v___y_1647_);
lean_inc(v___y_1643_);
lean_inc_ref(v___y_1641_);
lean_inc_ref(v___y_1642_);
lean_inc(v___y_1645_);
lean_inc_ref(v___y_1638_);
lean_inc(v_fvarId_1722_);
v___x_1723_ = lean_apply_9(v___y_1644_, v_fvarId_1722_, v___y_1638_, v___y_1645_, v___y_1642_, v___y_1641_, v___y_1643_, v___y_1647_, v___y_1639_, lean_box(0));
if (lean_ptr_tag(v___x_1723_) == 0)
{
lean_object* v_a_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; 
v_a_1724_ = lean_ctor_get(v___x_1723_, 0);
lean_inc(v_a_1724_);
lean_dec_ref_known(v___x_1723_, 1);
v___x_1725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1725_, 0, v_a_1721_);
v___x_1726_ = lean_unsigned_to_nat(1u);
v___x_1727_ = lean_mk_empty_array_with_capacity(v___x_1726_);
v___x_1728_ = lean_array_push(v___x_1727_, v___x_1725_);
v___x_1729_ = l_Lean_Compiler_LCNF_Simp_attachCodeDecls(v___x_1728_, v_a_1724_, v___y_1638_, v___y_1645_, v___y_1642_, v___y_1641_, v___y_1643_, v___y_1647_, v___y_1639_);
lean_dec_ref(v___y_1638_);
lean_dec_ref(v___x_1728_);
if (lean_ptr_tag(v___x_1729_) == 0)
{
lean_object* v_a_1730_; lean_object* v___x_1732_; uint8_t v_isShared_1733_; uint8_t v_isSharedCheck_1740_; 
v_a_1730_ = lean_ctor_get(v___x_1729_, 0);
v_isSharedCheck_1740_ = !lean_is_exclusive(v___x_1729_);
if (v_isSharedCheck_1740_ == 0)
{
v___x_1732_ = v___x_1729_;
v_isShared_1733_ = v_isSharedCheck_1740_;
goto v_resetjp_1731_;
}
else
{
lean_inc(v_a_1730_);
lean_dec(v___x_1729_);
v___x_1732_ = lean_box(0);
v_isShared_1733_ = v_isSharedCheck_1740_;
goto v_resetjp_1731_;
}
v_resetjp_1731_:
{
lean_object* v___x_1735_; 
if (v_isShared_1627_ == 0)
{
lean_ctor_set(v___x_1626_, 0, v_a_1730_);
v___x_1735_ = v___x_1626_;
goto v_reusejp_1734_;
}
else
{
lean_object* v_reuseFailAlloc_1739_; 
v_reuseFailAlloc_1739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1739_, 0, v_a_1730_);
v___x_1735_ = v_reuseFailAlloc_1739_;
goto v_reusejp_1734_;
}
v_reusejp_1734_:
{
lean_object* v___x_1737_; 
if (v_isShared_1733_ == 0)
{
lean_ctor_set(v___x_1732_, 0, v___x_1735_);
v___x_1737_ = v___x_1732_;
goto v_reusejp_1736_;
}
else
{
lean_object* v_reuseFailAlloc_1738_; 
v_reuseFailAlloc_1738_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1738_, 0, v___x_1735_);
v___x_1737_ = v_reuseFailAlloc_1738_;
goto v_reusejp_1736_;
}
v_reusejp_1736_:
{
return v___x_1737_;
}
}
}
}
else
{
lean_object* v_a_1741_; lean_object* v___x_1743_; uint8_t v_isShared_1744_; uint8_t v_isSharedCheck_1748_; 
lean_del_object(v___x_1626_);
v_a_1741_ = lean_ctor_get(v___x_1729_, 0);
v_isSharedCheck_1748_ = !lean_is_exclusive(v___x_1729_);
if (v_isSharedCheck_1748_ == 0)
{
v___x_1743_ = v___x_1729_;
v_isShared_1744_ = v_isSharedCheck_1748_;
goto v_resetjp_1742_;
}
else
{
lean_inc(v_a_1741_);
lean_dec(v___x_1729_);
v___x_1743_ = lean_box(0);
v_isShared_1744_ = v_isSharedCheck_1748_;
goto v_resetjp_1742_;
}
v_resetjp_1742_:
{
lean_object* v___x_1746_; 
if (v_isShared_1744_ == 0)
{
v___x_1746_ = v___x_1743_;
goto v_reusejp_1745_;
}
else
{
lean_object* v_reuseFailAlloc_1747_; 
v_reuseFailAlloc_1747_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1747_, 0, v_a_1741_);
v___x_1746_ = v_reuseFailAlloc_1747_;
goto v_reusejp_1745_;
}
v_reusejp_1745_:
{
return v___x_1746_;
}
}
}
}
else
{
lean_object* v_a_1749_; lean_object* v___x_1751_; uint8_t v_isShared_1752_; uint8_t v_isSharedCheck_1756_; 
lean_dec(v_a_1721_);
lean_dec_ref(v___y_1638_);
lean_del_object(v___x_1626_);
v_a_1749_ = lean_ctor_get(v___x_1723_, 0);
v_isSharedCheck_1756_ = !lean_is_exclusive(v___x_1723_);
if (v_isSharedCheck_1756_ == 0)
{
v___x_1751_ = v___x_1723_;
v_isShared_1752_ = v_isSharedCheck_1756_;
goto v_resetjp_1750_;
}
else
{
lean_inc(v_a_1749_);
lean_dec(v___x_1723_);
v___x_1751_ = lean_box(0);
v_isShared_1752_ = v_isSharedCheck_1756_;
goto v_resetjp_1750_;
}
v_resetjp_1750_:
{
lean_object* v___x_1754_; 
if (v_isShared_1752_ == 0)
{
v___x_1754_ = v___x_1751_;
goto v_reusejp_1753_;
}
else
{
lean_object* v_reuseFailAlloc_1755_; 
v_reuseFailAlloc_1755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1755_, 0, v_a_1749_);
v___x_1754_ = v_reuseFailAlloc_1755_;
goto v_reusejp_1753_;
}
v_reusejp_1753_:
{
return v___x_1754_;
}
}
}
}
else
{
lean_object* v_a_1757_; lean_object* v___x_1759_; uint8_t v_isShared_1760_; uint8_t v_isSharedCheck_1764_; 
lean_dec_ref(v___y_1644_);
lean_dec_ref(v___y_1638_);
lean_del_object(v___x_1626_);
v_a_1757_ = lean_ctor_get(v___x_1720_, 0);
v_isSharedCheck_1764_ = !lean_is_exclusive(v___x_1720_);
if (v_isSharedCheck_1764_ == 0)
{
v___x_1759_ = v___x_1720_;
v_isShared_1760_ = v_isSharedCheck_1764_;
goto v_resetjp_1758_;
}
else
{
lean_inc(v_a_1757_);
lean_dec(v___x_1720_);
v___x_1759_ = lean_box(0);
v_isShared_1760_ = v_isSharedCheck_1764_;
goto v_resetjp_1758_;
}
v_resetjp_1758_:
{
lean_object* v___x_1762_; 
if (v_isShared_1760_ == 0)
{
v___x_1762_ = v___x_1759_;
goto v_reusejp_1761_;
}
else
{
lean_object* v_reuseFailAlloc_1763_; 
v_reuseFailAlloc_1763_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1763_, 0, v_a_1757_);
v___x_1762_ = v_reuseFailAlloc_1763_;
goto v_reusejp_1761_;
}
v_reusejp_1761_:
{
return v___x_1762_;
}
}
}
}
else
{
lean_object* v_a_1765_; lean_object* v___x_1767_; uint8_t v_isShared_1768_; uint8_t v_isSharedCheck_1772_; 
lean_dec_ref(v___y_1644_);
lean_dec_ref(v___y_1638_);
lean_del_object(v___x_1626_);
v_a_1765_ = lean_ctor_get(v___x_1718_, 0);
v_isSharedCheck_1772_ = !lean_is_exclusive(v___x_1718_);
if (v_isSharedCheck_1772_ == 0)
{
v___x_1767_ = v___x_1718_;
v_isShared_1768_ = v_isSharedCheck_1772_;
goto v_resetjp_1766_;
}
else
{
lean_inc(v_a_1765_);
lean_dec(v___x_1718_);
v___x_1767_ = lean_box(0);
v_isShared_1768_ = v_isSharedCheck_1772_;
goto v_resetjp_1766_;
}
v_resetjp_1766_:
{
lean_object* v___x_1770_; 
if (v_isShared_1768_ == 0)
{
v___x_1770_ = v___x_1767_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v_a_1765_);
v___x_1770_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
return v___x_1770_;
}
}
}
}
}
else
{
lean_object* v_a_1773_; lean_object* v___x_1775_; uint8_t v_isShared_1776_; uint8_t v_isSharedCheck_1780_; 
lean_dec_ref(v___x_1654_);
lean_dec(v_a_1651_);
lean_dec_ref(v___y_1644_);
lean_dec_ref(v___y_1638_);
lean_del_object(v___x_1626_);
v_a_1773_ = lean_ctor_get(v___x_1656_, 0);
v_isSharedCheck_1780_ = !lean_is_exclusive(v___x_1656_);
if (v_isSharedCheck_1780_ == 0)
{
v___x_1775_ = v___x_1656_;
v_isShared_1776_ = v_isSharedCheck_1780_;
goto v_resetjp_1774_;
}
else
{
lean_inc(v_a_1773_);
lean_dec(v___x_1656_);
v___x_1775_ = lean_box(0);
v_isShared_1776_ = v_isSharedCheck_1780_;
goto v_resetjp_1774_;
}
v_resetjp_1774_:
{
lean_object* v___x_1778_; 
if (v_isShared_1776_ == 0)
{
v___x_1778_ = v___x_1775_;
goto v_reusejp_1777_;
}
else
{
lean_object* v_reuseFailAlloc_1779_; 
v_reuseFailAlloc_1779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1779_, 0, v_a_1773_);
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
else
{
lean_object* v___x_1781_; 
lean_dec(v___y_1649_);
lean_dec_ref(v___y_1644_);
lean_dec_ref(v___y_1638_);
lean_dec_ref(v___y_1637_);
lean_dec_ref(v_fType_1630_);
v___x_1781_ = l_Lean_Compiler_LCNF_CompilerM_codeBind(v___y_1640_, v_a_1651_, v___y_1648_, v___y_1641_, v___y_1643_, v___y_1647_, v___y_1639_);
if (lean_ptr_tag(v___x_1781_) == 0)
{
lean_object* v_a_1782_; lean_object* v___x_1784_; uint8_t v_isShared_1785_; uint8_t v_isSharedCheck_1792_; 
v_a_1782_ = lean_ctor_get(v___x_1781_, 0);
v_isSharedCheck_1792_ = !lean_is_exclusive(v___x_1781_);
if (v_isSharedCheck_1792_ == 0)
{
v___x_1784_ = v___x_1781_;
v_isShared_1785_ = v_isSharedCheck_1792_;
goto v_resetjp_1783_;
}
else
{
lean_inc(v_a_1782_);
lean_dec(v___x_1781_);
v___x_1784_ = lean_box(0);
v_isShared_1785_ = v_isSharedCheck_1792_;
goto v_resetjp_1783_;
}
v_resetjp_1783_:
{
lean_object* v___x_1787_; 
if (v_isShared_1627_ == 0)
{
lean_ctor_set(v___x_1626_, 0, v_a_1782_);
v___x_1787_ = v___x_1626_;
goto v_reusejp_1786_;
}
else
{
lean_object* v_reuseFailAlloc_1791_; 
v_reuseFailAlloc_1791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1791_, 0, v_a_1782_);
v___x_1787_ = v_reuseFailAlloc_1791_;
goto v_reusejp_1786_;
}
v_reusejp_1786_:
{
lean_object* v___x_1789_; 
if (v_isShared_1785_ == 0)
{
lean_ctor_set(v___x_1784_, 0, v___x_1787_);
v___x_1789_ = v___x_1784_;
goto v_reusejp_1788_;
}
else
{
lean_object* v_reuseFailAlloc_1790_; 
v_reuseFailAlloc_1790_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1790_, 0, v___x_1787_);
v___x_1789_ = v_reuseFailAlloc_1790_;
goto v_reusejp_1788_;
}
v_reusejp_1788_:
{
return v___x_1789_;
}
}
}
}
else
{
lean_object* v_a_1793_; lean_object* v___x_1795_; uint8_t v_isShared_1796_; uint8_t v_isSharedCheck_1800_; 
lean_del_object(v___x_1626_);
v_a_1793_ = lean_ctor_get(v___x_1781_, 0);
v_isSharedCheck_1800_ = !lean_is_exclusive(v___x_1781_);
if (v_isSharedCheck_1800_ == 0)
{
v___x_1795_ = v___x_1781_;
v_isShared_1796_ = v_isSharedCheck_1800_;
goto v_resetjp_1794_;
}
else
{
lean_inc(v_a_1793_);
lean_dec(v___x_1781_);
v___x_1795_ = lean_box(0);
v_isShared_1796_ = v_isSharedCheck_1800_;
goto v_resetjp_1794_;
}
v_resetjp_1794_:
{
lean_object* v___x_1798_; 
if (v_isShared_1796_ == 0)
{
v___x_1798_ = v___x_1795_;
goto v_reusejp_1797_;
}
else
{
lean_object* v_reuseFailAlloc_1799_; 
v_reuseFailAlloc_1799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1799_, 0, v_a_1793_);
v___x_1798_ = v_reuseFailAlloc_1799_;
goto v_reusejp_1797_;
}
v_reusejp_1797_:
{
return v___x_1798_;
}
}
}
}
}
else
{
lean_object* v_a_1801_; lean_object* v___x_1803_; uint8_t v_isShared_1804_; uint8_t v_isSharedCheck_1808_; 
lean_dec(v_a_1651_);
lean_dec(v___y_1649_);
lean_dec_ref(v___y_1648_);
lean_dec_ref(v___y_1644_);
lean_dec_ref(v___y_1638_);
lean_dec_ref(v___y_1637_);
lean_dec_ref(v_fType_1630_);
lean_del_object(v___x_1626_);
v_a_1801_ = lean_ctor_get(v___x_1652_, 0);
v_isSharedCheck_1808_ = !lean_is_exclusive(v___x_1652_);
if (v_isSharedCheck_1808_ == 0)
{
v___x_1803_ = v___x_1652_;
v_isShared_1804_ = v_isSharedCheck_1808_;
goto v_resetjp_1802_;
}
else
{
lean_inc(v_a_1801_);
lean_dec(v___x_1652_);
v___x_1803_ = lean_box(0);
v_isShared_1804_ = v_isSharedCheck_1808_;
goto v_resetjp_1802_;
}
v_resetjp_1802_:
{
lean_object* v___x_1806_; 
if (v_isShared_1804_ == 0)
{
v___x_1806_ = v___x_1803_;
goto v_reusejp_1805_;
}
else
{
lean_object* v_reuseFailAlloc_1807_; 
v_reuseFailAlloc_1807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1807_, 0, v_a_1801_);
v___x_1806_ = v_reuseFailAlloc_1807_;
goto v_reusejp_1805_;
}
v_reusejp_1805_:
{
return v___x_1806_;
}
}
}
}
else
{
lean_object* v_a_1809_; lean_object* v___x_1811_; uint8_t v_isShared_1812_; uint8_t v_isSharedCheck_1816_; 
lean_dec(v___y_1649_);
lean_dec_ref(v___y_1648_);
lean_dec_ref(v___y_1644_);
lean_dec_ref(v___y_1638_);
lean_dec_ref(v___y_1637_);
lean_dec_ref(v_fType_1630_);
lean_del_object(v___x_1626_);
v_a_1809_ = lean_ctor_get(v___x_1650_, 0);
v_isSharedCheck_1816_ = !lean_is_exclusive(v___x_1650_);
if (v_isSharedCheck_1816_ == 0)
{
v___x_1811_ = v___x_1650_;
v_isShared_1812_ = v_isSharedCheck_1816_;
goto v_resetjp_1810_;
}
else
{
lean_inc(v_a_1809_);
lean_dec(v___x_1650_);
v___x_1811_ = lean_box(0);
v_isShared_1812_ = v_isSharedCheck_1816_;
goto v_resetjp_1810_;
}
v_resetjp_1810_:
{
lean_object* v___x_1814_; 
if (v_isShared_1812_ == 0)
{
v___x_1814_ = v___x_1811_;
goto v_reusejp_1813_;
}
else
{
lean_object* v_reuseFailAlloc_1815_; 
v_reuseFailAlloc_1815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1815_, 0, v_a_1809_);
v___x_1814_ = v_reuseFailAlloc_1815_;
goto v_reusejp_1813_;
}
v_reusejp_1813_:
{
return v___x_1814_;
}
}
}
}
v___jp_1817_:
{
if (v___x_1635_ == 0)
{
lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; 
lean_inc_ref_n(v_args_1631_, 2);
lean_inc_ref(v_fType_1630_);
lean_inc_ref(v_value_1629_);
lean_inc_ref(v_params_1628_);
lean_dec(v_val_1624_);
v___x_1825_ = lean_unsigned_to_nat(0u);
lean_inc(v___x_1634_);
v___x_1826_ = l_Array_toSubarray___redArg(v_args_1631_, v___x_1825_, v___x_1634_);
lean_inc_ref(v___x_1826_);
v___x_1827_ = l_Subarray_copy___redArg(v___x_1826_);
v___x_1828_ = l_Lean_Compiler_LCNF_Simp_betaReduce(v_params_1628_, v_value_1629_, v___x_1827_, v___x_1635_, v___y_1818_, v___y_1819_, v___y_1820_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_);
lean_dec_ref(v_params_1628_);
if (lean_ptr_tag(v___x_1828_) == 0)
{
lean_object* v_a_1829_; uint8_t v___x_1830_; lean_object* v___x_1831_; lean_object* v___f_1832_; lean_object* v___f_1833_; uint8_t v___x_1834_; 
v_a_1829_ = lean_ctor_get(v___x_1828_, 0);
lean_inc(v_a_1829_);
lean_dec_ref_known(v___x_1828_, 1);
v___x_1830_ = 0;
v___x_1831_ = lean_box(v___x_1830_);
lean_inc_ref(v_k_1605_);
lean_inc(v_fvarId_1614_);
lean_inc(v___x_1634_);
v___f_1832_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__1___boxed), 16, 7);
lean_closure_set(v___f_1832_, 0, v___x_1634_);
lean_closure_set(v___f_1832_, 1, v___x_1633_);
lean_closure_set(v___f_1832_, 2, v_fvarId_1614_);
lean_closure_set(v___f_1832_, 3, v_k_1605_);
lean_closure_set(v___f_1832_, 4, v_args_1631_);
lean_closure_set(v___f_1832_, 5, v___x_1831_);
lean_closure_set(v___f_1832_, 6, v___x_1825_);
lean_inc_ref(v___y_1820_);
lean_inc_ref(v___y_1818_);
lean_inc_ref(v___f_1832_);
lean_inc(v___y_1819_);
v___f_1833_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__2___boxed), 10, 4);
lean_closure_set(v___f_1833_, 0, v___y_1819_);
lean_closure_set(v___f_1833_, 1, v___f_1832_);
lean_closure_set(v___f_1833_, 2, v___y_1818_);
lean_closure_set(v___f_1833_, 3, v___y_1820_);
v___x_1834_ = l_Lean_Compiler_LCNF_Code_isReturnOf___redArg(v_k_1605_, v_fvarId_1614_);
lean_dec(v_fvarId_1614_);
lean_dec_ref(v_k_1605_);
if (v___x_1834_ == 0)
{
lean_dec(v___x_1634_);
v___y_1637_ = v___x_1826_;
v___y_1638_ = v___y_1818_;
v___y_1639_ = v___y_1824_;
v___y_1640_ = v___x_1830_;
v___y_1641_ = v___y_1821_;
v___y_1642_ = v___y_1820_;
v___y_1643_ = v___y_1822_;
v___y_1644_ = v___f_1832_;
v___y_1645_ = v___y_1819_;
v___y_1646_ = v_a_1829_;
v___y_1647_ = v___y_1823_;
v___y_1648_ = v___f_1833_;
v___y_1649_ = v___x_1825_;
goto v___jp_1636_;
}
else
{
uint8_t v___x_1835_; 
v___x_1835_ = lean_nat_dec_eq(v___x_1633_, v___x_1634_);
lean_dec(v___x_1634_);
if (v___x_1835_ == 0)
{
v___y_1637_ = v___x_1826_;
v___y_1638_ = v___y_1818_;
v___y_1639_ = v___y_1824_;
v___y_1640_ = v___x_1830_;
v___y_1641_ = v___y_1821_;
v___y_1642_ = v___y_1820_;
v___y_1643_ = v___y_1822_;
v___y_1644_ = v___f_1832_;
v___y_1645_ = v___y_1819_;
v___y_1646_ = v_a_1829_;
v___y_1647_ = v___y_1823_;
v___y_1648_ = v___f_1833_;
v___y_1649_ = v___x_1825_;
goto v___jp_1636_;
}
else
{
lean_object* v___x_1836_; 
lean_dec_ref(v___f_1833_);
lean_dec_ref(v___f_1832_);
lean_dec_ref(v___x_1826_);
lean_dec_ref(v_fType_1630_);
lean_del_object(v___x_1626_);
v___x_1836_ = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_1819_);
if (lean_ptr_tag(v___x_1836_) == 0)
{
lean_object* v___x_1837_; 
lean_dec_ref_known(v___x_1836_, 1);
lean_inc_ref(v___y_1823_);
v___x_1837_ = l_Lean_Compiler_LCNF_Simp_simp(v_a_1829_, v___y_1818_, v___y_1819_, v___y_1820_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_);
lean_dec_ref(v___y_1818_);
if (lean_ptr_tag(v___x_1837_) == 0)
{
lean_object* v_a_1838_; lean_object* v___x_1840_; uint8_t v_isShared_1841_; uint8_t v_isSharedCheck_1846_; 
v_a_1838_ = lean_ctor_get(v___x_1837_, 0);
v_isSharedCheck_1846_ = !lean_is_exclusive(v___x_1837_);
if (v_isSharedCheck_1846_ == 0)
{
v___x_1840_ = v___x_1837_;
v_isShared_1841_ = v_isSharedCheck_1846_;
goto v_resetjp_1839_;
}
else
{
lean_inc(v_a_1838_);
lean_dec(v___x_1837_);
v___x_1840_ = lean_box(0);
v_isShared_1841_ = v_isSharedCheck_1846_;
goto v_resetjp_1839_;
}
v_resetjp_1839_:
{
lean_object* v___x_1842_; lean_object* v___x_1844_; 
v___x_1842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1842_, 0, v_a_1838_);
if (v_isShared_1841_ == 0)
{
lean_ctor_set(v___x_1840_, 0, v___x_1842_);
v___x_1844_ = v___x_1840_;
goto v_reusejp_1843_;
}
else
{
lean_object* v_reuseFailAlloc_1845_; 
v_reuseFailAlloc_1845_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1845_, 0, v___x_1842_);
v___x_1844_ = v_reuseFailAlloc_1845_;
goto v_reusejp_1843_;
}
v_reusejp_1843_:
{
return v___x_1844_;
}
}
}
else
{
lean_object* v_a_1847_; lean_object* v___x_1849_; uint8_t v_isShared_1850_; uint8_t v_isSharedCheck_1854_; 
v_a_1847_ = lean_ctor_get(v___x_1837_, 0);
v_isSharedCheck_1854_ = !lean_is_exclusive(v___x_1837_);
if (v_isSharedCheck_1854_ == 0)
{
v___x_1849_ = v___x_1837_;
v_isShared_1850_ = v_isSharedCheck_1854_;
goto v_resetjp_1848_;
}
else
{
lean_inc(v_a_1847_);
lean_dec(v___x_1837_);
v___x_1849_ = lean_box(0);
v_isShared_1850_ = v_isSharedCheck_1854_;
goto v_resetjp_1848_;
}
v_resetjp_1848_:
{
lean_object* v___x_1852_; 
if (v_isShared_1850_ == 0)
{
v___x_1852_ = v___x_1849_;
goto v_reusejp_1851_;
}
else
{
lean_object* v_reuseFailAlloc_1853_; 
v_reuseFailAlloc_1853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1853_, 0, v_a_1847_);
v___x_1852_ = v_reuseFailAlloc_1853_;
goto v_reusejp_1851_;
}
v_reusejp_1851_:
{
return v___x_1852_;
}
}
}
}
else
{
lean_object* v_a_1855_; lean_object* v___x_1857_; uint8_t v_isShared_1858_; uint8_t v_isSharedCheck_1862_; 
lean_dec(v_a_1829_);
lean_dec_ref(v___y_1818_);
v_a_1855_ = lean_ctor_get(v___x_1836_, 0);
v_isSharedCheck_1862_ = !lean_is_exclusive(v___x_1836_);
if (v_isSharedCheck_1862_ == 0)
{
v___x_1857_ = v___x_1836_;
v_isShared_1858_ = v_isSharedCheck_1862_;
goto v_resetjp_1856_;
}
else
{
lean_inc(v_a_1855_);
lean_dec(v___x_1836_);
v___x_1857_ = lean_box(0);
v_isShared_1858_ = v_isSharedCheck_1862_;
goto v_resetjp_1856_;
}
v_resetjp_1856_:
{
lean_object* v___x_1860_; 
if (v_isShared_1858_ == 0)
{
v___x_1860_ = v___x_1857_;
goto v_reusejp_1859_;
}
else
{
lean_object* v_reuseFailAlloc_1861_; 
v_reuseFailAlloc_1861_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1861_, 0, v_a_1855_);
v___x_1860_ = v_reuseFailAlloc_1861_;
goto v_reusejp_1859_;
}
v_reusejp_1859_:
{
return v___x_1860_;
}
}
}
}
}
}
else
{
lean_object* v_a_1863_; lean_object* v___x_1865_; uint8_t v_isShared_1866_; uint8_t v_isSharedCheck_1870_; 
lean_dec_ref(v___x_1826_);
lean_dec_ref(v___y_1818_);
lean_dec(v___x_1634_);
lean_dec_ref(v_args_1631_);
lean_dec_ref(v_fType_1630_);
lean_del_object(v___x_1626_);
lean_dec(v_fvarId_1614_);
lean_dec_ref(v_k_1605_);
v_a_1863_ = lean_ctor_get(v___x_1828_, 0);
v_isSharedCheck_1870_ = !lean_is_exclusive(v___x_1828_);
if (v_isSharedCheck_1870_ == 0)
{
v___x_1865_ = v___x_1828_;
v_isShared_1866_ = v_isSharedCheck_1870_;
goto v_resetjp_1864_;
}
else
{
lean_inc(v_a_1863_);
lean_dec(v___x_1828_);
v___x_1865_ = lean_box(0);
v_isShared_1866_ = v_isSharedCheck_1870_;
goto v_resetjp_1864_;
}
v_resetjp_1864_:
{
lean_object* v___x_1868_; 
if (v_isShared_1866_ == 0)
{
v___x_1868_ = v___x_1865_;
goto v_reusejp_1867_;
}
else
{
lean_object* v_reuseFailAlloc_1869_; 
v_reuseFailAlloc_1869_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1869_, 0, v_a_1863_);
v___x_1868_ = v_reuseFailAlloc_1869_;
goto v_reusejp_1867_;
}
v_reusejp_1867_:
{
return v___x_1868_;
}
}
}
}
else
{
lean_object* v___x_1871_; 
lean_dec(v___x_1634_);
lean_del_object(v___x_1626_);
v___x_1871_ = l_Lean_Compiler_LCNF_Simp_specializePartialApp(v_val_1624_, v___y_1818_, v___y_1819_, v___y_1820_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_);
if (lean_ptr_tag(v___x_1871_) == 0)
{
lean_object* v_a_1872_; lean_object* v_fvarId_1873_; lean_object* v___x_1874_; 
v_a_1872_ = lean_ctor_get(v___x_1871_, 0);
lean_inc(v_a_1872_);
lean_dec_ref_known(v___x_1871_, 1);
v_fvarId_1873_ = lean_ctor_get(v_a_1872_, 0);
lean_inc(v_fvarId_1873_);
v___x_1874_ = l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(v_fvarId_1614_, v_fvarId_1873_, v___y_1819_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_);
if (lean_ptr_tag(v___x_1874_) == 0)
{
lean_object* v___x_1875_; 
lean_dec_ref_known(v___x_1874_, 1);
v___x_1875_ = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_1819_);
if (lean_ptr_tag(v___x_1875_) == 0)
{
lean_object* v___x_1876_; lean_object* v___x_1877_; 
lean_dec_ref_known(v___x_1875_, 1);
v___x_1876_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1876_, 0, v_a_1872_);
lean_ctor_set(v___x_1876_, 1, v_k_1605_);
lean_inc_ref(v___y_1823_);
v___x_1877_ = l_Lean_Compiler_LCNF_Simp_simp(v___x_1876_, v___y_1818_, v___y_1819_, v___y_1820_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_);
lean_dec_ref(v___y_1818_);
if (lean_ptr_tag(v___x_1877_) == 0)
{
lean_object* v_a_1878_; lean_object* v___x_1880_; uint8_t v_isShared_1881_; uint8_t v_isSharedCheck_1886_; 
v_a_1878_ = lean_ctor_get(v___x_1877_, 0);
v_isSharedCheck_1886_ = !lean_is_exclusive(v___x_1877_);
if (v_isSharedCheck_1886_ == 0)
{
v___x_1880_ = v___x_1877_;
v_isShared_1881_ = v_isSharedCheck_1886_;
goto v_resetjp_1879_;
}
else
{
lean_inc(v_a_1878_);
lean_dec(v___x_1877_);
v___x_1880_ = lean_box(0);
v_isShared_1881_ = v_isSharedCheck_1886_;
goto v_resetjp_1879_;
}
v_resetjp_1879_:
{
lean_object* v___x_1882_; lean_object* v___x_1884_; 
v___x_1882_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1882_, 0, v_a_1878_);
if (v_isShared_1881_ == 0)
{
lean_ctor_set(v___x_1880_, 0, v___x_1882_);
v___x_1884_ = v___x_1880_;
goto v_reusejp_1883_;
}
else
{
lean_object* v_reuseFailAlloc_1885_; 
v_reuseFailAlloc_1885_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1885_, 0, v___x_1882_);
v___x_1884_ = v_reuseFailAlloc_1885_;
goto v_reusejp_1883_;
}
v_reusejp_1883_:
{
return v___x_1884_;
}
}
}
else
{
lean_object* v_a_1887_; lean_object* v___x_1889_; uint8_t v_isShared_1890_; uint8_t v_isSharedCheck_1894_; 
v_a_1887_ = lean_ctor_get(v___x_1877_, 0);
v_isSharedCheck_1894_ = !lean_is_exclusive(v___x_1877_);
if (v_isSharedCheck_1894_ == 0)
{
v___x_1889_ = v___x_1877_;
v_isShared_1890_ = v_isSharedCheck_1894_;
goto v_resetjp_1888_;
}
else
{
lean_inc(v_a_1887_);
lean_dec(v___x_1877_);
v___x_1889_ = lean_box(0);
v_isShared_1890_ = v_isSharedCheck_1894_;
goto v_resetjp_1888_;
}
v_resetjp_1888_:
{
lean_object* v___x_1892_; 
if (v_isShared_1890_ == 0)
{
v___x_1892_ = v___x_1889_;
goto v_reusejp_1891_;
}
else
{
lean_object* v_reuseFailAlloc_1893_; 
v_reuseFailAlloc_1893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1893_, 0, v_a_1887_);
v___x_1892_ = v_reuseFailAlloc_1893_;
goto v_reusejp_1891_;
}
v_reusejp_1891_:
{
return v___x_1892_;
}
}
}
}
else
{
lean_object* v_a_1895_; lean_object* v___x_1897_; uint8_t v_isShared_1898_; uint8_t v_isSharedCheck_1902_; 
lean_dec(v_a_1872_);
lean_dec_ref(v___y_1818_);
lean_dec_ref(v_k_1605_);
v_a_1895_ = lean_ctor_get(v___x_1875_, 0);
v_isSharedCheck_1902_ = !lean_is_exclusive(v___x_1875_);
if (v_isSharedCheck_1902_ == 0)
{
v___x_1897_ = v___x_1875_;
v_isShared_1898_ = v_isSharedCheck_1902_;
goto v_resetjp_1896_;
}
else
{
lean_inc(v_a_1895_);
lean_dec(v___x_1875_);
v___x_1897_ = lean_box(0);
v_isShared_1898_ = v_isSharedCheck_1902_;
goto v_resetjp_1896_;
}
v_resetjp_1896_:
{
lean_object* v___x_1900_; 
if (v_isShared_1898_ == 0)
{
v___x_1900_ = v___x_1897_;
goto v_reusejp_1899_;
}
else
{
lean_object* v_reuseFailAlloc_1901_; 
v_reuseFailAlloc_1901_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1901_, 0, v_a_1895_);
v___x_1900_ = v_reuseFailAlloc_1901_;
goto v_reusejp_1899_;
}
v_reusejp_1899_:
{
return v___x_1900_;
}
}
}
}
else
{
lean_object* v_a_1903_; lean_object* v___x_1905_; uint8_t v_isShared_1906_; uint8_t v_isSharedCheck_1910_; 
lean_dec(v_a_1872_);
lean_dec_ref(v___y_1818_);
lean_dec_ref(v_k_1605_);
v_a_1903_ = lean_ctor_get(v___x_1874_, 0);
v_isSharedCheck_1910_ = !lean_is_exclusive(v___x_1874_);
if (v_isSharedCheck_1910_ == 0)
{
v___x_1905_ = v___x_1874_;
v_isShared_1906_ = v_isSharedCheck_1910_;
goto v_resetjp_1904_;
}
else
{
lean_inc(v_a_1903_);
lean_dec(v___x_1874_);
v___x_1905_ = lean_box(0);
v_isShared_1906_ = v_isSharedCheck_1910_;
goto v_resetjp_1904_;
}
v_resetjp_1904_:
{
lean_object* v___x_1908_; 
if (v_isShared_1906_ == 0)
{
v___x_1908_ = v___x_1905_;
goto v_reusejp_1907_;
}
else
{
lean_object* v_reuseFailAlloc_1909_; 
v_reuseFailAlloc_1909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1909_, 0, v_a_1903_);
v___x_1908_ = v_reuseFailAlloc_1909_;
goto v_reusejp_1907_;
}
v_reusejp_1907_:
{
return v___x_1908_;
}
}
}
}
else
{
lean_object* v_a_1911_; lean_object* v___x_1913_; uint8_t v_isShared_1914_; uint8_t v_isSharedCheck_1918_; 
lean_dec_ref(v___y_1818_);
lean_dec(v_fvarId_1614_);
lean_dec_ref(v_k_1605_);
v_a_1911_ = lean_ctor_get(v___x_1871_, 0);
v_isSharedCheck_1918_ = !lean_is_exclusive(v___x_1871_);
if (v_isSharedCheck_1918_ == 0)
{
v___x_1913_ = v___x_1871_;
v_isShared_1914_ = v_isSharedCheck_1918_;
goto v_resetjp_1912_;
}
else
{
lean_inc(v_a_1911_);
lean_dec(v___x_1871_);
v___x_1913_ = lean_box(0);
v_isShared_1914_ = v_isSharedCheck_1918_;
goto v_resetjp_1912_;
}
v_resetjp_1912_:
{
lean_object* v___x_1916_; 
if (v_isShared_1914_ == 0)
{
v___x_1916_ = v___x_1913_;
goto v_reusejp_1915_;
}
else
{
lean_object* v_reuseFailAlloc_1917_; 
v_reuseFailAlloc_1917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1917_, 0, v_a_1911_);
v___x_1916_ = v_reuseFailAlloc_1917_;
goto v_reusejp_1915_;
}
v_reusejp_1915_:
{
return v___x_1916_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1940_; lean_object* v___x_1942_; 
lean_dec(v_a_1620_);
lean_del_object(v___x_1617_);
lean_dec(v_value_1615_);
lean_dec(v_fvarId_1614_);
lean_dec_ref(v_k_1605_);
v___x_1940_ = lean_box(0);
if (v_isShared_1623_ == 0)
{
lean_ctor_set(v___x_1622_, 0, v___x_1940_);
v___x_1942_ = v___x_1622_;
goto v_reusejp_1941_;
}
else
{
lean_object* v_reuseFailAlloc_1943_; 
v_reuseFailAlloc_1943_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1943_, 0, v___x_1940_);
v___x_1942_ = v_reuseFailAlloc_1943_;
goto v_reusejp_1941_;
}
v_reusejp_1941_:
{
return v___x_1942_;
}
}
}
}
else
{
lean_object* v_a_1945_; lean_object* v___x_1947_; uint8_t v_isShared_1948_; uint8_t v_isSharedCheck_1952_; 
lean_del_object(v___x_1617_);
lean_dec(v_value_1615_);
lean_dec(v_fvarId_1614_);
lean_dec_ref(v_k_1605_);
v_a_1945_ = lean_ctor_get(v___x_1619_, 0);
v_isSharedCheck_1952_ = !lean_is_exclusive(v___x_1619_);
if (v_isSharedCheck_1952_ == 0)
{
v___x_1947_ = v___x_1619_;
v_isShared_1948_ = v_isSharedCheck_1952_;
goto v_resetjp_1946_;
}
else
{
lean_inc(v_a_1945_);
lean_dec(v___x_1619_);
v___x_1947_ = lean_box(0);
v_isShared_1948_ = v_isSharedCheck_1952_;
goto v_resetjp_1946_;
}
v_resetjp_1946_:
{
lean_object* v___x_1950_; 
if (v_isShared_1948_ == 0)
{
v___x_1950_ = v___x_1947_;
goto v_reusejp_1949_;
}
else
{
lean_object* v_reuseFailAlloc_1951_; 
v_reuseFailAlloc_1951_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1951_, 0, v_a_1945_);
v___x_1950_ = v_reuseFailAlloc_1951_;
goto v_reusejp_1949_;
}
v_reusejp_1949_:
{
return v___x_1950_;
}
}
}
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f___closed__0(void){
_start:
{
lean_object* v___x_1956_; 
v___x_1956_ = l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
return v___x_1956_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f(lean_object* v_cases_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_, lean_object* v_a_1964_){
_start:
{
lean_object* v_typeName_1969_; lean_object* v_discr_1970_; uint8_t v___x_1971_; uint8_t v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v_subst_1975_; lean_object* v___x_1976_; 
v_typeName_1969_ = lean_ctor_get(v_cases_1957_, 0);
v_discr_1970_ = lean_ctor_get(v_cases_1957_, 2);
v___x_1971_ = 0;
v___x_1972_ = 0;
v___x_1973_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f___closed__0, &l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f___closed__0_once, _init_l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f___closed__0);
v___x_1974_ = lean_st_ref_get(v_a_1959_);
v_subst_1975_ = lean_ctor_get(v___x_1974_, 0);
lean_inc_ref(v_subst_1975_);
lean_dec(v___x_1974_);
lean_inc(v_discr_1970_);
v___x_1976_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_1975_, v_discr_1970_, v___x_1972_);
lean_dec_ref(v_subst_1975_);
if (!lean_is_scalar(v___x_1976_))
{
lean_object* v_fvarId_1977_; lean_object* v___x_1978_; 
v_fvarId_1977_ = lean_ctor_get(v___x_1976_, 0);
lean_inc(v_fvarId_1977_);
lean_dec_ref_known(v___x_1976_, 1);
v___x_1978_ = l_Lean_Compiler_LCNF_Simp_findCtor_x3f___redArg(v_fvarId_1977_, v_a_1960_, v_a_1962_, v_a_1964_);
lean_dec(v_fvarId_1977_);
if (lean_ptr_tag(v___x_1978_) == 0)
{
lean_object* v_a_1979_; lean_object* v___x_1981_; uint8_t v_isShared_1982_; uint8_t v_isSharedCheck_2207_; 
v_a_1979_ = lean_ctor_get(v___x_1978_, 0);
v_isSharedCheck_2207_ = !lean_is_exclusive(v___x_1978_);
if (v_isSharedCheck_2207_ == 0)
{
v___x_1981_ = v___x_1978_;
v_isShared_1982_ = v_isSharedCheck_2207_;
goto v_resetjp_1980_;
}
else
{
lean_inc(v_a_1979_);
lean_dec(v___x_1978_);
v___x_1981_ = lean_box(0);
v_isShared_1982_ = v_isSharedCheck_2207_;
goto v_resetjp_1980_;
}
v_resetjp_1980_:
{
if (lean_obj_tag(v_a_1979_) == 1)
{
lean_object* v_val_1983_; lean_object* v___x_1985_; uint8_t v_isShared_1986_; uint8_t v_isSharedCheck_2202_; 
v_val_1983_ = lean_ctor_get(v_a_1979_, 0);
v_isSharedCheck_2202_ = !lean_is_exclusive(v_a_1979_);
if (v_isSharedCheck_2202_ == 0)
{
v___x_1985_ = v_a_1979_;
v_isShared_1986_ = v_isSharedCheck_2202_;
goto v_resetjp_1984_;
}
else
{
lean_inc(v_val_1983_);
lean_dec(v_a_1979_);
v___x_1985_ = lean_box(0);
v_isShared_1986_ = v_isSharedCheck_2202_;
goto v_resetjp_1984_;
}
v_resetjp_1984_:
{
lean_object* v___x_1987_; lean_object* v_env_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; 
v___x_1987_ = lean_st_ref_get(v_a_1964_);
v_env_1988_ = lean_ctor_get(v___x_1987_, 0);
lean_inc_ref(v_env_1988_);
lean_dec(v___x_1987_);
v___x_1989_ = l_Lean_Compiler_LCNF_Simp_CtorInfo_getName(v_val_1983_);
v___x_1990_ = l_Lean_Environment_find_x3f(v_env_1988_, v___x_1989_, v___x_1972_);
lean_dec_ref(v_env_1988_);
if (lean_obj_tag(v___x_1990_) == 1)
{
lean_object* v_val_1991_; lean_object* v___x_1993_; uint8_t v_isShared_1994_; uint8_t v_isSharedCheck_2201_; 
v_val_1991_ = lean_ctor_get(v___x_1990_, 0);
v_isSharedCheck_2201_ = !lean_is_exclusive(v___x_1990_);
if (v_isSharedCheck_2201_ == 0)
{
v___x_1993_ = v___x_1990_;
v_isShared_1994_ = v_isSharedCheck_2201_;
goto v_resetjp_1992_;
}
else
{
lean_inc(v_val_1991_);
lean_dec(v___x_1990_);
v___x_1993_ = lean_box(0);
v_isShared_1994_ = v_isSharedCheck_2201_;
goto v_resetjp_1992_;
}
v_resetjp_1992_:
{
if (lean_obj_tag(v_val_1991_) == 6)
{
lean_object* v_val_1995_; lean_object* v___x_1997_; uint8_t v_isShared_1998_; uint8_t v_isSharedCheck_2200_; 
v_val_1995_ = lean_ctor_get(v_val_1991_, 0);
v_isSharedCheck_2200_ = !lean_is_exclusive(v_val_1991_);
if (v_isSharedCheck_2200_ == 0)
{
v___x_1997_ = v_val_1991_;
v_isShared_1998_ = v_isSharedCheck_2200_;
goto v_resetjp_1996_;
}
else
{
lean_inc(v_val_1995_);
lean_dec(v_val_1991_);
v___x_1997_ = lean_box(0);
v_isShared_1998_ = v_isSharedCheck_2200_;
goto v_resetjp_1996_;
}
v_resetjp_1996_:
{
lean_object* v_induct_1999_; uint8_t v___x_2000_; 
v_induct_1999_ = lean_ctor_get(v_val_1995_, 1);
lean_inc(v_induct_1999_);
lean_dec_ref(v_val_1995_);
v___x_2000_ = lean_name_eq(v_typeName_1969_, v_induct_1999_);
lean_dec(v_induct_1999_);
if (v___x_2000_ == 0)
{
lean_object* v___x_2001_; lean_object* v___x_2003_; 
lean_del_object(v___x_1997_);
lean_del_object(v___x_1993_);
lean_dec(v___x_1989_);
lean_del_object(v___x_1985_);
lean_dec(v_val_1983_);
lean_dec_ref(v_cases_1957_);
v___x_2001_ = lean_box(0);
if (v_isShared_1982_ == 0)
{
lean_ctor_set(v___x_1981_, 0, v___x_2001_);
v___x_2003_ = v___x_1981_;
goto v_reusejp_2002_;
}
else
{
lean_object* v_reuseFailAlloc_2004_; 
v_reuseFailAlloc_2004_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2004_, 0, v___x_2001_);
v___x_2003_ = v_reuseFailAlloc_2004_;
goto v_reusejp_2002_;
}
v_reusejp_2002_:
{
return v___x_2003_;
}
}
else
{
lean_object* v___x_2005_; lean_object* v_fst_2006_; lean_object* v_snd_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2199_; 
lean_del_object(v___x_1981_);
v___x_2005_ = l_Lean_Compiler_LCNF_Cases_extractAlt_x21(v___x_1971_, v_cases_1957_, v___x_1989_);
v_fst_2006_ = lean_ctor_get(v___x_2005_, 0);
v_snd_2007_ = lean_ctor_get(v___x_2005_, 1);
v_isSharedCheck_2199_ = !lean_is_exclusive(v___x_2005_);
if (v_isSharedCheck_2199_ == 0)
{
v___x_2009_ = v___x_2005_;
v_isShared_2010_ = v_isSharedCheck_2199_;
goto v_resetjp_2008_;
}
else
{
lean_inc(v_snd_2007_);
lean_inc(v_fst_2006_);
lean_dec(v___x_2005_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2199_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
lean_object* v___x_2012_; 
if (v_isShared_1998_ == 0)
{
lean_ctor_set_tag(v___x_1997_, 4);
lean_ctor_set(v___x_1997_, 0, v_snd_2007_);
v___x_2012_ = v___x_1997_;
goto v_reusejp_2011_;
}
else
{
lean_object* v_reuseFailAlloc_2198_; 
v_reuseFailAlloc_2198_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2198_, 0, v_snd_2007_);
v___x_2012_ = v_reuseFailAlloc_2198_;
goto v_reusejp_2011_;
}
v_reusejp_2011_:
{
lean_object* v___x_2013_; 
v___x_2013_ = l_Lean_Compiler_LCNF_eraseCode___redArg(v___x_1971_, v___x_2012_, v_a_1962_);
lean_dec_ref(v___x_2012_);
if (lean_ptr_tag(v___x_2013_) == 0)
{
lean_object* v___x_2014_; 
lean_dec_ref_known(v___x_2013_, 1);
v___x_2014_ = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v_a_1959_);
if (lean_ptr_tag(v___x_2014_) == 0)
{
lean_dec_ref_known(v___x_2014_, 1);
if (lean_obj_tag(v_fst_2006_) == 0)
{
if (lean_obj_tag(v_val_1983_) == 0)
{
lean_object* v_params_2015_; lean_object* v_code_2016_; lean_object* v_val_2017_; lean_object* v_args_2018_; lean_object* v_lower_2020_; lean_object* v_upper_2021_; lean_object* v_numParams_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; uint8_t v___x_2067_; 
lean_del_object(v___x_2009_);
lean_del_object(v___x_1985_);
v_params_2015_ = lean_ctor_get(v_fst_2006_, 1);
lean_inc_ref(v_params_2015_);
v_code_2016_ = lean_ctor_get(v_fst_2006_, 2);
lean_inc_ref(v_code_2016_);
lean_dec_ref_known(v_fst_2006_, 3);
v_val_2017_ = lean_ctor_get(v_val_1983_, 0);
lean_inc_ref(v_val_2017_);
v_args_2018_ = lean_ctor_get(v_val_1983_, 1);
lean_inc_ref(v_args_2018_);
lean_dec_ref_known(v_val_1983_, 2);
v_numParams_2064_ = lean_ctor_get(v_val_2017_, 3);
lean_inc(v_numParams_2064_);
lean_dec_ref(v_val_2017_);
v___x_2065_ = lean_unsigned_to_nat(0u);
v___x_2066_ = lean_array_get_size(v_args_2018_);
v___x_2067_ = lean_nat_dec_le(v_numParams_2064_, v___x_2065_);
if (v___x_2067_ == 0)
{
v_lower_2020_ = v_numParams_2064_;
v_upper_2021_ = v___x_2066_;
goto v___jp_2019_;
}
else
{
lean_dec(v_numParams_2064_);
v_lower_2020_ = v___x_2065_;
v_upper_2021_ = v___x_2066_;
goto v___jp_2019_;
}
v___jp_2019_:
{
lean_object* v___x_2022_; size_t v_sz_2023_; size_t v___x_2024_; lean_object* v___x_2025_; 
v___x_2022_ = l_Array_toSubarray___redArg(v_args_2018_, v_lower_2020_, v_upper_2021_);
v_sz_2023_ = lean_array_size(v_params_2015_);
v___x_2024_ = ((size_t)0ULL);
v___x_2025_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15___redArg(v_params_2015_, v_sz_2023_, v___x_2024_, v___x_2022_, v_a_1959_);
if (lean_ptr_tag(v___x_2025_) == 0)
{
lean_object* v___x_2026_; 
lean_dec_ref_known(v___x_2025_, 1);
lean_inc_ref(v_a_1963_);
v___x_2026_ = l_Lean_Compiler_LCNF_Simp_simp(v_code_2016_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_);
if (lean_ptr_tag(v___x_2026_) == 0)
{
lean_object* v_a_2027_; lean_object* v___x_2028_; 
v_a_2027_ = lean_ctor_get(v___x_2026_, 0);
lean_inc(v_a_2027_);
lean_dec_ref_known(v___x_2026_, 1);
v___x_2028_ = l_Lean_Compiler_LCNF_eraseParams___redArg(v___x_1971_, v_params_2015_, v_a_1962_);
lean_dec_ref(v_params_2015_);
if (lean_ptr_tag(v___x_2028_) == 0)
{
lean_object* v___x_2030_; uint8_t v_isShared_2031_; uint8_t v_isSharedCheck_2038_; 
v_isSharedCheck_2038_ = !lean_is_exclusive(v___x_2028_);
if (v_isSharedCheck_2038_ == 0)
{
lean_object* v_unused_2039_; 
v_unused_2039_ = lean_ctor_get(v___x_2028_, 0);
lean_dec(v_unused_2039_);
v___x_2030_ = v___x_2028_;
v_isShared_2031_ = v_isSharedCheck_2038_;
goto v_resetjp_2029_;
}
else
{
lean_dec(v___x_2028_);
v___x_2030_ = lean_box(0);
v_isShared_2031_ = v_isSharedCheck_2038_;
goto v_resetjp_2029_;
}
v_resetjp_2029_:
{
lean_object* v___x_2033_; 
if (v_isShared_1994_ == 0)
{
lean_ctor_set(v___x_1993_, 0, v_a_2027_);
v___x_2033_ = v___x_1993_;
goto v_reusejp_2032_;
}
else
{
lean_object* v_reuseFailAlloc_2037_; 
v_reuseFailAlloc_2037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2037_, 0, v_a_2027_);
v___x_2033_ = v_reuseFailAlloc_2037_;
goto v_reusejp_2032_;
}
v_reusejp_2032_:
{
lean_object* v___x_2035_; 
if (v_isShared_2031_ == 0)
{
lean_ctor_set(v___x_2030_, 0, v___x_2033_);
v___x_2035_ = v___x_2030_;
goto v_reusejp_2034_;
}
else
{
lean_object* v_reuseFailAlloc_2036_; 
v_reuseFailAlloc_2036_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2036_, 0, v___x_2033_);
v___x_2035_ = v_reuseFailAlloc_2036_;
goto v_reusejp_2034_;
}
v_reusejp_2034_:
{
return v___x_2035_;
}
}
}
}
else
{
lean_object* v_a_2040_; lean_object* v___x_2042_; uint8_t v_isShared_2043_; uint8_t v_isSharedCheck_2047_; 
lean_dec(v_a_2027_);
lean_del_object(v___x_1993_);
v_a_2040_ = lean_ctor_get(v___x_2028_, 0);
v_isSharedCheck_2047_ = !lean_is_exclusive(v___x_2028_);
if (v_isSharedCheck_2047_ == 0)
{
v___x_2042_ = v___x_2028_;
v_isShared_2043_ = v_isSharedCheck_2047_;
goto v_resetjp_2041_;
}
else
{
lean_inc(v_a_2040_);
lean_dec(v___x_2028_);
v___x_2042_ = lean_box(0);
v_isShared_2043_ = v_isSharedCheck_2047_;
goto v_resetjp_2041_;
}
v_resetjp_2041_:
{
lean_object* v___x_2045_; 
if (v_isShared_2043_ == 0)
{
v___x_2045_ = v___x_2042_;
goto v_reusejp_2044_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v_a_2040_);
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
else
{
lean_object* v_a_2048_; lean_object* v___x_2050_; uint8_t v_isShared_2051_; uint8_t v_isSharedCheck_2055_; 
lean_dec_ref(v_params_2015_);
lean_del_object(v___x_1993_);
v_a_2048_ = lean_ctor_get(v___x_2026_, 0);
v_isSharedCheck_2055_ = !lean_is_exclusive(v___x_2026_);
if (v_isSharedCheck_2055_ == 0)
{
v___x_2050_ = v___x_2026_;
v_isShared_2051_ = v_isSharedCheck_2055_;
goto v_resetjp_2049_;
}
else
{
lean_inc(v_a_2048_);
lean_dec(v___x_2026_);
v___x_2050_ = lean_box(0);
v_isShared_2051_ = v_isSharedCheck_2055_;
goto v_resetjp_2049_;
}
v_resetjp_2049_:
{
lean_object* v___x_2053_; 
if (v_isShared_2051_ == 0)
{
v___x_2053_ = v___x_2050_;
goto v_reusejp_2052_;
}
else
{
lean_object* v_reuseFailAlloc_2054_; 
v_reuseFailAlloc_2054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2054_, 0, v_a_2048_);
v___x_2053_ = v_reuseFailAlloc_2054_;
goto v_reusejp_2052_;
}
v_reusejp_2052_:
{
return v___x_2053_;
}
}
}
}
else
{
lean_object* v_a_2056_; lean_object* v___x_2058_; uint8_t v_isShared_2059_; uint8_t v_isSharedCheck_2063_; 
lean_dec_ref(v_code_2016_);
lean_dec_ref(v_params_2015_);
lean_del_object(v___x_1993_);
v_a_2056_ = lean_ctor_get(v___x_2025_, 0);
v_isSharedCheck_2063_ = !lean_is_exclusive(v___x_2025_);
if (v_isSharedCheck_2063_ == 0)
{
v___x_2058_ = v___x_2025_;
v_isShared_2059_ = v_isSharedCheck_2063_;
goto v_resetjp_2057_;
}
else
{
lean_inc(v_a_2056_);
lean_dec(v___x_2025_);
v___x_2058_ = lean_box(0);
v_isShared_2059_ = v_isSharedCheck_2063_;
goto v_resetjp_2057_;
}
v_resetjp_2057_:
{
lean_object* v___x_2061_; 
if (v_isShared_2059_ == 0)
{
v___x_2061_ = v___x_2058_;
goto v_reusejp_2060_;
}
else
{
lean_object* v_reuseFailAlloc_2062_; 
v_reuseFailAlloc_2062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2062_, 0, v_a_2056_);
v___x_2061_ = v_reuseFailAlloc_2062_;
goto v_reusejp_2060_;
}
v_reusejp_2060_:
{
return v___x_2061_;
}
}
}
}
}
else
{
lean_object* v_params_2068_; lean_object* v_code_2069_; lean_object* v_n_2070_; lean_object* v___x_2072_; uint8_t v_isShared_2073_; uint8_t v_isSharedCheck_2160_; 
v_params_2068_ = lean_ctor_get(v_fst_2006_, 1);
lean_inc_ref(v_params_2068_);
v_code_2069_ = lean_ctor_get(v_fst_2006_, 2);
lean_inc_ref(v_code_2069_);
lean_dec_ref_known(v_fst_2006_, 3);
v_n_2070_ = lean_ctor_get(v_val_1983_, 0);
v_isSharedCheck_2160_ = !lean_is_exclusive(v_val_1983_);
if (v_isSharedCheck_2160_ == 0)
{
v___x_2072_ = v_val_1983_;
v_isShared_2073_ = v_isSharedCheck_2160_;
goto v_resetjp_2071_;
}
else
{
lean_inc(v_n_2070_);
lean_dec(v_val_1983_);
v___x_2072_ = lean_box(0);
v_isShared_2073_ = v_isSharedCheck_2160_;
goto v_resetjp_2071_;
}
v_resetjp_2071_:
{
lean_object* v_zero_2074_; uint8_t v_isZero_2075_; 
v_zero_2074_ = lean_unsigned_to_nat(0u);
v_isZero_2075_ = lean_nat_dec_eq(v_n_2070_, v_zero_2074_);
if (v_isZero_2075_ == 1)
{
lean_object* v___x_2076_; 
lean_del_object(v___x_2072_);
lean_dec(v_n_2070_);
lean_dec_ref(v_params_2068_);
lean_del_object(v___x_2009_);
lean_del_object(v___x_1985_);
lean_inc_ref(v_a_1963_);
v___x_2076_ = l_Lean_Compiler_LCNF_Simp_simp(v_code_2069_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_);
if (lean_ptr_tag(v___x_2076_) == 0)
{
lean_object* v_a_2077_; lean_object* v___x_2079_; uint8_t v_isShared_2080_; uint8_t v_isSharedCheck_2087_; 
v_a_2077_ = lean_ctor_get(v___x_2076_, 0);
v_isSharedCheck_2087_ = !lean_is_exclusive(v___x_2076_);
if (v_isSharedCheck_2087_ == 0)
{
v___x_2079_ = v___x_2076_;
v_isShared_2080_ = v_isSharedCheck_2087_;
goto v_resetjp_2078_;
}
else
{
lean_inc(v_a_2077_);
lean_dec(v___x_2076_);
v___x_2079_ = lean_box(0);
v_isShared_2080_ = v_isSharedCheck_2087_;
goto v_resetjp_2078_;
}
v_resetjp_2078_:
{
lean_object* v___x_2082_; 
if (v_isShared_1994_ == 0)
{
lean_ctor_set(v___x_1993_, 0, v_a_2077_);
v___x_2082_ = v___x_1993_;
goto v_reusejp_2081_;
}
else
{
lean_object* v_reuseFailAlloc_2086_; 
v_reuseFailAlloc_2086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2086_, 0, v_a_2077_);
v___x_2082_ = v_reuseFailAlloc_2086_;
goto v_reusejp_2081_;
}
v_reusejp_2081_:
{
lean_object* v___x_2084_; 
if (v_isShared_2080_ == 0)
{
lean_ctor_set(v___x_2079_, 0, v___x_2082_);
v___x_2084_ = v___x_2079_;
goto v_reusejp_2083_;
}
else
{
lean_object* v_reuseFailAlloc_2085_; 
v_reuseFailAlloc_2085_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2085_, 0, v___x_2082_);
v___x_2084_ = v_reuseFailAlloc_2085_;
goto v_reusejp_2083_;
}
v_reusejp_2083_:
{
return v___x_2084_;
}
}
}
}
else
{
lean_object* v_a_2088_; lean_object* v___x_2090_; uint8_t v_isShared_2091_; uint8_t v_isSharedCheck_2095_; 
lean_del_object(v___x_1993_);
v_a_2088_ = lean_ctor_get(v___x_2076_, 0);
v_isSharedCheck_2095_ = !lean_is_exclusive(v___x_2076_);
if (v_isSharedCheck_2095_ == 0)
{
v___x_2090_ = v___x_2076_;
v_isShared_2091_ = v_isSharedCheck_2095_;
goto v_resetjp_2089_;
}
else
{
lean_inc(v_a_2088_);
lean_dec(v___x_2076_);
v___x_2090_ = lean_box(0);
v_isShared_2091_ = v_isSharedCheck_2095_;
goto v_resetjp_2089_;
}
v_resetjp_2089_:
{
lean_object* v___x_2093_; 
if (v_isShared_2091_ == 0)
{
v___x_2093_ = v___x_2090_;
goto v_reusejp_2092_;
}
else
{
lean_object* v_reuseFailAlloc_2094_; 
v_reuseFailAlloc_2094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2094_, 0, v_a_2088_);
v___x_2093_ = v_reuseFailAlloc_2094_;
goto v_reusejp_2092_;
}
v_reusejp_2092_:
{
return v___x_2093_;
}
}
}
}
else
{
lean_object* v_one_2096_; lean_object* v_n_2097_; lean_object* v___x_2099_; 
v_one_2096_ = lean_unsigned_to_nat(1u);
v_n_2097_ = lean_nat_sub(v_n_2070_, v_one_2096_);
lean_dec(v_n_2070_);
if (v_isShared_2073_ == 0)
{
lean_ctor_set_tag(v___x_2072_, 0);
lean_ctor_set(v___x_2072_, 0, v_n_2097_);
v___x_2099_ = v___x_2072_;
goto v_reusejp_2098_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v_n_2097_);
v___x_2099_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2098_;
}
v_reusejp_2098_:
{
lean_object* v___x_2101_; 
if (v_isShared_1986_ == 0)
{
lean_ctor_set_tag(v___x_1985_, 0);
lean_ctor_set(v___x_1985_, 0, v___x_2099_);
v___x_2101_ = v___x_1985_;
goto v_reusejp_2100_;
}
else
{
lean_object* v_reuseFailAlloc_2158_; 
v_reuseFailAlloc_2158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2158_, 0, v___x_2099_);
v___x_2101_ = v_reuseFailAlloc_2158_;
goto v_reusejp_2100_;
}
v_reusejp_2100_:
{
lean_object* v___x_2102_; lean_object* v___x_2103_; 
v___x_2102_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__1));
v___x_2103_ = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_1971_, v___x_2101_, v___x_2102_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_);
if (lean_ptr_tag(v___x_2103_) == 0)
{
lean_object* v_a_2104_; lean_object* v___x_2105_; lean_object* v_fvarId_2106_; lean_object* v_fvarId_2107_; lean_object* v___x_2108_; 
v_a_2104_ = lean_ctor_get(v___x_2103_, 0);
lean_inc(v_a_2104_);
lean_dec_ref_known(v___x_2103_, 1);
v___x_2105_ = lean_array_get_borrowed(v___x_1973_, v_params_2068_, v_zero_2074_);
v_fvarId_2106_ = lean_ctor_get(v___x_2105_, 0);
v_fvarId_2107_ = lean_ctor_get(v_a_2104_, 0);
lean_inc(v_fvarId_2107_);
lean_inc(v_fvarId_2106_);
v___x_2108_ = l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(v_fvarId_2106_, v_fvarId_2107_, v_a_1959_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_);
if (lean_ptr_tag(v___x_2108_) == 0)
{
lean_object* v___x_2109_; 
lean_dec_ref_known(v___x_2108_, 1);
lean_inc_ref(v_a_1963_);
v___x_2109_ = l_Lean_Compiler_LCNF_Simp_simp(v_code_2069_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_);
if (lean_ptr_tag(v___x_2109_) == 0)
{
lean_object* v_a_2110_; lean_object* v___x_2111_; 
v_a_2110_ = lean_ctor_get(v___x_2109_, 0);
lean_inc(v_a_2110_);
lean_dec_ref_known(v___x_2109_, 1);
v___x_2111_ = l_Lean_Compiler_LCNF_eraseParams___redArg(v___x_1971_, v_params_2068_, v_a_1962_);
lean_dec_ref(v_params_2068_);
if (lean_ptr_tag(v___x_2111_) == 0)
{
lean_object* v___x_2113_; uint8_t v_isShared_2114_; uint8_t v_isSharedCheck_2124_; 
v_isSharedCheck_2124_ = !lean_is_exclusive(v___x_2111_);
if (v_isSharedCheck_2124_ == 0)
{
lean_object* v_unused_2125_; 
v_unused_2125_ = lean_ctor_get(v___x_2111_, 0);
lean_dec(v_unused_2125_);
v___x_2113_ = v___x_2111_;
v_isShared_2114_ = v_isSharedCheck_2124_;
goto v_resetjp_2112_;
}
else
{
lean_dec(v___x_2111_);
v___x_2113_ = lean_box(0);
v_isShared_2114_ = v_isSharedCheck_2124_;
goto v_resetjp_2112_;
}
v_resetjp_2112_:
{
lean_object* v___x_2116_; 
if (v_isShared_2010_ == 0)
{
lean_ctor_set(v___x_2009_, 1, v_a_2110_);
lean_ctor_set(v___x_2009_, 0, v_a_2104_);
v___x_2116_ = v___x_2009_;
goto v_reusejp_2115_;
}
else
{
lean_object* v_reuseFailAlloc_2123_; 
v_reuseFailAlloc_2123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2123_, 0, v_a_2104_);
lean_ctor_set(v_reuseFailAlloc_2123_, 1, v_a_2110_);
v___x_2116_ = v_reuseFailAlloc_2123_;
goto v_reusejp_2115_;
}
v_reusejp_2115_:
{
lean_object* v___x_2118_; 
if (v_isShared_1994_ == 0)
{
lean_ctor_set(v___x_1993_, 0, v___x_2116_);
v___x_2118_ = v___x_1993_;
goto v_reusejp_2117_;
}
else
{
lean_object* v_reuseFailAlloc_2122_; 
v_reuseFailAlloc_2122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2122_, 0, v___x_2116_);
v___x_2118_ = v_reuseFailAlloc_2122_;
goto v_reusejp_2117_;
}
v_reusejp_2117_:
{
lean_object* v___x_2120_; 
if (v_isShared_2114_ == 0)
{
lean_ctor_set(v___x_2113_, 0, v___x_2118_);
v___x_2120_ = v___x_2113_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2121_; 
v_reuseFailAlloc_2121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2121_, 0, v___x_2118_);
v___x_2120_ = v_reuseFailAlloc_2121_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
return v___x_2120_;
}
}
}
}
}
else
{
lean_object* v_a_2126_; lean_object* v___x_2128_; uint8_t v_isShared_2129_; uint8_t v_isSharedCheck_2133_; 
lean_dec(v_a_2110_);
lean_dec(v_a_2104_);
lean_del_object(v___x_2009_);
lean_del_object(v___x_1993_);
v_a_2126_ = lean_ctor_get(v___x_2111_, 0);
v_isSharedCheck_2133_ = !lean_is_exclusive(v___x_2111_);
if (v_isSharedCheck_2133_ == 0)
{
v___x_2128_ = v___x_2111_;
v_isShared_2129_ = v_isSharedCheck_2133_;
goto v_resetjp_2127_;
}
else
{
lean_inc(v_a_2126_);
lean_dec(v___x_2111_);
v___x_2128_ = lean_box(0);
v_isShared_2129_ = v_isSharedCheck_2133_;
goto v_resetjp_2127_;
}
v_resetjp_2127_:
{
lean_object* v___x_2131_; 
if (v_isShared_2129_ == 0)
{
v___x_2131_ = v___x_2128_;
goto v_reusejp_2130_;
}
else
{
lean_object* v_reuseFailAlloc_2132_; 
v_reuseFailAlloc_2132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2132_, 0, v_a_2126_);
v___x_2131_ = v_reuseFailAlloc_2132_;
goto v_reusejp_2130_;
}
v_reusejp_2130_:
{
return v___x_2131_;
}
}
}
}
else
{
lean_object* v_a_2134_; lean_object* v___x_2136_; uint8_t v_isShared_2137_; uint8_t v_isSharedCheck_2141_; 
lean_dec(v_a_2104_);
lean_dec_ref(v_params_2068_);
lean_del_object(v___x_2009_);
lean_del_object(v___x_1993_);
v_a_2134_ = lean_ctor_get(v___x_2109_, 0);
v_isSharedCheck_2141_ = !lean_is_exclusive(v___x_2109_);
if (v_isSharedCheck_2141_ == 0)
{
v___x_2136_ = v___x_2109_;
v_isShared_2137_ = v_isSharedCheck_2141_;
goto v_resetjp_2135_;
}
else
{
lean_inc(v_a_2134_);
lean_dec(v___x_2109_);
v___x_2136_ = lean_box(0);
v_isShared_2137_ = v_isSharedCheck_2141_;
goto v_resetjp_2135_;
}
v_resetjp_2135_:
{
lean_object* v___x_2139_; 
if (v_isShared_2137_ == 0)
{
v___x_2139_ = v___x_2136_;
goto v_reusejp_2138_;
}
else
{
lean_object* v_reuseFailAlloc_2140_; 
v_reuseFailAlloc_2140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2140_, 0, v_a_2134_);
v___x_2139_ = v_reuseFailAlloc_2140_;
goto v_reusejp_2138_;
}
v_reusejp_2138_:
{
return v___x_2139_;
}
}
}
}
else
{
lean_object* v_a_2142_; lean_object* v___x_2144_; uint8_t v_isShared_2145_; uint8_t v_isSharedCheck_2149_; 
lean_dec(v_a_2104_);
lean_dec_ref(v_code_2069_);
lean_dec_ref(v_params_2068_);
lean_del_object(v___x_2009_);
lean_del_object(v___x_1993_);
v_a_2142_ = lean_ctor_get(v___x_2108_, 0);
v_isSharedCheck_2149_ = !lean_is_exclusive(v___x_2108_);
if (v_isSharedCheck_2149_ == 0)
{
v___x_2144_ = v___x_2108_;
v_isShared_2145_ = v_isSharedCheck_2149_;
goto v_resetjp_2143_;
}
else
{
lean_inc(v_a_2142_);
lean_dec(v___x_2108_);
v___x_2144_ = lean_box(0);
v_isShared_2145_ = v_isSharedCheck_2149_;
goto v_resetjp_2143_;
}
v_resetjp_2143_:
{
lean_object* v___x_2147_; 
if (v_isShared_2145_ == 0)
{
v___x_2147_ = v___x_2144_;
goto v_reusejp_2146_;
}
else
{
lean_object* v_reuseFailAlloc_2148_; 
v_reuseFailAlloc_2148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2148_, 0, v_a_2142_);
v___x_2147_ = v_reuseFailAlloc_2148_;
goto v_reusejp_2146_;
}
v_reusejp_2146_:
{
return v___x_2147_;
}
}
}
}
else
{
lean_object* v_a_2150_; lean_object* v___x_2152_; uint8_t v_isShared_2153_; uint8_t v_isSharedCheck_2157_; 
lean_dec_ref(v_code_2069_);
lean_dec_ref(v_params_2068_);
lean_del_object(v___x_2009_);
lean_del_object(v___x_1993_);
v_a_2150_ = lean_ctor_get(v___x_2103_, 0);
v_isSharedCheck_2157_ = !lean_is_exclusive(v___x_2103_);
if (v_isSharedCheck_2157_ == 0)
{
v___x_2152_ = v___x_2103_;
v_isShared_2153_ = v_isSharedCheck_2157_;
goto v_resetjp_2151_;
}
else
{
lean_inc(v_a_2150_);
lean_dec(v___x_2103_);
v___x_2152_ = lean_box(0);
v_isShared_2153_ = v_isSharedCheck_2157_;
goto v_resetjp_2151_;
}
v_resetjp_2151_:
{
lean_object* v___x_2155_; 
if (v_isShared_2153_ == 0)
{
v___x_2155_ = v___x_2152_;
goto v_reusejp_2154_;
}
else
{
lean_object* v_reuseFailAlloc_2156_; 
v_reuseFailAlloc_2156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2156_, 0, v_a_2150_);
v___x_2155_ = v_reuseFailAlloc_2156_;
goto v_reusejp_2154_;
}
v_reusejp_2154_:
{
return v___x_2155_;
}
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
lean_object* v_code_2161_; lean_object* v___x_2162_; 
lean_del_object(v___x_2009_);
lean_del_object(v___x_1985_);
lean_dec(v_val_1983_);
v_code_2161_ = lean_ctor_get(v_fst_2006_, 0);
lean_inc_ref(v_code_2161_);
lean_dec_ref_known(v_fst_2006_, 1);
lean_inc_ref(v_a_1963_);
v___x_2162_ = l_Lean_Compiler_LCNF_Simp_simp(v_code_2161_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_);
if (lean_ptr_tag(v___x_2162_) == 0)
{
lean_object* v_a_2163_; lean_object* v___x_2165_; uint8_t v_isShared_2166_; uint8_t v_isSharedCheck_2173_; 
v_a_2163_ = lean_ctor_get(v___x_2162_, 0);
v_isSharedCheck_2173_ = !lean_is_exclusive(v___x_2162_);
if (v_isSharedCheck_2173_ == 0)
{
v___x_2165_ = v___x_2162_;
v_isShared_2166_ = v_isSharedCheck_2173_;
goto v_resetjp_2164_;
}
else
{
lean_inc(v_a_2163_);
lean_dec(v___x_2162_);
v___x_2165_ = lean_box(0);
v_isShared_2166_ = v_isSharedCheck_2173_;
goto v_resetjp_2164_;
}
v_resetjp_2164_:
{
lean_object* v___x_2168_; 
if (v_isShared_1994_ == 0)
{
lean_ctor_set(v___x_1993_, 0, v_a_2163_);
v___x_2168_ = v___x_1993_;
goto v_reusejp_2167_;
}
else
{
lean_object* v_reuseFailAlloc_2172_; 
v_reuseFailAlloc_2172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2172_, 0, v_a_2163_);
v___x_2168_ = v_reuseFailAlloc_2172_;
goto v_reusejp_2167_;
}
v_reusejp_2167_:
{
lean_object* v___x_2170_; 
if (v_isShared_2166_ == 0)
{
lean_ctor_set(v___x_2165_, 0, v___x_2168_);
v___x_2170_ = v___x_2165_;
goto v_reusejp_2169_;
}
else
{
lean_object* v_reuseFailAlloc_2171_; 
v_reuseFailAlloc_2171_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2171_, 0, v___x_2168_);
v___x_2170_ = v_reuseFailAlloc_2171_;
goto v_reusejp_2169_;
}
v_reusejp_2169_:
{
return v___x_2170_;
}
}
}
}
else
{
lean_object* v_a_2174_; lean_object* v___x_2176_; uint8_t v_isShared_2177_; uint8_t v_isSharedCheck_2181_; 
lean_del_object(v___x_1993_);
v_a_2174_ = lean_ctor_get(v___x_2162_, 0);
v_isSharedCheck_2181_ = !lean_is_exclusive(v___x_2162_);
if (v_isSharedCheck_2181_ == 0)
{
v___x_2176_ = v___x_2162_;
v_isShared_2177_ = v_isSharedCheck_2181_;
goto v_resetjp_2175_;
}
else
{
lean_inc(v_a_2174_);
lean_dec(v___x_2162_);
v___x_2176_ = lean_box(0);
v_isShared_2177_ = v_isSharedCheck_2181_;
goto v_resetjp_2175_;
}
v_resetjp_2175_:
{
lean_object* v___x_2179_; 
if (v_isShared_2177_ == 0)
{
v___x_2179_ = v___x_2176_;
goto v_reusejp_2178_;
}
else
{
lean_object* v_reuseFailAlloc_2180_; 
v_reuseFailAlloc_2180_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2180_, 0, v_a_2174_);
v___x_2179_ = v_reuseFailAlloc_2180_;
goto v_reusejp_2178_;
}
v_reusejp_2178_:
{
return v___x_2179_;
}
}
}
}
}
else
{
lean_object* v_a_2182_; lean_object* v___x_2184_; uint8_t v_isShared_2185_; uint8_t v_isSharedCheck_2189_; 
lean_del_object(v___x_2009_);
lean_dec(v_fst_2006_);
lean_del_object(v___x_1993_);
lean_del_object(v___x_1985_);
lean_dec(v_val_1983_);
v_a_2182_ = lean_ctor_get(v___x_2014_, 0);
v_isSharedCheck_2189_ = !lean_is_exclusive(v___x_2014_);
if (v_isSharedCheck_2189_ == 0)
{
v___x_2184_ = v___x_2014_;
v_isShared_2185_ = v_isSharedCheck_2189_;
goto v_resetjp_2183_;
}
else
{
lean_inc(v_a_2182_);
lean_dec(v___x_2014_);
v___x_2184_ = lean_box(0);
v_isShared_2185_ = v_isSharedCheck_2189_;
goto v_resetjp_2183_;
}
v_resetjp_2183_:
{
lean_object* v___x_2187_; 
if (v_isShared_2185_ == 0)
{
v___x_2187_ = v___x_2184_;
goto v_reusejp_2186_;
}
else
{
lean_object* v_reuseFailAlloc_2188_; 
v_reuseFailAlloc_2188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2188_, 0, v_a_2182_);
v___x_2187_ = v_reuseFailAlloc_2188_;
goto v_reusejp_2186_;
}
v_reusejp_2186_:
{
return v___x_2187_;
}
}
}
}
else
{
lean_object* v_a_2190_; lean_object* v___x_2192_; uint8_t v_isShared_2193_; uint8_t v_isSharedCheck_2197_; 
lean_del_object(v___x_2009_);
lean_dec(v_fst_2006_);
lean_del_object(v___x_1993_);
lean_del_object(v___x_1985_);
lean_dec(v_val_1983_);
v_a_2190_ = lean_ctor_get(v___x_2013_, 0);
v_isSharedCheck_2197_ = !lean_is_exclusive(v___x_2013_);
if (v_isSharedCheck_2197_ == 0)
{
v___x_2192_ = v___x_2013_;
v_isShared_2193_ = v_isSharedCheck_2197_;
goto v_resetjp_2191_;
}
else
{
lean_inc(v_a_2190_);
lean_dec(v___x_2013_);
v___x_2192_ = lean_box(0);
v_isShared_2193_ = v_isSharedCheck_2197_;
goto v_resetjp_2191_;
}
v_resetjp_2191_:
{
lean_object* v___x_2195_; 
if (v_isShared_2193_ == 0)
{
v___x_2195_ = v___x_2192_;
goto v_reusejp_2194_;
}
else
{
lean_object* v_reuseFailAlloc_2196_; 
v_reuseFailAlloc_2196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2196_, 0, v_a_2190_);
v___x_2195_ = v_reuseFailAlloc_2196_;
goto v_reusejp_2194_;
}
v_reusejp_2194_:
{
return v___x_2195_;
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
lean_del_object(v___x_1993_);
lean_dec(v_val_1991_);
lean_dec(v___x_1989_);
lean_del_object(v___x_1985_);
lean_dec(v_val_1983_);
lean_del_object(v___x_1981_);
lean_dec_ref(v_cases_1957_);
goto v___jp_1966_;
}
}
}
else
{
lean_dec(v___x_1990_);
lean_dec(v___x_1989_);
lean_del_object(v___x_1985_);
lean_dec(v_val_1983_);
lean_del_object(v___x_1981_);
lean_dec_ref(v_cases_1957_);
goto v___jp_1966_;
}
}
}
else
{
lean_object* v___x_2203_; lean_object* v___x_2205_; 
lean_dec(v_a_1979_);
lean_dec_ref(v_cases_1957_);
v___x_2203_ = lean_box(0);
if (v_isShared_1982_ == 0)
{
lean_ctor_set(v___x_1981_, 0, v___x_2203_);
v___x_2205_ = v___x_1981_;
goto v_reusejp_2204_;
}
else
{
lean_object* v_reuseFailAlloc_2206_; 
v_reuseFailAlloc_2206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2206_, 0, v___x_2203_);
v___x_2205_ = v_reuseFailAlloc_2206_;
goto v_reusejp_2204_;
}
v_reusejp_2204_:
{
return v___x_2205_;
}
}
}
}
else
{
lean_object* v_a_2208_; lean_object* v___x_2210_; uint8_t v_isShared_2211_; uint8_t v_isSharedCheck_2215_; 
lean_dec_ref(v_cases_1957_);
v_a_2208_ = lean_ctor_get(v___x_1978_, 0);
v_isSharedCheck_2215_ = !lean_is_exclusive(v___x_1978_);
if (v_isSharedCheck_2215_ == 0)
{
v___x_2210_ = v___x_1978_;
v_isShared_2211_ = v_isSharedCheck_2215_;
goto v_resetjp_2209_;
}
else
{
lean_inc(v_a_2208_);
lean_dec(v___x_1978_);
v___x_2210_ = lean_box(0);
v_isShared_2211_ = v_isSharedCheck_2215_;
goto v_resetjp_2209_;
}
v_resetjp_2209_:
{
lean_object* v___x_2213_; 
if (v_isShared_2211_ == 0)
{
v___x_2213_ = v___x_2210_;
goto v_reusejp_2212_;
}
else
{
lean_object* v_reuseFailAlloc_2214_; 
v_reuseFailAlloc_2214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2214_, 0, v_a_2208_);
v___x_2213_ = v_reuseFailAlloc_2214_;
goto v_reusejp_2212_;
}
v_reusejp_2212_:
{
return v___x_2213_;
}
}
}
}
else
{
lean_object* v___x_2216_; 
lean_dec_ref(v_cases_1957_);
v___x_2216_ = l_Lean_Compiler_LCNF_mkReturnErased(v___x_1971_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_);
if (lean_ptr_tag(v___x_2216_) == 0)
{
lean_object* v_a_2217_; lean_object* v___x_2219_; uint8_t v_isShared_2220_; uint8_t v_isSharedCheck_2225_; 
v_a_2217_ = lean_ctor_get(v___x_2216_, 0);
v_isSharedCheck_2225_ = !lean_is_exclusive(v___x_2216_);
if (v_isSharedCheck_2225_ == 0)
{
v___x_2219_ = v___x_2216_;
v_isShared_2220_ = v_isSharedCheck_2225_;
goto v_resetjp_2218_;
}
else
{
lean_inc(v_a_2217_);
lean_dec(v___x_2216_);
v___x_2219_ = lean_box(0);
v_isShared_2220_ = v_isSharedCheck_2225_;
goto v_resetjp_2218_;
}
v_resetjp_2218_:
{
lean_object* v___x_2221_; lean_object* v___x_2223_; 
v___x_2221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2221_, 0, v_a_2217_);
if (v_isShared_2220_ == 0)
{
lean_ctor_set(v___x_2219_, 0, v___x_2221_);
v___x_2223_ = v___x_2219_;
goto v_reusejp_2222_;
}
else
{
lean_object* v_reuseFailAlloc_2224_; 
v_reuseFailAlloc_2224_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2224_, 0, v___x_2221_);
v___x_2223_ = v_reuseFailAlloc_2224_;
goto v_reusejp_2222_;
}
v_reusejp_2222_:
{
return v___x_2223_;
}
}
}
else
{
lean_object* v_a_2226_; lean_object* v___x_2228_; uint8_t v_isShared_2229_; uint8_t v_isSharedCheck_2233_; 
v_a_2226_ = lean_ctor_get(v___x_2216_, 0);
v_isSharedCheck_2233_ = !lean_is_exclusive(v___x_2216_);
if (v_isSharedCheck_2233_ == 0)
{
v___x_2228_ = v___x_2216_;
v_isShared_2229_ = v_isSharedCheck_2233_;
goto v_resetjp_2227_;
}
else
{
lean_inc(v_a_2226_);
lean_dec(v___x_2216_);
v___x_2228_ = lean_box(0);
v_isShared_2229_ = v_isSharedCheck_2233_;
goto v_resetjp_2227_;
}
v_resetjp_2227_:
{
lean_object* v___x_2231_; 
if (v_isShared_2229_ == 0)
{
v___x_2231_ = v___x_2228_;
goto v_reusejp_2230_;
}
else
{
lean_object* v_reuseFailAlloc_2232_; 
v_reuseFailAlloc_2232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2232_, 0, v_a_2226_);
v___x_2231_ = v_reuseFailAlloc_2232_;
goto v_reusejp_2230_;
}
v_reusejp_2230_:
{
return v___x_2231_;
}
}
}
}
v___jp_1966_:
{
lean_object* v___x_1967_; lean_object* v___x_1968_; 
v___x_1967_ = lean_box(0);
v___x_1968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1968_, 0, v___x_1967_);
return v___x_1968_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Simp_simp_spec__8(lean_object* v_fvarId_2234_, lean_object* v_i_2235_, lean_object* v_as_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_){
_start:
{
lean_object* v___x_2245_; uint8_t v___x_2246_; 
v___x_2245_ = lean_array_get_size(v_as_2236_);
v___x_2246_ = lean_nat_dec_lt(v_i_2235_, v___x_2245_);
if (v___x_2246_ == 0)
{
lean_object* v___x_2247_; 
lean_dec(v_i_2235_);
lean_dec(v_fvarId_2234_);
v___x_2247_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2247_, 0, v_as_2236_);
return v___x_2247_;
}
else
{
lean_object* v_a_2248_; lean_object* v_a_2250_; 
v_a_2248_ = lean_array_fget_borrowed(v_as_2236_, v_i_2235_);
if (lean_obj_tag(v_a_2248_) == 0)
{
lean_object* v_ctorName_2261_; lean_object* v_params_2262_; lean_object* v_code_2263_; uint8_t v___x_2286_; uint8_t v_a_2288_; lean_object* v___x_2319_; lean_object* v___x_2320_; uint8_t v___x_2321_; 
v_ctorName_2261_ = lean_ctor_get(v_a_2248_, 0);
v_params_2262_ = lean_ctor_get(v_a_2248_, 1);
v_code_2263_ = lean_ctor_get(v_a_2248_, 2);
v___x_2286_ = 0;
v___x_2319_ = lean_unsigned_to_nat(0u);
v___x_2320_ = lean_array_get_size(v_params_2262_);
v___x_2321_ = lean_nat_dec_lt(v___x_2319_, v___x_2320_);
if (v___x_2321_ == 0)
{
v_a_2288_ = v___x_2321_;
goto v___jp_2287_;
}
else
{
if (v___x_2321_ == 0)
{
v_a_2288_ = v___x_2321_;
goto v___jp_2287_;
}
else
{
size_t v___x_2322_; size_t v___x_2323_; lean_object* v___x_2324_; 
v___x_2322_ = ((size_t)0ULL);
v___x_2323_ = lean_usize_of_nat(v___x_2320_);
v___x_2324_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7___redArg(v_params_2262_, v___x_2322_, v___x_2323_, v___y_2243_);
if (lean_ptr_tag(v___x_2324_) == 0)
{
lean_object* v_a_2325_; uint8_t v___x_2326_; 
v_a_2325_ = lean_ctor_get(v___x_2324_, 0);
lean_inc(v_a_2325_);
lean_dec_ref_known(v___x_2324_, 1);
v___x_2326_ = lean_unbox(v_a_2325_);
lean_dec(v_a_2325_);
v_a_2288_ = v___x_2326_;
goto v___jp_2287_;
}
else
{
lean_object* v_a_2327_; lean_object* v___x_2329_; uint8_t v_isShared_2330_; uint8_t v_isSharedCheck_2334_; 
lean_dec_ref(v_as_2236_);
lean_dec(v_i_2235_);
lean_dec(v_fvarId_2234_);
v_a_2327_ = lean_ctor_get(v___x_2324_, 0);
v_isSharedCheck_2334_ = !lean_is_exclusive(v___x_2324_);
if (v_isSharedCheck_2334_ == 0)
{
v___x_2329_ = v___x_2324_;
v_isShared_2330_ = v_isSharedCheck_2334_;
goto v_resetjp_2328_;
}
else
{
lean_inc(v_a_2327_);
lean_dec(v___x_2324_);
v___x_2329_ = lean_box(0);
v_isShared_2330_ = v_isSharedCheck_2334_;
goto v_resetjp_2328_;
}
v_resetjp_2328_:
{
lean_object* v___x_2332_; 
if (v_isShared_2330_ == 0)
{
v___x_2332_ = v___x_2329_;
goto v_reusejp_2331_;
}
else
{
lean_object* v_reuseFailAlloc_2333_; 
v_reuseFailAlloc_2333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2333_, 0, v_a_2327_);
v___x_2332_ = v_reuseFailAlloc_2333_;
goto v_reusejp_2331_;
}
v_reusejp_2331_:
{
return v___x_2332_;
}
}
}
}
}
v___jp_2264_:
{
lean_object* v___x_2265_; 
lean_inc_ref(v_params_2262_);
lean_inc(v_ctorName_2261_);
lean_inc(v_fvarId_2234_);
v___x_2265_ = l___private_Lean_Compiler_LCNF_Simp_DiscrM_0__Lean_Compiler_LCNF_Simp_withDiscrCtorImp_updateCtx(v_fvarId_2234_, v_ctorName_2261_, v_params_2262_, v___y_2239_, v___y_2240_, v___y_2241_, v___y_2242_, v___y_2243_);
if (lean_ptr_tag(v___x_2265_) == 0)
{
lean_object* v_a_2266_; lean_object* v___x_2267_; 
v_a_2266_ = lean_ctor_get(v___x_2265_, 0);
lean_inc(v_a_2266_);
lean_dec_ref_known(v___x_2265_, 1);
lean_inc_ref(v___y_2242_);
lean_inc_ref(v_code_2263_);
v___x_2267_ = l_Lean_Compiler_LCNF_Simp_simp(v_code_2263_, v___y_2237_, v___y_2238_, v_a_2266_, v___y_2240_, v___y_2241_, v___y_2242_, v___y_2243_);
lean_dec(v_a_2266_);
if (lean_ptr_tag(v___x_2267_) == 0)
{
lean_object* v_a_2268_; lean_object* v___x_2269_; 
v_a_2268_ = lean_ctor_get(v___x_2267_, 0);
lean_inc(v_a_2268_);
lean_dec_ref_known(v___x_2267_, 1);
lean_inc_ref(v_a_2248_);
v___x_2269_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_2248_, v_a_2268_);
v_a_2250_ = v___x_2269_;
goto v___jp_2249_;
}
else
{
lean_object* v_a_2270_; lean_object* v___x_2272_; uint8_t v_isShared_2273_; uint8_t v_isSharedCheck_2277_; 
lean_dec_ref(v_as_2236_);
lean_dec(v_i_2235_);
lean_dec(v_fvarId_2234_);
v_a_2270_ = lean_ctor_get(v___x_2267_, 0);
v_isSharedCheck_2277_ = !lean_is_exclusive(v___x_2267_);
if (v_isSharedCheck_2277_ == 0)
{
v___x_2272_ = v___x_2267_;
v_isShared_2273_ = v_isSharedCheck_2277_;
goto v_resetjp_2271_;
}
else
{
lean_inc(v_a_2270_);
lean_dec(v___x_2267_);
v___x_2272_ = lean_box(0);
v_isShared_2273_ = v_isSharedCheck_2277_;
goto v_resetjp_2271_;
}
v_resetjp_2271_:
{
lean_object* v___x_2275_; 
if (v_isShared_2273_ == 0)
{
v___x_2275_ = v___x_2272_;
goto v_reusejp_2274_;
}
else
{
lean_object* v_reuseFailAlloc_2276_; 
v_reuseFailAlloc_2276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2276_, 0, v_a_2270_);
v___x_2275_ = v_reuseFailAlloc_2276_;
goto v_reusejp_2274_;
}
v_reusejp_2274_:
{
return v___x_2275_;
}
}
}
}
else
{
lean_object* v_a_2278_; lean_object* v___x_2280_; uint8_t v_isShared_2281_; uint8_t v_isSharedCheck_2285_; 
lean_dec_ref(v_as_2236_);
lean_dec(v_i_2235_);
lean_dec(v_fvarId_2234_);
v_a_2278_ = lean_ctor_get(v___x_2265_, 0);
v_isSharedCheck_2285_ = !lean_is_exclusive(v___x_2265_);
if (v_isSharedCheck_2285_ == 0)
{
v___x_2280_ = v___x_2265_;
v_isShared_2281_ = v_isSharedCheck_2285_;
goto v_resetjp_2279_;
}
else
{
lean_inc(v_a_2278_);
lean_dec(v___x_2265_);
v___x_2280_ = lean_box(0);
v_isShared_2281_ = v_isSharedCheck_2285_;
goto v_resetjp_2279_;
}
v_resetjp_2279_:
{
lean_object* v___x_2283_; 
if (v_isShared_2281_ == 0)
{
v___x_2283_ = v___x_2280_;
goto v_reusejp_2282_;
}
else
{
lean_object* v_reuseFailAlloc_2284_; 
v_reuseFailAlloc_2284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2284_, 0, v_a_2278_);
v___x_2283_ = v_reuseFailAlloc_2284_;
goto v_reusejp_2282_;
}
v_reusejp_2282_:
{
return v___x_2283_;
}
}
}
}
v___jp_2287_:
{
if (lean_ptr_tag(v_code_2263_) == 6)
{
goto v___jp_2264_;
}
else
{
if (v_a_2288_ == 0)
{
goto v___jp_2264_;
}
else
{
lean_object* v___x_2289_; 
lean_inc_ref(v_code_2263_);
v___x_2289_ = l_Lean_Compiler_LCNF_Code_inferType(v___x_2286_, v_code_2263_, v___y_2240_, v___y_2241_, v___y_2242_, v___y_2243_);
if (lean_ptr_tag(v___x_2289_) == 0)
{
lean_object* v_a_2290_; lean_object* v___x_2291_; 
v_a_2290_ = lean_ctor_get(v___x_2289_, 0);
lean_inc(v_a_2290_);
lean_dec_ref_known(v___x_2289_, 1);
v___x_2291_ = l_Lean_Compiler_LCNF_eraseCode___redArg(v___x_2286_, v_code_2263_, v___y_2241_);
if (lean_ptr_tag(v___x_2291_) == 0)
{
lean_object* v___x_2292_; 
lean_dec_ref_known(v___x_2291_, 1);
v___x_2292_ = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_2238_);
if (lean_ptr_tag(v___x_2292_) == 0)
{
lean_object* v___x_2293_; lean_object* v___x_2294_; 
lean_dec_ref_known(v___x_2292_, 1);
v___x_2293_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_2293_, 0, v_a_2290_);
lean_inc_ref(v_a_2248_);
v___x_2294_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_2248_, v___x_2293_);
v_a_2250_ = v___x_2294_;
goto v___jp_2249_;
}
else
{
lean_object* v_a_2295_; lean_object* v___x_2297_; uint8_t v_isShared_2298_; uint8_t v_isSharedCheck_2302_; 
lean_dec(v_a_2290_);
lean_dec_ref(v_as_2236_);
lean_dec(v_i_2235_);
lean_dec(v_fvarId_2234_);
v_a_2295_ = lean_ctor_get(v___x_2292_, 0);
v_isSharedCheck_2302_ = !lean_is_exclusive(v___x_2292_);
if (v_isSharedCheck_2302_ == 0)
{
v___x_2297_ = v___x_2292_;
v_isShared_2298_ = v_isSharedCheck_2302_;
goto v_resetjp_2296_;
}
else
{
lean_inc(v_a_2295_);
lean_dec(v___x_2292_);
v___x_2297_ = lean_box(0);
v_isShared_2298_ = v_isSharedCheck_2302_;
goto v_resetjp_2296_;
}
v_resetjp_2296_:
{
lean_object* v___x_2300_; 
if (v_isShared_2298_ == 0)
{
v___x_2300_ = v___x_2297_;
goto v_reusejp_2299_;
}
else
{
lean_object* v_reuseFailAlloc_2301_; 
v_reuseFailAlloc_2301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2301_, 0, v_a_2295_);
v___x_2300_ = v_reuseFailAlloc_2301_;
goto v_reusejp_2299_;
}
v_reusejp_2299_:
{
return v___x_2300_;
}
}
}
}
else
{
lean_object* v_a_2303_; lean_object* v___x_2305_; uint8_t v_isShared_2306_; uint8_t v_isSharedCheck_2310_; 
lean_dec(v_a_2290_);
lean_dec_ref(v_as_2236_);
lean_dec(v_i_2235_);
lean_dec(v_fvarId_2234_);
v_a_2303_ = lean_ctor_get(v___x_2291_, 0);
v_isSharedCheck_2310_ = !lean_is_exclusive(v___x_2291_);
if (v_isSharedCheck_2310_ == 0)
{
v___x_2305_ = v___x_2291_;
v_isShared_2306_ = v_isSharedCheck_2310_;
goto v_resetjp_2304_;
}
else
{
lean_inc(v_a_2303_);
lean_dec(v___x_2291_);
v___x_2305_ = lean_box(0);
v_isShared_2306_ = v_isSharedCheck_2310_;
goto v_resetjp_2304_;
}
v_resetjp_2304_:
{
lean_object* v___x_2308_; 
if (v_isShared_2306_ == 0)
{
v___x_2308_ = v___x_2305_;
goto v_reusejp_2307_;
}
else
{
lean_object* v_reuseFailAlloc_2309_; 
v_reuseFailAlloc_2309_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2309_, 0, v_a_2303_);
v___x_2308_ = v_reuseFailAlloc_2309_;
goto v_reusejp_2307_;
}
v_reusejp_2307_:
{
return v___x_2308_;
}
}
}
}
else
{
lean_object* v_a_2311_; lean_object* v___x_2313_; uint8_t v_isShared_2314_; uint8_t v_isSharedCheck_2318_; 
lean_dec_ref(v_as_2236_);
lean_dec(v_i_2235_);
lean_dec(v_fvarId_2234_);
v_a_2311_ = lean_ctor_get(v___x_2289_, 0);
v_isSharedCheck_2318_ = !lean_is_exclusive(v___x_2289_);
if (v_isSharedCheck_2318_ == 0)
{
v___x_2313_ = v___x_2289_;
v_isShared_2314_ = v_isSharedCheck_2318_;
goto v_resetjp_2312_;
}
else
{
lean_inc(v_a_2311_);
lean_dec(v___x_2289_);
v___x_2313_ = lean_box(0);
v_isShared_2314_ = v_isSharedCheck_2318_;
goto v_resetjp_2312_;
}
v_resetjp_2312_:
{
lean_object* v___x_2316_; 
if (v_isShared_2314_ == 0)
{
v___x_2316_ = v___x_2313_;
goto v_reusejp_2315_;
}
else
{
lean_object* v_reuseFailAlloc_2317_; 
v_reuseFailAlloc_2317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2317_, 0, v_a_2311_);
v___x_2316_ = v_reuseFailAlloc_2317_;
goto v_reusejp_2315_;
}
v_reusejp_2315_:
{
return v___x_2316_;
}
}
}
}
}
}
}
else
{
lean_object* v_code_2335_; lean_object* v___x_2336_; 
v_code_2335_ = lean_ctor_get(v_a_2248_, 0);
lean_inc_ref(v___y_2242_);
lean_inc_ref(v_code_2335_);
v___x_2336_ = l_Lean_Compiler_LCNF_Simp_simp(v_code_2335_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_, v___y_2242_, v___y_2243_);
if (lean_ptr_tag(v___x_2336_) == 0)
{
lean_object* v_a_2337_; lean_object* v___x_2338_; 
v_a_2337_ = lean_ctor_get(v___x_2336_, 0);
lean_inc(v_a_2337_);
lean_dec_ref_known(v___x_2336_, 1);
lean_inc_ref(v_a_2248_);
v___x_2338_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_2248_, v_a_2337_);
v_a_2250_ = v___x_2338_;
goto v___jp_2249_;
}
else
{
lean_object* v_a_2339_; lean_object* v___x_2341_; uint8_t v_isShared_2342_; uint8_t v_isSharedCheck_2346_; 
lean_dec_ref(v_as_2236_);
lean_dec(v_i_2235_);
lean_dec(v_fvarId_2234_);
v_a_2339_ = lean_ctor_get(v___x_2336_, 0);
v_isSharedCheck_2346_ = !lean_is_exclusive(v___x_2336_);
if (v_isSharedCheck_2346_ == 0)
{
v___x_2341_ = v___x_2336_;
v_isShared_2342_ = v_isSharedCheck_2346_;
goto v_resetjp_2340_;
}
else
{
lean_inc(v_a_2339_);
lean_dec(v___x_2336_);
v___x_2341_ = lean_box(0);
v_isShared_2342_ = v_isSharedCheck_2346_;
goto v_resetjp_2340_;
}
v_resetjp_2340_:
{
lean_object* v___x_2344_; 
if (v_isShared_2342_ == 0)
{
v___x_2344_ = v___x_2341_;
goto v_reusejp_2343_;
}
else
{
lean_object* v_reuseFailAlloc_2345_; 
v_reuseFailAlloc_2345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2345_, 0, v_a_2339_);
v___x_2344_ = v_reuseFailAlloc_2345_;
goto v_reusejp_2343_;
}
v_reusejp_2343_:
{
return v___x_2344_;
}
}
}
}
v___jp_2249_:
{
size_t v___x_2251_; size_t v___x_2252_; uint8_t v___x_2253_; 
v___x_2251_ = lean_ptr_addr(v_a_2248_);
v___x_2252_ = lean_ptr_addr(v_a_2250_);
v___x_2253_ = lean_usize_dec_eq(v___x_2251_, v___x_2252_);
if (v___x_2253_ == 0)
{
lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; 
v___x_2254_ = lean_unsigned_to_nat(1u);
v___x_2255_ = lean_nat_add(v_i_2235_, v___x_2254_);
v___x_2256_ = lean_array_fset(v_as_2236_, v_i_2235_, v_a_2250_);
lean_dec(v_i_2235_);
v_i_2235_ = v___x_2255_;
v_as_2236_ = v___x_2256_;
goto _start;
}
else
{
lean_object* v___x_2258_; lean_object* v___x_2259_; 
lean_dec_ref(v_a_2250_);
v___x_2258_ = lean_unsigned_to_nat(1u);
v___x_2259_ = lean_nat_add(v_i_2235_, v___x_2258_);
lean_dec(v_i_2235_);
v_i_2235_ = v___x_2259_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simp(lean_object* v_code_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_){
_start:
{
lean_object* v___y_2358_; lean_object* v___y_2359_; lean_object* v___y_2422_; uint8_t v___y_2423_; lean_object* v_decl_2424_; lean_object* v___y_2425_; lean_object* v___y_2426_; lean_object* v___y_2427_; lean_object* v___y_2428_; lean_object* v___y_2429_; lean_object* v___y_2430_; lean_object* v___y_2431_; lean_object* v___y_2473_; uint8_t v___y_2474_; lean_object* v_decl_2475_; lean_object* v___y_2476_; lean_object* v___y_2477_; lean_object* v___y_2478_; lean_object* v___y_2479_; lean_object* v___y_2480_; lean_object* v___y_2481_; lean_object* v___y_2482_; lean_object* v_decl_2494_; lean_object* v_k_2495_; lean_object* v___y_2496_; lean_object* v___y_2497_; lean_object* v___y_2498_; lean_object* v___y_2499_; lean_object* v___y_2500_; lean_object* v___y_2501_; lean_object* v___y_2502_; lean_object* v___y_2570_; lean_object* v___y_2571_; lean_object* v___y_2572_; lean_object* v___y_2573_; lean_object* v___y_2574_; lean_object* v___y_2575_; lean_object* v___y_2576_; lean_object* v___y_2577_; lean_object* v___y_2578_; lean_object* v___y_2579_; lean_object* v___y_2772_; uint8_t v___y_2773_; lean_object* v___y_2774_; lean_object* v_decl_2775_; lean_object* v_fvarId_2776_; lean_object* v_type_2777_; lean_object* v_value_2778_; lean_object* v___y_2779_; lean_object* v___y_2780_; lean_object* v___y_2781_; lean_object* v___y_2782_; lean_object* v___y_2783_; lean_object* v___y_2784_; lean_object* v___y_2785_; lean_object* v___y_2819_; lean_object* v___y_2820_; uint8_t v___y_2821_; lean_object* v___y_2822_; lean_object* v___y_2823_; lean_object* v___y_2824_; lean_object* v___y_2825_; lean_object* v___y_2826_; lean_object* v___y_2827_; lean_object* v___y_2828_; lean_object* v___y_2829_; lean_object* v___y_2867_; lean_object* v___y_2868_; lean_object* v___y_2869_; lean_object* v___y_2870_; lean_object* v___y_2881_; lean_object* v___y_2882_; lean_object* v___y_2902_; lean_object* v___y_2903_; lean_object* v___y_2904_; lean_object* v___y_2905_; lean_object* v___y_2906_; lean_object* v___y_2907_; lean_object* v___y_2908_; lean_object* v___y_2909_; lean_object* v___y_2910_; lean_object* v___y_2925_; lean_object* v___y_2926_; lean_object* v___y_2927_; lean_object* v___y_2928_; lean_object* v___y_2933_; lean_object* v___y_2934_; lean_object* v___y_2935_; lean_object* v___y_2936_; lean_object* v___y_2937_; lean_object* v___y_2938_; lean_object* v___y_2939_; lean_object* v___y_2940_; lean_object* v___y_2941_; lean_object* v___y_2942_; lean_object* v___y_2943_; lean_object* v___y_2944_; lean_object* v___y_2945_; lean_object* v___y_2976_; lean_object* v___y_2977_; lean_object* v___y_2996_; lean_object* v___y_2997_; lean_object* v___y_2998_; lean_object* v___y_2999_; lean_object* v___y_3000_; lean_object* v___y_3001_; lean_object* v___y_3016_; lean_object* v___y_3017_; lean_object* v___y_3018_; lean_object* v___y_3019_; lean_object* v___y_3020_; lean_object* v___y_3021_; lean_object* v___y_3022_; lean_object* v_toCold_3243_; lean_object* v_currRecDepth_3244_; lean_object* v_ref_3245_; uint16_t v_optionFlags_3246_; uint8_t v_suppressElabErrors_3247_; uint8_t v_checkDeprecated_3248_; uint8_t v_isRecordingDeps_3249_; lean_object* v_maxRecDepth_3279_; lean_object* v___x_3280_; uint8_t v___x_3281_; 
v_toCold_3243_ = lean_ctor_get(v_a_2354_, 0);
v_currRecDepth_3244_ = lean_ctor_get(v_a_2354_, 1);
v_ref_3245_ = lean_ctor_get(v_a_2354_, 2);
v_optionFlags_3246_ = lean_ctor_get_uint16(v_a_2354_, sizeof(void*)*3);
v_suppressElabErrors_3247_ = lean_ctor_get_uint8(v_a_2354_, sizeof(void*)*3 + 2);
v_checkDeprecated_3248_ = lean_ctor_get_uint8(v_a_2354_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3249_ = lean_ctor_get_uint8(v_a_2354_, sizeof(void*)*3 + 4);
v_maxRecDepth_3279_ = lean_ctor_get(v_toCold_3243_, 3);
v___x_3280_ = lean_unsigned_to_nat(0u);
v___x_3281_ = lean_nat_dec_eq(v_maxRecDepth_3279_, v___x_3280_);
if (v___x_3281_ == 0)
{
uint8_t v___x_3282_; 
v___x_3282_ = lean_nat_dec_eq(v_currRecDepth_3244_, v_maxRecDepth_3279_);
if (v___x_3282_ == 0)
{
lean_inc(v_ref_3245_);
lean_inc(v_currRecDepth_3244_);
lean_inc_ref(v_toCold_3243_);
lean_dec_ref(v_a_2354_);
goto v___jp_3250_;
}
else
{
lean_object* v___x_3283_; 
lean_dec_ref(v_code_2348_);
v___x_3283_ = l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth(lean_box(0), v_a_2349_, v_a_2350_, v_a_2351_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_);
lean_dec_ref(v_a_2354_);
return v___x_3283_;
}
}
else
{
lean_inc(v_ref_3245_);
lean_inc(v_currRecDepth_3244_);
lean_inc_ref(v_toCold_3243_);
lean_dec_ref(v_a_2354_);
goto v___jp_3250_;
}
v___jp_2357_:
{
switch(lean_ptr_tag(v_code_2348_))
{
case 1:
{
lean_object* v_decl_2360_; lean_object* v_k_2361_; size_t v___x_2362_; size_t v___x_2363_; uint8_t v___x_2364_; 
v_decl_2360_ = lean_ctor_get(v_code_2348_, 0);
v_k_2361_ = lean_ctor_get(v_code_2348_, 1);
v___x_2362_ = lean_ptr_addr(v_k_2361_);
v___x_2363_ = lean_ptr_addr(v___y_2359_);
v___x_2364_ = lean_usize_dec_eq(v___x_2362_, v___x_2363_);
if (v___x_2364_ == 0)
{
lean_object* v___x_2366_; uint8_t v_isShared_2367_; uint8_t v_isSharedCheck_2372_; 
v_isSharedCheck_2372_ = !lean_is_exclusive(v_code_2348_);
if (v_isSharedCheck_2372_ == 0)
{
lean_object* v_unused_2373_; lean_object* v_unused_2374_; 
v_unused_2373_ = lean_ctor_get(v_code_2348_, 1);
lean_dec(v_unused_2373_);
v_unused_2374_ = lean_ctor_get(v_code_2348_, 0);
lean_dec(v_unused_2374_);
v___x_2366_ = v_code_2348_;
v_isShared_2367_ = v_isSharedCheck_2372_;
goto v_resetjp_2365_;
}
else
{
lean_dec(v_code_2348_);
v___x_2366_ = lean_box(0);
v_isShared_2367_ = v_isSharedCheck_2372_;
goto v_resetjp_2365_;
}
v_resetjp_2365_:
{
lean_object* v___x_2369_; 
if (v_isShared_2367_ == 0)
{
lean_ctor_set(v___x_2366_, 1, v___y_2359_);
lean_ctor_set(v___x_2366_, 0, v___y_2358_);
v___x_2369_ = v___x_2366_;
goto v_reusejp_2368_;
}
else
{
lean_object* v_reuseFailAlloc_2371_; 
v_reuseFailAlloc_2371_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2371_, 0, v___y_2358_);
lean_ctor_set(v_reuseFailAlloc_2371_, 1, v___y_2359_);
v___x_2369_ = v_reuseFailAlloc_2371_;
goto v_reusejp_2368_;
}
v_reusejp_2368_:
{
lean_object* v___x_2370_; 
v___x_2370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2370_, 0, v___x_2369_);
return v___x_2370_;
}
}
}
else
{
size_t v___x_2375_; size_t v___x_2376_; uint8_t v___x_2377_; 
v___x_2375_ = lean_ptr_addr(v_decl_2360_);
v___x_2376_ = lean_ptr_addr(v___y_2358_);
v___x_2377_ = lean_usize_dec_eq(v___x_2375_, v___x_2376_);
if (v___x_2377_ == 0)
{
lean_object* v___x_2379_; uint8_t v_isShared_2380_; uint8_t v_isSharedCheck_2385_; 
v_isSharedCheck_2385_ = !lean_is_exclusive(v_code_2348_);
if (v_isSharedCheck_2385_ == 0)
{
lean_object* v_unused_2386_; lean_object* v_unused_2387_; 
v_unused_2386_ = lean_ctor_get(v_code_2348_, 1);
lean_dec(v_unused_2386_);
v_unused_2387_ = lean_ctor_get(v_code_2348_, 0);
lean_dec(v_unused_2387_);
v___x_2379_ = v_code_2348_;
v_isShared_2380_ = v_isSharedCheck_2385_;
goto v_resetjp_2378_;
}
else
{
lean_dec(v_code_2348_);
v___x_2379_ = lean_box(0);
v_isShared_2380_ = v_isSharedCheck_2385_;
goto v_resetjp_2378_;
}
v_resetjp_2378_:
{
lean_object* v___x_2382_; 
if (v_isShared_2380_ == 0)
{
lean_ctor_set(v___x_2379_, 1, v___y_2359_);
lean_ctor_set(v___x_2379_, 0, v___y_2358_);
v___x_2382_ = v___x_2379_;
goto v_reusejp_2381_;
}
else
{
lean_object* v_reuseFailAlloc_2384_; 
v_reuseFailAlloc_2384_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2384_, 0, v___y_2358_);
lean_ctor_set(v_reuseFailAlloc_2384_, 1, v___y_2359_);
v___x_2382_ = v_reuseFailAlloc_2384_;
goto v_reusejp_2381_;
}
v_reusejp_2381_:
{
lean_object* v___x_2383_; 
v___x_2383_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2383_, 0, v___x_2382_);
return v___x_2383_;
}
}
}
else
{
lean_object* v___x_2388_; 
lean_dec_ref(v___y_2359_);
lean_dec_ref(v___y_2358_);
v___x_2388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2388_, 0, v_code_2348_);
return v___x_2388_;
}
}
}
case 2:
{
lean_object* v_decl_2389_; lean_object* v_k_2390_; size_t v___x_2391_; size_t v___x_2392_; uint8_t v___x_2393_; 
v_decl_2389_ = lean_ctor_get(v_code_2348_, 0);
v_k_2390_ = lean_ctor_get(v_code_2348_, 1);
v___x_2391_ = lean_ptr_addr(v_k_2390_);
v___x_2392_ = lean_ptr_addr(v___y_2359_);
v___x_2393_ = lean_usize_dec_eq(v___x_2391_, v___x_2392_);
if (v___x_2393_ == 0)
{
lean_object* v___x_2395_; uint8_t v_isShared_2396_; uint8_t v_isSharedCheck_2401_; 
v_isSharedCheck_2401_ = !lean_is_exclusive(v_code_2348_);
if (v_isSharedCheck_2401_ == 0)
{
lean_object* v_unused_2402_; lean_object* v_unused_2403_; 
v_unused_2402_ = lean_ctor_get(v_code_2348_, 1);
lean_dec(v_unused_2402_);
v_unused_2403_ = lean_ctor_get(v_code_2348_, 0);
lean_dec(v_unused_2403_);
v___x_2395_ = v_code_2348_;
v_isShared_2396_ = v_isSharedCheck_2401_;
goto v_resetjp_2394_;
}
else
{
lean_dec(v_code_2348_);
v___x_2395_ = lean_box(0);
v_isShared_2396_ = v_isSharedCheck_2401_;
goto v_resetjp_2394_;
}
v_resetjp_2394_:
{
lean_object* v___x_2398_; 
if (v_isShared_2396_ == 0)
{
lean_ctor_set(v___x_2395_, 1, v___y_2359_);
lean_ctor_set(v___x_2395_, 0, v___y_2358_);
v___x_2398_ = v___x_2395_;
goto v_reusejp_2397_;
}
else
{
lean_object* v_reuseFailAlloc_2400_; 
v_reuseFailAlloc_2400_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2400_, 0, v___y_2358_);
lean_ctor_set(v_reuseFailAlloc_2400_, 1, v___y_2359_);
v___x_2398_ = v_reuseFailAlloc_2400_;
goto v_reusejp_2397_;
}
v_reusejp_2397_:
{
lean_object* v___x_2399_; 
v___x_2399_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2399_, 0, v___x_2398_);
return v___x_2399_;
}
}
}
else
{
size_t v___x_2404_; size_t v___x_2405_; uint8_t v___x_2406_; 
v___x_2404_ = lean_ptr_addr(v_decl_2389_);
v___x_2405_ = lean_ptr_addr(v___y_2358_);
v___x_2406_ = lean_usize_dec_eq(v___x_2404_, v___x_2405_);
if (v___x_2406_ == 0)
{
lean_object* v___x_2408_; uint8_t v_isShared_2409_; uint8_t v_isSharedCheck_2414_; 
v_isSharedCheck_2414_ = !lean_is_exclusive(v_code_2348_);
if (v_isSharedCheck_2414_ == 0)
{
lean_object* v_unused_2415_; lean_object* v_unused_2416_; 
v_unused_2415_ = lean_ctor_get(v_code_2348_, 1);
lean_dec(v_unused_2415_);
v_unused_2416_ = lean_ctor_get(v_code_2348_, 0);
lean_dec(v_unused_2416_);
v___x_2408_ = v_code_2348_;
v_isShared_2409_ = v_isSharedCheck_2414_;
goto v_resetjp_2407_;
}
else
{
lean_dec(v_code_2348_);
v___x_2408_ = lean_box(0);
v_isShared_2409_ = v_isSharedCheck_2414_;
goto v_resetjp_2407_;
}
v_resetjp_2407_:
{
lean_object* v___x_2411_; 
if (v_isShared_2409_ == 0)
{
lean_ctor_set(v___x_2408_, 1, v___y_2359_);
lean_ctor_set(v___x_2408_, 0, v___y_2358_);
v___x_2411_ = v___x_2408_;
goto v_reusejp_2410_;
}
else
{
lean_object* v_reuseFailAlloc_2413_; 
v_reuseFailAlloc_2413_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2413_, 0, v___y_2358_);
lean_ctor_set(v_reuseFailAlloc_2413_, 1, v___y_2359_);
v___x_2411_ = v_reuseFailAlloc_2413_;
goto v_reusejp_2410_;
}
v_reusejp_2410_:
{
lean_object* v___x_2412_; 
v___x_2412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2412_, 0, v___x_2411_);
return v___x_2412_;
}
}
}
else
{
lean_object* v___x_2417_; 
lean_dec_ref(v___y_2359_);
lean_dec_ref(v___y_2358_);
v___x_2417_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2417_, 0, v_code_2348_);
return v___x_2417_;
}
}
}
default: 
{
lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; 
lean_dec_ref(v___y_2359_);
lean_dec_ref(v___y_2358_);
lean_dec_ref(v_code_2348_);
v___x_2418_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_simp___closed__3, &l_Lean_Compiler_LCNF_Simp_simp___closed__3_once, _init_l_Lean_Compiler_LCNF_Simp_simp___closed__3);
v___x_2419_ = l_panic___at___00Lean_Compiler_LCNF_Simp_simp_spec__3(v___x_2418_);
v___x_2420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2420_, 0, v___x_2419_);
return v___x_2420_;
}
}
}
v___jp_2421_:
{
lean_object* v___x_2432_; 
lean_inc_ref(v___y_2430_);
v___x_2432_ = l_Lean_Compiler_LCNF_Simp_simp(v___y_2422_, v___y_2425_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_, v___y_2430_, v___y_2431_);
if (lean_ptr_tag(v___x_2432_) == 0)
{
lean_object* v_a_2433_; lean_object* v_fvarId_2434_; lean_object* v___x_2435_; 
v_a_2433_ = lean_ctor_get(v___x_2432_, 0);
lean_inc(v_a_2433_);
lean_dec_ref_known(v___x_2432_, 1);
v_fvarId_2434_ = lean_ctor_get(v_decl_2424_, 0);
v___x_2435_ = l_Lean_Compiler_LCNF_Simp_isUsed___redArg(v_fvarId_2434_, v___y_2426_);
if (lean_ptr_tag(v___x_2435_) == 0)
{
lean_object* v_a_2436_; uint8_t v___x_2437_; 
v_a_2436_ = lean_ctor_get(v___x_2435_, 0);
lean_inc(v_a_2436_);
lean_dec_ref_known(v___x_2435_, 1);
v___x_2437_ = lean_unbox(v_a_2436_);
lean_dec(v_a_2436_);
if (v___x_2437_ == 0)
{
lean_object* v___x_2438_; 
lean_dec_ref(v___y_2430_);
lean_dec_ref(v_code_2348_);
v___x_2438_ = l_Lean_Compiler_LCNF_Simp_eraseFunDecl___redArg(v_decl_2424_, v___y_2426_, v___y_2429_);
lean_dec_ref(v_decl_2424_);
if (lean_ptr_tag(v___x_2438_) == 0)
{
lean_object* v___x_2440_; uint8_t v_isShared_2441_; uint8_t v_isSharedCheck_2445_; 
v_isSharedCheck_2445_ = !lean_is_exclusive(v___x_2438_);
if (v_isSharedCheck_2445_ == 0)
{
lean_object* v_unused_2446_; 
v_unused_2446_ = lean_ctor_get(v___x_2438_, 0);
lean_dec(v_unused_2446_);
v___x_2440_ = v___x_2438_;
v_isShared_2441_ = v_isSharedCheck_2445_;
goto v_resetjp_2439_;
}
else
{
lean_dec(v___x_2438_);
v___x_2440_ = lean_box(0);
v_isShared_2441_ = v_isSharedCheck_2445_;
goto v_resetjp_2439_;
}
v_resetjp_2439_:
{
lean_object* v___x_2443_; 
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 0, v_a_2433_);
v___x_2443_ = v___x_2440_;
goto v_reusejp_2442_;
}
else
{
lean_object* v_reuseFailAlloc_2444_; 
v_reuseFailAlloc_2444_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2444_, 0, v_a_2433_);
v___x_2443_ = v_reuseFailAlloc_2444_;
goto v_reusejp_2442_;
}
v_reusejp_2442_:
{
return v___x_2443_;
}
}
}
else
{
lean_object* v_a_2447_; lean_object* v___x_2449_; uint8_t v_isShared_2450_; uint8_t v_isSharedCheck_2454_; 
lean_dec(v_a_2433_);
v_a_2447_ = lean_ctor_get(v___x_2438_, 0);
v_isSharedCheck_2454_ = !lean_is_exclusive(v___x_2438_);
if (v_isSharedCheck_2454_ == 0)
{
v___x_2449_ = v___x_2438_;
v_isShared_2450_ = v_isSharedCheck_2454_;
goto v_resetjp_2448_;
}
else
{
lean_inc(v_a_2447_);
lean_dec(v___x_2438_);
v___x_2449_ = lean_box(0);
v_isShared_2450_ = v_isSharedCheck_2454_;
goto v_resetjp_2448_;
}
v_resetjp_2448_:
{
lean_object* v___x_2452_; 
if (v_isShared_2450_ == 0)
{
v___x_2452_ = v___x_2449_;
goto v_reusejp_2451_;
}
else
{
lean_object* v_reuseFailAlloc_2453_; 
v_reuseFailAlloc_2453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2453_, 0, v_a_2447_);
v___x_2452_ = v_reuseFailAlloc_2453_;
goto v_reusejp_2451_;
}
v_reusejp_2451_:
{
return v___x_2452_;
}
}
}
}
else
{
if (v___y_2423_ == 0)
{
lean_dec_ref(v___y_2430_);
v___y_2358_ = v_decl_2424_;
v___y_2359_ = v_a_2433_;
goto v___jp_2357_;
}
else
{
lean_object* v___x_2455_; 
lean_inc_ref(v_decl_2424_);
v___x_2455_ = l_Lean_Compiler_LCNF_Simp_markUsedFunDecl(v_decl_2424_, v___y_2425_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_, v___y_2430_, v___y_2431_);
lean_dec_ref(v___y_2430_);
if (lean_ptr_tag(v___x_2455_) == 0)
{
lean_dec_ref_known(v___x_2455_, 1);
v___y_2358_ = v_decl_2424_;
v___y_2359_ = v_a_2433_;
goto v___jp_2357_;
}
else
{
lean_object* v_a_2456_; lean_object* v___x_2458_; uint8_t v_isShared_2459_; uint8_t v_isSharedCheck_2463_; 
lean_dec(v_a_2433_);
lean_dec_ref(v_decl_2424_);
lean_dec_ref(v_code_2348_);
v_a_2456_ = lean_ctor_get(v___x_2455_, 0);
v_isSharedCheck_2463_ = !lean_is_exclusive(v___x_2455_);
if (v_isSharedCheck_2463_ == 0)
{
v___x_2458_ = v___x_2455_;
v_isShared_2459_ = v_isSharedCheck_2463_;
goto v_resetjp_2457_;
}
else
{
lean_inc(v_a_2456_);
lean_dec(v___x_2455_);
v___x_2458_ = lean_box(0);
v_isShared_2459_ = v_isSharedCheck_2463_;
goto v_resetjp_2457_;
}
v_resetjp_2457_:
{
lean_object* v___x_2461_; 
if (v_isShared_2459_ == 0)
{
v___x_2461_ = v___x_2458_;
goto v_reusejp_2460_;
}
else
{
lean_object* v_reuseFailAlloc_2462_; 
v_reuseFailAlloc_2462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2462_, 0, v_a_2456_);
v___x_2461_ = v_reuseFailAlloc_2462_;
goto v_reusejp_2460_;
}
v_reusejp_2460_:
{
return v___x_2461_;
}
}
}
}
}
}
else
{
lean_object* v_a_2464_; lean_object* v___x_2466_; uint8_t v_isShared_2467_; uint8_t v_isSharedCheck_2471_; 
lean_dec(v_a_2433_);
lean_dec_ref(v___y_2430_);
lean_dec_ref(v_decl_2424_);
lean_dec_ref(v_code_2348_);
v_a_2464_ = lean_ctor_get(v___x_2435_, 0);
v_isSharedCheck_2471_ = !lean_is_exclusive(v___x_2435_);
if (v_isSharedCheck_2471_ == 0)
{
v___x_2466_ = v___x_2435_;
v_isShared_2467_ = v_isSharedCheck_2471_;
goto v_resetjp_2465_;
}
else
{
lean_inc(v_a_2464_);
lean_dec(v___x_2435_);
v___x_2466_ = lean_box(0);
v_isShared_2467_ = v_isSharedCheck_2471_;
goto v_resetjp_2465_;
}
v_resetjp_2465_:
{
lean_object* v___x_2469_; 
if (v_isShared_2467_ == 0)
{
v___x_2469_ = v___x_2466_;
goto v_reusejp_2468_;
}
else
{
lean_object* v_reuseFailAlloc_2470_; 
v_reuseFailAlloc_2470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2470_, 0, v_a_2464_);
v___x_2469_ = v_reuseFailAlloc_2470_;
goto v_reusejp_2468_;
}
v_reusejp_2468_:
{
return v___x_2469_;
}
}
}
}
else
{
lean_dec_ref(v___y_2430_);
lean_dec_ref(v_decl_2424_);
lean_dec_ref(v_code_2348_);
return v___x_2432_;
}
}
v___jp_2472_:
{
lean_object* v___x_2483_; 
v___x_2483_ = l_Lean_Compiler_LCNF_Simp_simpFunDecl(v_decl_2475_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_, v___y_2480_, v___y_2481_, v___y_2482_);
if (lean_ptr_tag(v___x_2483_) == 0)
{
lean_object* v_a_2484_; 
v_a_2484_ = lean_ctor_get(v___x_2483_, 0);
lean_inc(v_a_2484_);
lean_dec_ref_known(v___x_2483_, 1);
v___y_2422_ = v___y_2473_;
v___y_2423_ = v___y_2474_;
v_decl_2424_ = v_a_2484_;
v___y_2425_ = v___y_2476_;
v___y_2426_ = v___y_2477_;
v___y_2427_ = v___y_2478_;
v___y_2428_ = v___y_2479_;
v___y_2429_ = v___y_2480_;
v___y_2430_ = v___y_2481_;
v___y_2431_ = v___y_2482_;
goto v___jp_2421_;
}
else
{
lean_object* v_a_2485_; lean_object* v___x_2487_; uint8_t v_isShared_2488_; uint8_t v_isSharedCheck_2492_; 
lean_dec_ref(v___y_2481_);
lean_dec_ref(v___y_2473_);
lean_dec_ref(v_code_2348_);
v_a_2485_ = lean_ctor_get(v___x_2483_, 0);
v_isSharedCheck_2492_ = !lean_is_exclusive(v___x_2483_);
if (v_isSharedCheck_2492_ == 0)
{
v___x_2487_ = v___x_2483_;
v_isShared_2488_ = v_isSharedCheck_2492_;
goto v_resetjp_2486_;
}
else
{
lean_inc(v_a_2485_);
lean_dec(v___x_2483_);
v___x_2487_ = lean_box(0);
v_isShared_2488_ = v_isSharedCheck_2492_;
goto v_resetjp_2486_;
}
v_resetjp_2486_:
{
lean_object* v___x_2490_; 
if (v_isShared_2488_ == 0)
{
v___x_2490_ = v___x_2487_;
goto v_reusejp_2489_;
}
else
{
lean_object* v_reuseFailAlloc_2491_; 
v_reuseFailAlloc_2491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2491_, 0, v_a_2485_);
v___x_2490_ = v_reuseFailAlloc_2491_;
goto v_reusejp_2489_;
}
v_reusejp_2489_:
{
return v___x_2490_;
}
}
}
}
v___jp_2493_:
{
lean_object* v_fvarId_2503_; lean_object* v_params_2504_; lean_object* v_type_2505_; uint8_t v___x_2506_; lean_object* v___x_2507_; 
v_fvarId_2503_ = lean_ctor_get(v_decl_2494_, 0);
v_params_2504_ = lean_ctor_get(v_decl_2494_, 2);
v_type_2505_ = lean_ctor_get(v_decl_2494_, 3);
v___x_2506_ = 0;
v___x_2507_ = l_Lean_Compiler_LCNF_Simp_isOnceOrMustInline___redArg(v_fvarId_2503_, v___y_2497_);
if (lean_ptr_tag(v___x_2507_) == 0)
{
lean_object* v_a_2508_; uint8_t v___x_2509_; 
v_a_2508_ = lean_ctor_get(v___x_2507_, 0);
lean_inc(v_a_2508_);
lean_dec_ref_known(v___x_2507_, 1);
v___x_2509_ = lean_unbox(v_a_2508_);
if (v___x_2509_ == 0)
{
uint8_t v___x_2510_; 
v___x_2510_ = l_Lean_Compiler_LCNF_Code_isFun___redArg(v_code_2348_);
if (v___x_2510_ == 0)
{
uint8_t v___x_2511_; 
v___x_2511_ = lean_unbox(v_a_2508_);
lean_dec(v_a_2508_);
v___y_2473_ = v_k_2495_;
v___y_2474_ = v___x_2511_;
v_decl_2475_ = v_decl_2494_;
v___y_2476_ = v___y_2496_;
v___y_2477_ = v___y_2497_;
v___y_2478_ = v___y_2498_;
v___y_2479_ = v___y_2499_;
v___y_2480_ = v___y_2500_;
v___y_2481_ = v___y_2501_;
v___y_2482_ = v___y_2502_;
goto v___jp_2472_;
}
else
{
uint8_t v___x_2512_; 
v___x_2512_ = l_Lean_Compiler_LCNF_isEtaExpandCandidateCore(v_type_2505_, v_params_2504_);
if (v___x_2512_ == 0)
{
uint8_t v___x_2513_; 
v___x_2513_ = lean_unbox(v_a_2508_);
lean_dec(v_a_2508_);
v___y_2473_ = v_k_2495_;
v___y_2474_ = v___x_2513_;
v_decl_2475_ = v_decl_2494_;
v___y_2476_ = v___y_2496_;
v___y_2477_ = v___y_2497_;
v___y_2478_ = v___y_2498_;
v___y_2479_ = v___y_2499_;
v___y_2480_ = v___y_2500_;
v___y_2481_ = v___y_2501_;
v___y_2482_ = v___y_2502_;
goto v___jp_2472_;
}
else
{
lean_object* v___x_2514_; lean_object* v_subst_2515_; uint8_t v___x_2516_; lean_object* v___x_2517_; 
v___x_2514_ = lean_st_ref_get(v___y_2497_);
v_subst_2515_ = lean_ctor_get(v___x_2514_, 0);
lean_inc_ref(v_subst_2515_);
lean_dec(v___x_2514_);
v___x_2516_ = lean_unbox(v_a_2508_);
v___x_2517_ = l_Lean_Compiler_LCNF_normFunDeclImp(v___x_2506_, v___x_2516_, v_decl_2494_, v_subst_2515_, v___y_2499_, v___y_2500_, v___y_2501_, v___y_2502_);
lean_dec_ref(v_subst_2515_);
if (lean_ptr_tag(v___x_2517_) == 0)
{
lean_object* v_a_2518_; lean_object* v___x_2519_; 
v_a_2518_ = lean_ctor_get(v___x_2517_, 0);
lean_inc(v_a_2518_);
lean_dec_ref_known(v___x_2517_, 1);
v___x_2519_ = l_Lean_Compiler_LCNF_FunDecl_etaExpand(v_a_2518_, v___y_2499_, v___y_2500_, v___y_2501_, v___y_2502_);
if (lean_ptr_tag(v___x_2519_) == 0)
{
lean_object* v_a_2520_; lean_object* v___x_2521_; 
v_a_2520_ = lean_ctor_get(v___x_2519_, 0);
lean_inc(v_a_2520_);
lean_dec_ref_known(v___x_2519_, 1);
v___x_2521_ = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_2497_);
if (lean_ptr_tag(v___x_2521_) == 0)
{
uint8_t v___x_2522_; 
lean_dec_ref_known(v___x_2521_, 1);
v___x_2522_ = lean_unbox(v_a_2508_);
lean_dec(v_a_2508_);
v___y_2473_ = v_k_2495_;
v___y_2474_ = v___x_2522_;
v_decl_2475_ = v_a_2520_;
v___y_2476_ = v___y_2496_;
v___y_2477_ = v___y_2497_;
v___y_2478_ = v___y_2498_;
v___y_2479_ = v___y_2499_;
v___y_2480_ = v___y_2500_;
v___y_2481_ = v___y_2501_;
v___y_2482_ = v___y_2502_;
goto v___jp_2472_;
}
else
{
lean_object* v_a_2523_; lean_object* v___x_2525_; uint8_t v_isShared_2526_; uint8_t v_isSharedCheck_2530_; 
lean_dec(v_a_2520_);
lean_dec(v_a_2508_);
lean_dec_ref(v___y_2501_);
lean_dec_ref(v_k_2495_);
lean_dec_ref(v_code_2348_);
v_a_2523_ = lean_ctor_get(v___x_2521_, 0);
v_isSharedCheck_2530_ = !lean_is_exclusive(v___x_2521_);
if (v_isSharedCheck_2530_ == 0)
{
v___x_2525_ = v___x_2521_;
v_isShared_2526_ = v_isSharedCheck_2530_;
goto v_resetjp_2524_;
}
else
{
lean_inc(v_a_2523_);
lean_dec(v___x_2521_);
v___x_2525_ = lean_box(0);
v_isShared_2526_ = v_isSharedCheck_2530_;
goto v_resetjp_2524_;
}
v_resetjp_2524_:
{
lean_object* v___x_2528_; 
if (v_isShared_2526_ == 0)
{
v___x_2528_ = v___x_2525_;
goto v_reusejp_2527_;
}
else
{
lean_object* v_reuseFailAlloc_2529_; 
v_reuseFailAlloc_2529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2529_, 0, v_a_2523_);
v___x_2528_ = v_reuseFailAlloc_2529_;
goto v_reusejp_2527_;
}
v_reusejp_2527_:
{
return v___x_2528_;
}
}
}
}
else
{
lean_object* v_a_2531_; lean_object* v___x_2533_; uint8_t v_isShared_2534_; uint8_t v_isSharedCheck_2538_; 
lean_dec(v_a_2508_);
lean_dec_ref(v___y_2501_);
lean_dec_ref(v_k_2495_);
lean_dec_ref(v_code_2348_);
v_a_2531_ = lean_ctor_get(v___x_2519_, 0);
v_isSharedCheck_2538_ = !lean_is_exclusive(v___x_2519_);
if (v_isSharedCheck_2538_ == 0)
{
v___x_2533_ = v___x_2519_;
v_isShared_2534_ = v_isSharedCheck_2538_;
goto v_resetjp_2532_;
}
else
{
lean_inc(v_a_2531_);
lean_dec(v___x_2519_);
v___x_2533_ = lean_box(0);
v_isShared_2534_ = v_isSharedCheck_2538_;
goto v_resetjp_2532_;
}
v_resetjp_2532_:
{
lean_object* v___x_2536_; 
if (v_isShared_2534_ == 0)
{
v___x_2536_ = v___x_2533_;
goto v_reusejp_2535_;
}
else
{
lean_object* v_reuseFailAlloc_2537_; 
v_reuseFailAlloc_2537_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2537_, 0, v_a_2531_);
v___x_2536_ = v_reuseFailAlloc_2537_;
goto v_reusejp_2535_;
}
v_reusejp_2535_:
{
return v___x_2536_;
}
}
}
}
else
{
lean_object* v_a_2539_; lean_object* v___x_2541_; uint8_t v_isShared_2542_; uint8_t v_isSharedCheck_2546_; 
lean_dec(v_a_2508_);
lean_dec_ref(v___y_2501_);
lean_dec_ref(v_k_2495_);
lean_dec_ref(v_code_2348_);
v_a_2539_ = lean_ctor_get(v___x_2517_, 0);
v_isSharedCheck_2546_ = !lean_is_exclusive(v___x_2517_);
if (v_isSharedCheck_2546_ == 0)
{
v___x_2541_ = v___x_2517_;
v_isShared_2542_ = v_isSharedCheck_2546_;
goto v_resetjp_2540_;
}
else
{
lean_inc(v_a_2539_);
lean_dec(v___x_2517_);
v___x_2541_ = lean_box(0);
v_isShared_2542_ = v_isSharedCheck_2546_;
goto v_resetjp_2540_;
}
v_resetjp_2540_:
{
lean_object* v___x_2544_; 
if (v_isShared_2542_ == 0)
{
v___x_2544_ = v___x_2541_;
goto v_reusejp_2543_;
}
else
{
lean_object* v_reuseFailAlloc_2545_; 
v_reuseFailAlloc_2545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2545_, 0, v_a_2539_);
v___x_2544_ = v_reuseFailAlloc_2545_;
goto v_reusejp_2543_;
}
v_reusejp_2543_:
{
return v___x_2544_;
}
}
}
}
}
}
else
{
uint8_t v___x_2547_; lean_object* v___x_2548_; lean_object* v_subst_2549_; lean_object* v___x_2550_; 
v___x_2547_ = 0;
v___x_2548_ = lean_st_ref_get(v___y_2497_);
v_subst_2549_ = lean_ctor_get(v___x_2548_, 0);
lean_inc_ref(v_subst_2549_);
lean_dec(v___x_2548_);
v___x_2550_ = l_Lean_Compiler_LCNF_normFunDeclImp(v___x_2506_, v___x_2547_, v_decl_2494_, v_subst_2549_, v___y_2499_, v___y_2500_, v___y_2501_, v___y_2502_);
lean_dec_ref(v_subst_2549_);
if (lean_ptr_tag(v___x_2550_) == 0)
{
lean_object* v_a_2551_; uint8_t v___x_2552_; 
v_a_2551_ = lean_ctor_get(v___x_2550_, 0);
lean_inc(v_a_2551_);
lean_dec_ref_known(v___x_2550_, 1);
v___x_2552_ = lean_unbox(v_a_2508_);
lean_dec(v_a_2508_);
v___y_2422_ = v_k_2495_;
v___y_2423_ = v___x_2552_;
v_decl_2424_ = v_a_2551_;
v___y_2425_ = v___y_2496_;
v___y_2426_ = v___y_2497_;
v___y_2427_ = v___y_2498_;
v___y_2428_ = v___y_2499_;
v___y_2429_ = v___y_2500_;
v___y_2430_ = v___y_2501_;
v___y_2431_ = v___y_2502_;
goto v___jp_2421_;
}
else
{
lean_object* v_a_2553_; lean_object* v___x_2555_; uint8_t v_isShared_2556_; uint8_t v_isSharedCheck_2560_; 
lean_dec(v_a_2508_);
lean_dec_ref(v___y_2501_);
lean_dec_ref(v_k_2495_);
lean_dec_ref(v_code_2348_);
v_a_2553_ = lean_ctor_get(v___x_2550_, 0);
v_isSharedCheck_2560_ = !lean_is_exclusive(v___x_2550_);
if (v_isSharedCheck_2560_ == 0)
{
v___x_2555_ = v___x_2550_;
v_isShared_2556_ = v_isSharedCheck_2560_;
goto v_resetjp_2554_;
}
else
{
lean_inc(v_a_2553_);
lean_dec(v___x_2550_);
v___x_2555_ = lean_box(0);
v_isShared_2556_ = v_isSharedCheck_2560_;
goto v_resetjp_2554_;
}
v_resetjp_2554_:
{
lean_object* v___x_2558_; 
if (v_isShared_2556_ == 0)
{
v___x_2558_ = v___x_2555_;
goto v_reusejp_2557_;
}
else
{
lean_object* v_reuseFailAlloc_2559_; 
v_reuseFailAlloc_2559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2559_, 0, v_a_2553_);
v___x_2558_ = v_reuseFailAlloc_2559_;
goto v_reusejp_2557_;
}
v_reusejp_2557_:
{
return v___x_2558_;
}
}
}
}
}
else
{
lean_object* v_a_2561_; lean_object* v___x_2563_; uint8_t v_isShared_2564_; uint8_t v_isSharedCheck_2568_; 
lean_dec_ref(v___y_2501_);
lean_dec_ref(v_k_2495_);
lean_dec_ref(v_decl_2494_);
lean_dec_ref(v_code_2348_);
v_a_2561_ = lean_ctor_get(v___x_2507_, 0);
v_isSharedCheck_2568_ = !lean_is_exclusive(v___x_2507_);
if (v_isSharedCheck_2568_ == 0)
{
v___x_2563_ = v___x_2507_;
v_isShared_2564_ = v_isSharedCheck_2568_;
goto v_resetjp_2562_;
}
else
{
lean_inc(v_a_2561_);
lean_dec(v___x_2507_);
v___x_2563_ = lean_box(0);
v_isShared_2564_ = v_isSharedCheck_2568_;
goto v_resetjp_2562_;
}
v_resetjp_2562_:
{
lean_object* v___x_2566_; 
if (v_isShared_2564_ == 0)
{
v___x_2566_ = v___x_2563_;
goto v_reusejp_2565_;
}
else
{
lean_object* v_reuseFailAlloc_2567_; 
v_reuseFailAlloc_2567_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2567_, 0, v_a_2561_);
v___x_2566_ = v_reuseFailAlloc_2567_;
goto v_reusejp_2565_;
}
v_reusejp_2565_:
{
return v___x_2566_;
}
}
}
}
v___jp_2569_:
{
lean_object* v___x_2580_; 
lean_inc_ref(v___y_2571_);
v___x_2580_ = l_Lean_Compiler_LCNF_Simp_ConstantFold_foldConstants(v___y_2571_, v___y_2574_, v___y_2578_, v___y_2577_, v___y_2573_);
if (lean_ptr_tag(v___x_2580_) == 0)
{
lean_object* v_a_2581_; 
v_a_2581_ = lean_ctor_get(v___x_2580_, 0);
lean_inc(v_a_2581_);
lean_dec_ref_known(v___x_2580_, 1);
if (lean_obj_tag(v_a_2581_) == 1)
{
lean_object* v_val_2582_; lean_object* v___x_2583_; 
lean_dec_ref(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec_ref(v_code_2348_);
v_val_2582_ = lean_ctor_get(v_a_2581_, 0);
lean_inc(v_val_2582_);
lean_dec_ref_known(v_a_2581_, 1);
v___x_2583_ = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_2576_);
if (lean_ptr_tag(v___x_2583_) == 0)
{
lean_object* v___x_2584_; 
lean_dec_ref_known(v___x_2583_, 1);
lean_inc_ref(v___y_2577_);
v___x_2584_ = l_Lean_Compiler_LCNF_Simp_simp(v___y_2575_, v___y_2572_, v___y_2576_, v___y_2579_, v___y_2574_, v___y_2578_, v___y_2577_, v___y_2573_);
if (lean_ptr_tag(v___x_2584_) == 0)
{
lean_object* v_a_2585_; lean_object* v___x_2586_; 
v_a_2585_ = lean_ctor_get(v___x_2584_, 0);
lean_inc(v_a_2585_);
lean_dec_ref_known(v___x_2584_, 1);
v___x_2586_ = l_Lean_Compiler_LCNF_Simp_attachCodeDecls(v_val_2582_, v_a_2585_, v___y_2572_, v___y_2576_, v___y_2579_, v___y_2574_, v___y_2578_, v___y_2577_, v___y_2573_);
lean_dec_ref(v___y_2577_);
lean_dec(v_val_2582_);
return v___x_2586_;
}
else
{
lean_dec(v_val_2582_);
lean_dec_ref(v___y_2577_);
return v___x_2584_;
}
}
else
{
lean_object* v_a_2587_; lean_object* v___x_2589_; uint8_t v_isShared_2590_; uint8_t v_isSharedCheck_2594_; 
lean_dec(v_val_2582_);
lean_dec_ref(v___y_2577_);
lean_dec_ref(v___y_2575_);
v_a_2587_ = lean_ctor_get(v___x_2583_, 0);
v_isSharedCheck_2594_ = !lean_is_exclusive(v___x_2583_);
if (v_isSharedCheck_2594_ == 0)
{
v___x_2589_ = v___x_2583_;
v_isShared_2590_ = v_isSharedCheck_2594_;
goto v_resetjp_2588_;
}
else
{
lean_inc(v_a_2587_);
lean_dec(v___x_2583_);
v___x_2589_ = lean_box(0);
v_isShared_2590_ = v_isSharedCheck_2594_;
goto v_resetjp_2588_;
}
v_resetjp_2588_:
{
lean_object* v___x_2592_; 
if (v_isShared_2590_ == 0)
{
v___x_2592_ = v___x_2589_;
goto v_reusejp_2591_;
}
else
{
lean_object* v_reuseFailAlloc_2593_; 
v_reuseFailAlloc_2593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2593_, 0, v_a_2587_);
v___x_2592_ = v_reuseFailAlloc_2593_;
goto v_reusejp_2591_;
}
v_reusejp_2591_:
{
return v___x_2592_;
}
}
}
}
else
{
lean_object* v___x_2595_; 
lean_dec(v_a_2581_);
lean_inc_ref(v___y_2571_);
v___x_2595_ = l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f(v___y_2571_, v___y_2572_, v___y_2576_, v___y_2579_, v___y_2574_, v___y_2578_, v___y_2577_, v___y_2573_);
if (lean_ptr_tag(v___x_2595_) == 0)
{
lean_object* v_a_2596_; 
v_a_2596_ = lean_ctor_get(v___x_2595_, 0);
lean_inc(v_a_2596_);
lean_dec_ref_known(v___x_2595_, 1);
if (lean_obj_tag(v_a_2596_) == 1)
{
lean_object* v_val_2597_; lean_object* v___x_2598_; 
lean_dec_ref(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec_ref(v_code_2348_);
v_val_2597_ = lean_ctor_get(v_a_2596_, 0);
lean_inc(v_val_2597_);
lean_dec_ref_known(v_a_2596_, 1);
v___x_2598_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2598_, 0, v_val_2597_);
lean_ctor_set(v___x_2598_, 1, v___y_2575_);
v_code_2348_ = v___x_2598_;
v_a_2349_ = v___y_2572_;
v_a_2350_ = v___y_2576_;
v_a_2351_ = v___y_2579_;
v_a_2352_ = v___y_2574_;
v_a_2353_ = v___y_2578_;
v_a_2354_ = v___y_2577_;
v_a_2355_ = v___y_2573_;
goto _start;
}
else
{
lean_object* v_fvarId_2600_; lean_object* v_value_2601_; lean_object* v___x_2602_; 
lean_dec(v_a_2596_);
v_fvarId_2600_ = lean_ctor_get(v___y_2571_, 0);
v_value_2601_ = lean_ctor_get(v___y_2571_, 3);
v___x_2602_ = l_Lean_Compiler_LCNF_Simp_elimVar_x3f___redArg(v_value_2601_);
if (lean_ptr_tag(v___x_2602_) == 0)
{
lean_object* v_a_2603_; 
v_a_2603_ = lean_ctor_get(v___x_2602_, 0);
lean_inc(v_a_2603_);
lean_dec_ref_known(v___x_2602_, 1);
if (lean_obj_tag(v_a_2603_) == 1)
{
lean_object* v_val_2604_; lean_object* v___x_2605_; 
lean_dec_ref(v___y_2570_);
lean_dec_ref(v_code_2348_);
v_val_2604_ = lean_ctor_get(v_a_2603_, 0);
lean_inc(v_val_2604_);
lean_dec_ref_known(v_a_2603_, 1);
lean_inc(v_fvarId_2600_);
v___x_2605_ = l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(v_fvarId_2600_, v_val_2604_, v___y_2576_, v___y_2574_, v___y_2578_, v___y_2577_, v___y_2573_);
if (lean_ptr_tag(v___x_2605_) == 0)
{
lean_object* v___x_2606_; 
lean_dec_ref_known(v___x_2605_, 1);
v___x_2606_ = l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg(v___y_2571_, v___y_2576_, v___y_2578_);
lean_dec_ref(v___y_2571_);
if (lean_ptr_tag(v___x_2606_) == 0)
{
lean_dec_ref_known(v___x_2606_, 1);
v_code_2348_ = v___y_2575_;
v_a_2349_ = v___y_2572_;
v_a_2350_ = v___y_2576_;
v_a_2351_ = v___y_2579_;
v_a_2352_ = v___y_2574_;
v_a_2353_ = v___y_2578_;
v_a_2354_ = v___y_2577_;
v_a_2355_ = v___y_2573_;
goto _start;
}
else
{
lean_object* v_a_2608_; lean_object* v___x_2610_; uint8_t v_isShared_2611_; uint8_t v_isSharedCheck_2615_; 
lean_dec_ref(v___y_2577_);
lean_dec_ref(v___y_2575_);
v_a_2608_ = lean_ctor_get(v___x_2606_, 0);
v_isSharedCheck_2615_ = !lean_is_exclusive(v___x_2606_);
if (v_isSharedCheck_2615_ == 0)
{
v___x_2610_ = v___x_2606_;
v_isShared_2611_ = v_isSharedCheck_2615_;
goto v_resetjp_2609_;
}
else
{
lean_inc(v_a_2608_);
lean_dec(v___x_2606_);
v___x_2610_ = lean_box(0);
v_isShared_2611_ = v_isSharedCheck_2615_;
goto v_resetjp_2609_;
}
v_resetjp_2609_:
{
lean_object* v___x_2613_; 
if (v_isShared_2611_ == 0)
{
v___x_2613_ = v___x_2610_;
goto v_reusejp_2612_;
}
else
{
lean_object* v_reuseFailAlloc_2614_; 
v_reuseFailAlloc_2614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2614_, 0, v_a_2608_);
v___x_2613_ = v_reuseFailAlloc_2614_;
goto v_reusejp_2612_;
}
v_reusejp_2612_:
{
return v___x_2613_;
}
}
}
}
else
{
lean_object* v_a_2616_; lean_object* v___x_2618_; uint8_t v_isShared_2619_; uint8_t v_isSharedCheck_2623_; 
lean_dec_ref(v___y_2577_);
lean_dec_ref(v___y_2575_);
lean_dec_ref(v___y_2571_);
v_a_2616_ = lean_ctor_get(v___x_2605_, 0);
v_isSharedCheck_2623_ = !lean_is_exclusive(v___x_2605_);
if (v_isSharedCheck_2623_ == 0)
{
v___x_2618_ = v___x_2605_;
v_isShared_2619_ = v_isSharedCheck_2623_;
goto v_resetjp_2617_;
}
else
{
lean_inc(v_a_2616_);
lean_dec(v___x_2605_);
v___x_2618_ = lean_box(0);
v_isShared_2619_ = v_isSharedCheck_2623_;
goto v_resetjp_2617_;
}
v_resetjp_2617_:
{
lean_object* v___x_2621_; 
if (v_isShared_2619_ == 0)
{
v___x_2621_ = v___x_2618_;
goto v_reusejp_2620_;
}
else
{
lean_object* v_reuseFailAlloc_2622_; 
v_reuseFailAlloc_2622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2622_, 0, v_a_2616_);
v___x_2621_ = v_reuseFailAlloc_2622_;
goto v_reusejp_2620_;
}
v_reusejp_2620_:
{
return v___x_2621_;
}
}
}
}
else
{
lean_object* v___x_2624_; 
lean_dec(v_a_2603_);
lean_inc_ref(v___y_2575_);
lean_inc_ref(v___y_2571_);
v___x_2624_ = l_Lean_Compiler_LCNF_Simp_inlineApp_x3f(v___y_2571_, v___y_2575_, v___y_2572_, v___y_2576_, v___y_2579_, v___y_2574_, v___y_2578_, v___y_2577_, v___y_2573_);
if (lean_ptr_tag(v___x_2624_) == 0)
{
lean_object* v_a_2625_; 
v_a_2625_ = lean_ctor_get(v___x_2624_, 0);
lean_inc(v_a_2625_);
lean_dec_ref_known(v___x_2624_, 1);
if (lean_obj_tag(v_a_2625_) == 1)
{
lean_object* v_val_2626_; lean_object* v___x_2627_; 
lean_dec_ref(v___y_2577_);
lean_dec_ref(v___y_2575_);
lean_dec_ref(v___y_2570_);
lean_dec_ref(v_code_2348_);
v_val_2626_ = lean_ctor_get(v_a_2625_, 0);
lean_inc(v_val_2626_);
lean_dec_ref_known(v_a_2625_, 1);
v___x_2627_ = l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg(v___y_2571_, v___y_2576_, v___y_2578_);
lean_dec_ref(v___y_2571_);
if (lean_ptr_tag(v___x_2627_) == 0)
{
lean_object* v___x_2629_; uint8_t v_isShared_2630_; uint8_t v_isSharedCheck_2634_; 
v_isSharedCheck_2634_ = !lean_is_exclusive(v___x_2627_);
if (v_isSharedCheck_2634_ == 0)
{
lean_object* v_unused_2635_; 
v_unused_2635_ = lean_ctor_get(v___x_2627_, 0);
lean_dec(v_unused_2635_);
v___x_2629_ = v___x_2627_;
v_isShared_2630_ = v_isSharedCheck_2634_;
goto v_resetjp_2628_;
}
else
{
lean_dec(v___x_2627_);
v___x_2629_ = lean_box(0);
v_isShared_2630_ = v_isSharedCheck_2634_;
goto v_resetjp_2628_;
}
v_resetjp_2628_:
{
lean_object* v___x_2632_; 
if (v_isShared_2630_ == 0)
{
lean_ctor_set(v___x_2629_, 0, v_val_2626_);
v___x_2632_ = v___x_2629_;
goto v_reusejp_2631_;
}
else
{
lean_object* v_reuseFailAlloc_2633_; 
v_reuseFailAlloc_2633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2633_, 0, v_val_2626_);
v___x_2632_ = v_reuseFailAlloc_2633_;
goto v_reusejp_2631_;
}
v_reusejp_2631_:
{
return v___x_2632_;
}
}
}
else
{
lean_object* v_a_2636_; lean_object* v___x_2638_; uint8_t v_isShared_2639_; uint8_t v_isSharedCheck_2643_; 
lean_dec(v_val_2626_);
v_a_2636_ = lean_ctor_get(v___x_2627_, 0);
v_isSharedCheck_2643_ = !lean_is_exclusive(v___x_2627_);
if (v_isSharedCheck_2643_ == 0)
{
v___x_2638_ = v___x_2627_;
v_isShared_2639_ = v_isSharedCheck_2643_;
goto v_resetjp_2637_;
}
else
{
lean_inc(v_a_2636_);
lean_dec(v___x_2627_);
v___x_2638_ = lean_box(0);
v_isShared_2639_ = v_isSharedCheck_2643_;
goto v_resetjp_2637_;
}
v_resetjp_2637_:
{
lean_object* v___x_2641_; 
if (v_isShared_2639_ == 0)
{
v___x_2641_ = v___x_2638_;
goto v_reusejp_2640_;
}
else
{
lean_object* v_reuseFailAlloc_2642_; 
v_reuseFailAlloc_2642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2642_, 0, v_a_2636_);
v___x_2641_ = v_reuseFailAlloc_2642_;
goto v_reusejp_2640_;
}
v_reusejp_2640_:
{
return v___x_2641_;
}
}
}
}
else
{
lean_object* v___x_2644_; 
lean_dec(v_a_2625_);
lean_inc(v_value_2601_);
v___x_2644_ = l_Lean_Compiler_LCNF_Simp_inlineProjInst_x3f(v_value_2601_, v___y_2572_, v___y_2576_, v___y_2579_, v___y_2574_, v___y_2578_, v___y_2577_, v___y_2573_);
if (lean_ptr_tag(v___x_2644_) == 0)
{
lean_object* v_a_2645_; 
v_a_2645_ = lean_ctor_get(v___x_2644_, 0);
lean_inc(v_a_2645_);
lean_dec_ref_known(v___x_2644_, 1);
if (lean_obj_tag(v_a_2645_) == 1)
{
lean_object* v_val_2646_; lean_object* v_fst_2647_; lean_object* v_snd_2648_; lean_object* v___x_2649_; 
lean_dec_ref(v___y_2570_);
lean_dec_ref(v_code_2348_);
v_val_2646_ = lean_ctor_get(v_a_2645_, 0);
lean_inc(v_val_2646_);
lean_dec_ref_known(v_a_2645_, 1);
v_fst_2647_ = lean_ctor_get(v_val_2646_, 0);
lean_inc(v_fst_2647_);
v_snd_2648_ = lean_ctor_get(v_val_2646_, 1);
lean_inc(v_snd_2648_);
lean_dec(v_val_2646_);
lean_inc(v_fvarId_2600_);
v___x_2649_ = l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(v_fvarId_2600_, v_snd_2648_, v___y_2576_, v___y_2574_, v___y_2578_, v___y_2577_, v___y_2573_);
if (lean_ptr_tag(v___x_2649_) == 0)
{
lean_object* v___x_2650_; 
lean_dec_ref_known(v___x_2649_, 1);
v___x_2650_ = l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg(v___y_2571_, v___y_2576_, v___y_2578_);
lean_dec_ref(v___y_2571_);
if (lean_ptr_tag(v___x_2650_) == 0)
{
lean_object* v___x_2651_; 
lean_dec_ref_known(v___x_2650_, 1);
lean_inc_ref(v___y_2577_);
v___x_2651_ = l_Lean_Compiler_LCNF_Simp_simp(v___y_2575_, v___y_2572_, v___y_2576_, v___y_2579_, v___y_2574_, v___y_2578_, v___y_2577_, v___y_2573_);
if (lean_ptr_tag(v___x_2651_) == 0)
{
lean_object* v_a_2652_; lean_object* v___x_2653_; 
v_a_2652_ = lean_ctor_get(v___x_2651_, 0);
lean_inc(v_a_2652_);
lean_dec_ref_known(v___x_2651_, 1);
v___x_2653_ = l_Lean_Compiler_LCNF_Simp_attachCodeDecls(v_fst_2647_, v_a_2652_, v___y_2572_, v___y_2576_, v___y_2579_, v___y_2574_, v___y_2578_, v___y_2577_, v___y_2573_);
lean_dec_ref(v___y_2577_);
lean_dec(v_fst_2647_);
return v___x_2653_;
}
else
{
lean_dec(v_fst_2647_);
lean_dec_ref(v___y_2577_);
return v___x_2651_;
}
}
else
{
lean_object* v_a_2654_; lean_object* v___x_2656_; uint8_t v_isShared_2657_; uint8_t v_isSharedCheck_2661_; 
lean_dec(v_fst_2647_);
lean_dec_ref(v___y_2577_);
lean_dec_ref(v___y_2575_);
v_a_2654_ = lean_ctor_get(v___x_2650_, 0);
v_isSharedCheck_2661_ = !lean_is_exclusive(v___x_2650_);
if (v_isSharedCheck_2661_ == 0)
{
v___x_2656_ = v___x_2650_;
v_isShared_2657_ = v_isSharedCheck_2661_;
goto v_resetjp_2655_;
}
else
{
lean_inc(v_a_2654_);
lean_dec(v___x_2650_);
v___x_2656_ = lean_box(0);
v_isShared_2657_ = v_isSharedCheck_2661_;
goto v_resetjp_2655_;
}
v_resetjp_2655_:
{
lean_object* v___x_2659_; 
if (v_isShared_2657_ == 0)
{
v___x_2659_ = v___x_2656_;
goto v_reusejp_2658_;
}
else
{
lean_object* v_reuseFailAlloc_2660_; 
v_reuseFailAlloc_2660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2660_, 0, v_a_2654_);
v___x_2659_ = v_reuseFailAlloc_2660_;
goto v_reusejp_2658_;
}
v_reusejp_2658_:
{
return v___x_2659_;
}
}
}
}
else
{
lean_object* v_a_2662_; lean_object* v___x_2664_; uint8_t v_isShared_2665_; uint8_t v_isSharedCheck_2669_; 
lean_dec(v_fst_2647_);
lean_dec_ref(v___y_2577_);
lean_dec_ref(v___y_2575_);
lean_dec_ref(v___y_2571_);
v_a_2662_ = lean_ctor_get(v___x_2649_, 0);
v_isSharedCheck_2669_ = !lean_is_exclusive(v___x_2649_);
if (v_isSharedCheck_2669_ == 0)
{
v___x_2664_ = v___x_2649_;
v_isShared_2665_ = v_isSharedCheck_2669_;
goto v_resetjp_2663_;
}
else
{
lean_inc(v_a_2662_);
lean_dec(v___x_2649_);
v___x_2664_ = lean_box(0);
v_isShared_2665_ = v_isSharedCheck_2669_;
goto v_resetjp_2663_;
}
v_resetjp_2663_:
{
lean_object* v___x_2667_; 
if (v_isShared_2665_ == 0)
{
v___x_2667_ = v___x_2664_;
goto v_reusejp_2666_;
}
else
{
lean_object* v_reuseFailAlloc_2668_; 
v_reuseFailAlloc_2668_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2668_, 0, v_a_2662_);
v___x_2667_ = v_reuseFailAlloc_2668_;
goto v_reusejp_2666_;
}
v_reusejp_2666_:
{
return v___x_2667_;
}
}
}
}
else
{
lean_object* v___x_2670_; 
lean_dec(v_a_2645_);
lean_inc_ref(v___y_2577_);
lean_inc_ref(v___y_2575_);
v___x_2670_ = l_Lean_Compiler_LCNF_Simp_simp(v___y_2575_, v___y_2572_, v___y_2576_, v___y_2579_, v___y_2574_, v___y_2578_, v___y_2577_, v___y_2573_);
if (lean_ptr_tag(v___x_2670_) == 0)
{
lean_object* v_a_2671_; lean_object* v___x_2672_; 
v_a_2671_ = lean_ctor_get(v___x_2670_, 0);
lean_inc(v_a_2671_);
lean_dec_ref_known(v___x_2670_, 1);
v___x_2672_ = l_Lean_Compiler_LCNF_Simp_isUsed___redArg(v_fvarId_2600_, v___y_2576_);
if (lean_ptr_tag(v___x_2672_) == 0)
{
lean_object* v_a_2673_; uint8_t v___x_2674_; 
v_a_2673_ = lean_ctor_get(v___x_2672_, 0);
lean_inc(v_a_2673_);
lean_dec_ref_known(v___x_2672_, 1);
v___x_2674_ = lean_unbox(v_a_2673_);
lean_dec(v_a_2673_);
if (v___x_2674_ == 0)
{
lean_object* v___x_2675_; 
lean_dec_ref(v___y_2577_);
lean_dec_ref(v___y_2575_);
lean_dec_ref(v___y_2570_);
lean_dec_ref(v_code_2348_);
v___x_2675_ = l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg(v___y_2571_, v___y_2576_, v___y_2578_);
lean_dec_ref(v___y_2571_);
if (lean_ptr_tag(v___x_2675_) == 0)
{
lean_object* v___x_2677_; uint8_t v_isShared_2678_; uint8_t v_isSharedCheck_2682_; 
v_isSharedCheck_2682_ = !lean_is_exclusive(v___x_2675_);
if (v_isSharedCheck_2682_ == 0)
{
lean_object* v_unused_2683_; 
v_unused_2683_ = lean_ctor_get(v___x_2675_, 0);
lean_dec(v_unused_2683_);
v___x_2677_ = v___x_2675_;
v_isShared_2678_ = v_isSharedCheck_2682_;
goto v_resetjp_2676_;
}
else
{
lean_dec(v___x_2675_);
v___x_2677_ = lean_box(0);
v_isShared_2678_ = v_isSharedCheck_2682_;
goto v_resetjp_2676_;
}
v_resetjp_2676_:
{
lean_object* v___x_2680_; 
if (v_isShared_2678_ == 0)
{
lean_ctor_set(v___x_2677_, 0, v_a_2671_);
v___x_2680_ = v___x_2677_;
goto v_reusejp_2679_;
}
else
{
lean_object* v_reuseFailAlloc_2681_; 
v_reuseFailAlloc_2681_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2681_, 0, v_a_2671_);
v___x_2680_ = v_reuseFailAlloc_2681_;
goto v_reusejp_2679_;
}
v_reusejp_2679_:
{
return v___x_2680_;
}
}
}
else
{
lean_object* v_a_2684_; lean_object* v___x_2686_; uint8_t v_isShared_2687_; uint8_t v_isSharedCheck_2691_; 
lean_dec(v_a_2671_);
v_a_2684_ = lean_ctor_get(v___x_2675_, 0);
v_isSharedCheck_2691_ = !lean_is_exclusive(v___x_2675_);
if (v_isSharedCheck_2691_ == 0)
{
v___x_2686_ = v___x_2675_;
v_isShared_2687_ = v_isSharedCheck_2691_;
goto v_resetjp_2685_;
}
else
{
lean_inc(v_a_2684_);
lean_dec(v___x_2675_);
v___x_2686_ = lean_box(0);
v_isShared_2687_ = v_isSharedCheck_2691_;
goto v_resetjp_2685_;
}
v_resetjp_2685_:
{
lean_object* v___x_2689_; 
if (v_isShared_2687_ == 0)
{
v___x_2689_ = v___x_2686_;
goto v_reusejp_2688_;
}
else
{
lean_object* v_reuseFailAlloc_2690_; 
v_reuseFailAlloc_2690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2690_, 0, v_a_2684_);
v___x_2689_ = v_reuseFailAlloc_2690_;
goto v_reusejp_2688_;
}
v_reusejp_2688_:
{
return v___x_2689_;
}
}
}
}
else
{
lean_object* v___x_2692_; 
lean_inc_ref(v___y_2571_);
v___x_2692_ = l_Lean_Compiler_LCNF_Simp_markUsedLetDecl(v___y_2571_, v___y_2572_, v___y_2576_, v___y_2579_, v___y_2574_, v___y_2578_, v___y_2577_, v___y_2573_);
lean_dec_ref(v___y_2577_);
if (lean_ptr_tag(v___x_2692_) == 0)
{
lean_object* v___x_2694_; uint8_t v_isShared_2695_; uint8_t v_isSharedCheck_2713_; 
v_isSharedCheck_2713_ = !lean_is_exclusive(v___x_2692_);
if (v_isSharedCheck_2713_ == 0)
{
lean_object* v_unused_2714_; 
v_unused_2714_ = lean_ctor_get(v___x_2692_, 0);
lean_dec(v_unused_2714_);
v___x_2694_ = v___x_2692_;
v_isShared_2695_ = v_isSharedCheck_2713_;
goto v_resetjp_2693_;
}
else
{
lean_dec(v___x_2692_);
v___x_2694_ = lean_box(0);
v_isShared_2695_ = v_isSharedCheck_2713_;
goto v_resetjp_2693_;
}
v_resetjp_2693_:
{
size_t v___x_2696_; size_t v___x_2697_; uint8_t v___x_2698_; 
v___x_2696_ = lean_ptr_addr(v___y_2575_);
lean_dec_ref(v___y_2575_);
v___x_2697_ = lean_ptr_addr(v_a_2671_);
v___x_2698_ = lean_usize_dec_eq(v___x_2696_, v___x_2697_);
if (v___x_2698_ == 0)
{
lean_object* v___x_2699_; lean_object* v___x_2701_; 
lean_dec_ref(v___y_2570_);
lean_dec_ref(v_code_2348_);
v___x_2699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2699_, 0, v___y_2571_);
lean_ctor_set(v___x_2699_, 1, v_a_2671_);
if (v_isShared_2695_ == 0)
{
lean_ctor_set(v___x_2694_, 0, v___x_2699_);
v___x_2701_ = v___x_2694_;
goto v_reusejp_2700_;
}
else
{
lean_object* v_reuseFailAlloc_2702_; 
v_reuseFailAlloc_2702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2702_, 0, v___x_2699_);
v___x_2701_ = v_reuseFailAlloc_2702_;
goto v_reusejp_2700_;
}
v_reusejp_2700_:
{
return v___x_2701_;
}
}
else
{
size_t v___x_2703_; size_t v___x_2704_; uint8_t v___x_2705_; 
v___x_2703_ = lean_ptr_addr(v___y_2570_);
lean_dec_ref(v___y_2570_);
v___x_2704_ = lean_ptr_addr(v___y_2571_);
v___x_2705_ = lean_usize_dec_eq(v___x_2703_, v___x_2704_);
if (v___x_2705_ == 0)
{
lean_object* v___x_2706_; lean_object* v___x_2708_; 
lean_dec_ref(v_code_2348_);
v___x_2706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2706_, 0, v___y_2571_);
lean_ctor_set(v___x_2706_, 1, v_a_2671_);
if (v_isShared_2695_ == 0)
{
lean_ctor_set(v___x_2694_, 0, v___x_2706_);
v___x_2708_ = v___x_2694_;
goto v_reusejp_2707_;
}
else
{
lean_object* v_reuseFailAlloc_2709_; 
v_reuseFailAlloc_2709_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2709_, 0, v___x_2706_);
v___x_2708_ = v_reuseFailAlloc_2709_;
goto v_reusejp_2707_;
}
v_reusejp_2707_:
{
return v___x_2708_;
}
}
else
{
lean_object* v___x_2711_; 
lean_dec(v_a_2671_);
lean_dec_ref(v___y_2571_);
if (v_isShared_2695_ == 0)
{
lean_ctor_set(v___x_2694_, 0, v_code_2348_);
v___x_2711_ = v___x_2694_;
goto v_reusejp_2710_;
}
else
{
lean_object* v_reuseFailAlloc_2712_; 
v_reuseFailAlloc_2712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2712_, 0, v_code_2348_);
v___x_2711_ = v_reuseFailAlloc_2712_;
goto v_reusejp_2710_;
}
v_reusejp_2710_:
{
return v___x_2711_;
}
}
}
}
}
else
{
lean_object* v_a_2715_; lean_object* v___x_2717_; uint8_t v_isShared_2718_; uint8_t v_isSharedCheck_2722_; 
lean_dec(v_a_2671_);
lean_dec_ref(v___y_2575_);
lean_dec_ref(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec_ref(v_code_2348_);
v_a_2715_ = lean_ctor_get(v___x_2692_, 0);
v_isSharedCheck_2722_ = !lean_is_exclusive(v___x_2692_);
if (v_isSharedCheck_2722_ == 0)
{
v___x_2717_ = v___x_2692_;
v_isShared_2718_ = v_isSharedCheck_2722_;
goto v_resetjp_2716_;
}
else
{
lean_inc(v_a_2715_);
lean_dec(v___x_2692_);
v___x_2717_ = lean_box(0);
v_isShared_2718_ = v_isSharedCheck_2722_;
goto v_resetjp_2716_;
}
v_resetjp_2716_:
{
lean_object* v___x_2720_; 
if (v_isShared_2718_ == 0)
{
v___x_2720_ = v___x_2717_;
goto v_reusejp_2719_;
}
else
{
lean_object* v_reuseFailAlloc_2721_; 
v_reuseFailAlloc_2721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2721_, 0, v_a_2715_);
v___x_2720_ = v_reuseFailAlloc_2721_;
goto v_reusejp_2719_;
}
v_reusejp_2719_:
{
return v___x_2720_;
}
}
}
}
}
else
{
lean_object* v_a_2723_; lean_object* v___x_2725_; uint8_t v_isShared_2726_; uint8_t v_isSharedCheck_2730_; 
lean_dec(v_a_2671_);
lean_dec_ref(v___y_2577_);
lean_dec_ref(v___y_2575_);
lean_dec_ref(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec_ref(v_code_2348_);
v_a_2723_ = lean_ctor_get(v___x_2672_, 0);
v_isSharedCheck_2730_ = !lean_is_exclusive(v___x_2672_);
if (v_isSharedCheck_2730_ == 0)
{
v___x_2725_ = v___x_2672_;
v_isShared_2726_ = v_isSharedCheck_2730_;
goto v_resetjp_2724_;
}
else
{
lean_inc(v_a_2723_);
lean_dec(v___x_2672_);
v___x_2725_ = lean_box(0);
v_isShared_2726_ = v_isSharedCheck_2730_;
goto v_resetjp_2724_;
}
v_resetjp_2724_:
{
lean_object* v___x_2728_; 
if (v_isShared_2726_ == 0)
{
v___x_2728_ = v___x_2725_;
goto v_reusejp_2727_;
}
else
{
lean_object* v_reuseFailAlloc_2729_; 
v_reuseFailAlloc_2729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2729_, 0, v_a_2723_);
v___x_2728_ = v_reuseFailAlloc_2729_;
goto v_reusejp_2727_;
}
v_reusejp_2727_:
{
return v___x_2728_;
}
}
}
}
else
{
lean_dec_ref(v___y_2577_);
lean_dec_ref(v___y_2575_);
lean_dec_ref(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec_ref(v_code_2348_);
return v___x_2670_;
}
}
}
else
{
lean_object* v_a_2731_; lean_object* v___x_2733_; uint8_t v_isShared_2734_; uint8_t v_isSharedCheck_2738_; 
lean_dec_ref(v___y_2577_);
lean_dec_ref(v___y_2575_);
lean_dec_ref(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec_ref(v_code_2348_);
v_a_2731_ = lean_ctor_get(v___x_2644_, 0);
v_isSharedCheck_2738_ = !lean_is_exclusive(v___x_2644_);
if (v_isSharedCheck_2738_ == 0)
{
v___x_2733_ = v___x_2644_;
v_isShared_2734_ = v_isSharedCheck_2738_;
goto v_resetjp_2732_;
}
else
{
lean_inc(v_a_2731_);
lean_dec(v___x_2644_);
v___x_2733_ = lean_box(0);
v_isShared_2734_ = v_isSharedCheck_2738_;
goto v_resetjp_2732_;
}
v_resetjp_2732_:
{
lean_object* v___x_2736_; 
if (v_isShared_2734_ == 0)
{
v___x_2736_ = v___x_2733_;
goto v_reusejp_2735_;
}
else
{
lean_object* v_reuseFailAlloc_2737_; 
v_reuseFailAlloc_2737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2737_, 0, v_a_2731_);
v___x_2736_ = v_reuseFailAlloc_2737_;
goto v_reusejp_2735_;
}
v_reusejp_2735_:
{
return v___x_2736_;
}
}
}
}
}
else
{
lean_object* v_a_2739_; lean_object* v___x_2741_; uint8_t v_isShared_2742_; uint8_t v_isSharedCheck_2746_; 
lean_dec_ref(v___y_2577_);
lean_dec_ref(v___y_2575_);
lean_dec_ref(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec_ref(v_code_2348_);
v_a_2739_ = lean_ctor_get(v___x_2624_, 0);
v_isSharedCheck_2746_ = !lean_is_exclusive(v___x_2624_);
if (v_isSharedCheck_2746_ == 0)
{
v___x_2741_ = v___x_2624_;
v_isShared_2742_ = v_isSharedCheck_2746_;
goto v_resetjp_2740_;
}
else
{
lean_inc(v_a_2739_);
lean_dec(v___x_2624_);
v___x_2741_ = lean_box(0);
v_isShared_2742_ = v_isSharedCheck_2746_;
goto v_resetjp_2740_;
}
v_resetjp_2740_:
{
lean_object* v___x_2744_; 
if (v_isShared_2742_ == 0)
{
v___x_2744_ = v___x_2741_;
goto v_reusejp_2743_;
}
else
{
lean_object* v_reuseFailAlloc_2745_; 
v_reuseFailAlloc_2745_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2745_, 0, v_a_2739_);
v___x_2744_ = v_reuseFailAlloc_2745_;
goto v_reusejp_2743_;
}
v_reusejp_2743_:
{
return v___x_2744_;
}
}
}
}
}
else
{
lean_object* v_a_2747_; lean_object* v___x_2749_; uint8_t v_isShared_2750_; uint8_t v_isSharedCheck_2754_; 
lean_dec_ref(v___y_2577_);
lean_dec_ref(v___y_2575_);
lean_dec_ref(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec_ref(v_code_2348_);
v_a_2747_ = lean_ctor_get(v___x_2602_, 0);
v_isSharedCheck_2754_ = !lean_is_exclusive(v___x_2602_);
if (v_isSharedCheck_2754_ == 0)
{
v___x_2749_ = v___x_2602_;
v_isShared_2750_ = v_isSharedCheck_2754_;
goto v_resetjp_2748_;
}
else
{
lean_inc(v_a_2747_);
lean_dec(v___x_2602_);
v___x_2749_ = lean_box(0);
v_isShared_2750_ = v_isSharedCheck_2754_;
goto v_resetjp_2748_;
}
v_resetjp_2748_:
{
lean_object* v___x_2752_; 
if (v_isShared_2750_ == 0)
{
v___x_2752_ = v___x_2749_;
goto v_reusejp_2751_;
}
else
{
lean_object* v_reuseFailAlloc_2753_; 
v_reuseFailAlloc_2753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2753_, 0, v_a_2747_);
v___x_2752_ = v_reuseFailAlloc_2753_;
goto v_reusejp_2751_;
}
v_reusejp_2751_:
{
return v___x_2752_;
}
}
}
}
}
else
{
lean_object* v_a_2755_; lean_object* v___x_2757_; uint8_t v_isShared_2758_; uint8_t v_isSharedCheck_2762_; 
lean_dec_ref(v___y_2577_);
lean_dec_ref(v___y_2575_);
lean_dec_ref(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec_ref(v_code_2348_);
v_a_2755_ = lean_ctor_get(v___x_2595_, 0);
v_isSharedCheck_2762_ = !lean_is_exclusive(v___x_2595_);
if (v_isSharedCheck_2762_ == 0)
{
v___x_2757_ = v___x_2595_;
v_isShared_2758_ = v_isSharedCheck_2762_;
goto v_resetjp_2756_;
}
else
{
lean_inc(v_a_2755_);
lean_dec(v___x_2595_);
v___x_2757_ = lean_box(0);
v_isShared_2758_ = v_isSharedCheck_2762_;
goto v_resetjp_2756_;
}
v_resetjp_2756_:
{
lean_object* v___x_2760_; 
if (v_isShared_2758_ == 0)
{
v___x_2760_ = v___x_2757_;
goto v_reusejp_2759_;
}
else
{
lean_object* v_reuseFailAlloc_2761_; 
v_reuseFailAlloc_2761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2761_, 0, v_a_2755_);
v___x_2760_ = v_reuseFailAlloc_2761_;
goto v_reusejp_2759_;
}
v_reusejp_2759_:
{
return v___x_2760_;
}
}
}
}
}
else
{
lean_object* v_a_2763_; lean_object* v___x_2765_; uint8_t v_isShared_2766_; uint8_t v_isSharedCheck_2770_; 
lean_dec_ref(v___y_2577_);
lean_dec_ref(v___y_2575_);
lean_dec_ref(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec_ref(v_code_2348_);
v_a_2763_ = lean_ctor_get(v___x_2580_, 0);
v_isSharedCheck_2770_ = !lean_is_exclusive(v___x_2580_);
if (v_isSharedCheck_2770_ == 0)
{
v___x_2765_ = v___x_2580_;
v_isShared_2766_ = v_isSharedCheck_2770_;
goto v_resetjp_2764_;
}
else
{
lean_inc(v_a_2763_);
lean_dec(v___x_2580_);
v___x_2765_ = lean_box(0);
v_isShared_2766_ = v_isSharedCheck_2770_;
goto v_resetjp_2764_;
}
v_resetjp_2764_:
{
lean_object* v___x_2768_; 
if (v_isShared_2766_ == 0)
{
v___x_2768_ = v___x_2765_;
goto v_reusejp_2767_;
}
else
{
lean_object* v_reuseFailAlloc_2769_; 
v_reuseFailAlloc_2769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2769_, 0, v_a_2763_);
v___x_2768_ = v_reuseFailAlloc_2769_;
goto v_reusejp_2767_;
}
v_reusejp_2767_:
{
return v___x_2768_;
}
}
}
}
v___jp_2771_:
{
uint8_t v___x_2786_; 
v___x_2786_ = l_Lean_Expr_isErased(v_type_2777_);
lean_dec_ref(v_type_2777_);
if (v___x_2786_ == 0)
{
lean_dec(v_value_2778_);
lean_dec(v_fvarId_2776_);
v___y_2570_ = v___y_2772_;
v___y_2571_ = v_decl_2775_;
v___y_2572_ = v___y_2779_;
v___y_2573_ = v___y_2785_;
v___y_2574_ = v___y_2782_;
v___y_2575_ = v___y_2774_;
v___y_2576_ = v___y_2780_;
v___y_2577_ = v___y_2784_;
v___y_2578_ = v___y_2783_;
v___y_2579_ = v___y_2781_;
goto v___jp_2569_;
}
else
{
lean_object* v___x_2787_; uint8_t v___x_2788_; 
v___x_2787_ = lean_box(1);
v___x_2788_ = l_Lean_Compiler_LCNF_instBEqLetValue_beq(v___y_2773_, v_value_2778_, v___x_2787_);
lean_dec(v_value_2778_);
if (v___x_2788_ == 0)
{
lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v_subst_2791_; lean_object* v_used_2792_; lean_object* v_binderRenaming_2793_; lean_object* v_funDeclInfoMap_2794_; uint8_t v_simplified_2795_; lean_object* v_visited_2796_; lean_object* v_inline_2797_; lean_object* v_inlineLocal_2798_; lean_object* v___x_2800_; uint8_t v_isShared_2801_; uint8_t v_isSharedCheck_2817_; 
lean_dec_ref(v___y_2772_);
lean_dec_ref(v_code_2348_);
v___x_2789_ = lean_box(0);
v___x_2790_ = lean_st_ref_take(v___y_2780_);
v_subst_2791_ = lean_ctor_get(v___x_2790_, 0);
v_used_2792_ = lean_ctor_get(v___x_2790_, 1);
v_binderRenaming_2793_ = lean_ctor_get(v___x_2790_, 2);
v_funDeclInfoMap_2794_ = lean_ctor_get(v___x_2790_, 3);
v_simplified_2795_ = lean_ctor_get_uint8(v___x_2790_, sizeof(void*)*7);
v_visited_2796_ = lean_ctor_get(v___x_2790_, 4);
v_inline_2797_ = lean_ctor_get(v___x_2790_, 5);
v_inlineLocal_2798_ = lean_ctor_get(v___x_2790_, 6);
v_isSharedCheck_2817_ = !lean_is_exclusive(v___x_2790_);
if (v_isSharedCheck_2817_ == 0)
{
v___x_2800_ = v___x_2790_;
v_isShared_2801_ = v_isSharedCheck_2817_;
goto v_resetjp_2799_;
}
else
{
lean_inc(v_inlineLocal_2798_);
lean_inc(v_inline_2797_);
lean_inc(v_visited_2796_);
lean_inc(v_funDeclInfoMap_2794_);
lean_inc(v_binderRenaming_2793_);
lean_inc(v_used_2792_);
lean_inc(v_subst_2791_);
lean_dec(v___x_2790_);
v___x_2800_ = lean_box(0);
v_isShared_2801_ = v_isSharedCheck_2817_;
goto v_resetjp_2799_;
}
v_resetjp_2799_:
{
lean_object* v___x_2802_; lean_object* v___x_2804_; 
v___x_2802_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0___redArg(v_subst_2791_, v_fvarId_2776_, v___x_2789_);
if (v_isShared_2801_ == 0)
{
lean_ctor_set(v___x_2800_, 0, v___x_2802_);
v___x_2804_ = v___x_2800_;
goto v_reusejp_2803_;
}
else
{
lean_object* v_reuseFailAlloc_2816_; 
v_reuseFailAlloc_2816_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2816_, 0, v___x_2802_);
lean_ctor_set(v_reuseFailAlloc_2816_, 1, v_used_2792_);
lean_ctor_set(v_reuseFailAlloc_2816_, 2, v_binderRenaming_2793_);
lean_ctor_set(v_reuseFailAlloc_2816_, 3, v_funDeclInfoMap_2794_);
lean_ctor_set(v_reuseFailAlloc_2816_, 4, v_visited_2796_);
lean_ctor_set(v_reuseFailAlloc_2816_, 5, v_inline_2797_);
lean_ctor_set(v_reuseFailAlloc_2816_, 6, v_inlineLocal_2798_);
lean_ctor_set_uint8(v_reuseFailAlloc_2816_, sizeof(void*)*7, v_simplified_2795_);
v___x_2804_ = v_reuseFailAlloc_2816_;
goto v_reusejp_2803_;
}
v_reusejp_2803_:
{
lean_object* v___x_2805_; lean_object* v___x_2806_; 
v___x_2805_ = lean_st_ref_put(v___y_2780_, v___x_2804_);
v___x_2806_ = l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg(v_decl_2775_, v___y_2780_, v___y_2783_);
lean_dec_ref(v_decl_2775_);
if (lean_ptr_tag(v___x_2806_) == 0)
{
lean_dec_ref_known(v___x_2806_, 1);
v_code_2348_ = v___y_2774_;
v_a_2349_ = v___y_2779_;
v_a_2350_ = v___y_2780_;
v_a_2351_ = v___y_2781_;
v_a_2352_ = v___y_2782_;
v_a_2353_ = v___y_2783_;
v_a_2354_ = v___y_2784_;
v_a_2355_ = v___y_2785_;
goto _start;
}
else
{
lean_object* v_a_2808_; lean_object* v___x_2810_; uint8_t v_isShared_2811_; uint8_t v_isSharedCheck_2815_; 
lean_dec_ref(v___y_2784_);
lean_dec_ref(v___y_2774_);
v_a_2808_ = lean_ctor_get(v___x_2806_, 0);
v_isSharedCheck_2815_ = !lean_is_exclusive(v___x_2806_);
if (v_isSharedCheck_2815_ == 0)
{
v___x_2810_ = v___x_2806_;
v_isShared_2811_ = v_isSharedCheck_2815_;
goto v_resetjp_2809_;
}
else
{
lean_inc(v_a_2808_);
lean_dec(v___x_2806_);
v___x_2810_ = lean_box(0);
v_isShared_2811_ = v_isSharedCheck_2815_;
goto v_resetjp_2809_;
}
v_resetjp_2809_:
{
lean_object* v___x_2813_; 
if (v_isShared_2811_ == 0)
{
v___x_2813_ = v___x_2810_;
goto v_reusejp_2812_;
}
else
{
lean_object* v_reuseFailAlloc_2814_; 
v_reuseFailAlloc_2814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2814_, 0, v_a_2808_);
v___x_2813_ = v_reuseFailAlloc_2814_;
goto v_reusejp_2812_;
}
v_reusejp_2812_:
{
return v___x_2813_;
}
}
}
}
}
}
else
{
lean_dec(v_fvarId_2776_);
v___y_2570_ = v___y_2772_;
v___y_2571_ = v_decl_2775_;
v___y_2572_ = v___y_2779_;
v___y_2573_ = v___y_2785_;
v___y_2574_ = v___y_2782_;
v___y_2575_ = v___y_2774_;
v___y_2576_ = v___y_2780_;
v___y_2577_ = v___y_2784_;
v___y_2578_ = v___y_2783_;
v___y_2579_ = v___y_2781_;
goto v___jp_2569_;
}
}
}
v___jp_2818_:
{
lean_object* v_fvarId_2830_; lean_object* v_type_2831_; lean_object* v_value_2832_; lean_object* v___x_2833_; 
v_fvarId_2830_ = lean_ctor_get(v___y_2820_, 0);
v_type_2831_ = lean_ctor_get(v___y_2820_, 2);
v_value_2832_ = lean_ctor_get(v___y_2820_, 3);
lean_inc(v_value_2832_);
v___x_2833_ = l_Lean_Compiler_LCNF_Simp_simpValue_x3f___redArg(v_value_2832_, v___y_2823_, v___y_2825_, v___y_2826_, v___y_2827_, v___y_2828_, v___y_2829_);
if (lean_ptr_tag(v___x_2833_) == 0)
{
lean_object* v_a_2834_; 
v_a_2834_ = lean_ctor_get(v___x_2833_, 0);
lean_inc(v_a_2834_);
lean_dec_ref_known(v___x_2833_, 1);
if (lean_obj_tag(v_a_2834_) == 1)
{
lean_object* v_val_2835_; lean_object* v___x_2836_; 
v_val_2835_ = lean_ctor_get(v_a_2834_, 0);
lean_inc(v_val_2835_);
lean_dec_ref_known(v_a_2834_, 1);
v___x_2836_ = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_2824_);
if (lean_ptr_tag(v___x_2836_) == 0)
{
lean_object* v___x_2837_; 
lean_dec_ref_known(v___x_2836_, 1);
v___x_2837_ = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___y_2821_, v___y_2820_, v_val_2835_, v___y_2827_);
if (lean_ptr_tag(v___x_2837_) == 0)
{
lean_object* v_a_2838_; lean_object* v_fvarId_2839_; lean_object* v_type_2840_; lean_object* v_value_2841_; 
v_a_2838_ = lean_ctor_get(v___x_2837_, 0);
lean_inc(v_a_2838_);
lean_dec_ref_known(v___x_2837_, 1);
v_fvarId_2839_ = lean_ctor_get(v_a_2838_, 0);
lean_inc(v_fvarId_2839_);
v_type_2840_ = lean_ctor_get(v_a_2838_, 2);
lean_inc_ref(v_type_2840_);
v_value_2841_ = lean_ctor_get(v_a_2838_, 3);
lean_inc(v_value_2841_);
v___y_2772_ = v___y_2819_;
v___y_2773_ = v___y_2821_;
v___y_2774_ = v___y_2822_;
v_decl_2775_ = v_a_2838_;
v_fvarId_2776_ = v_fvarId_2839_;
v_type_2777_ = v_type_2840_;
v_value_2778_ = v_value_2841_;
v___y_2779_ = v___y_2823_;
v___y_2780_ = v___y_2824_;
v___y_2781_ = v___y_2825_;
v___y_2782_ = v___y_2826_;
v___y_2783_ = v___y_2827_;
v___y_2784_ = v___y_2828_;
v___y_2785_ = v___y_2829_;
goto v___jp_2771_;
}
else
{
lean_object* v_a_2842_; lean_object* v___x_2844_; uint8_t v_isShared_2845_; uint8_t v_isSharedCheck_2849_; 
lean_dec_ref(v___y_2828_);
lean_dec_ref(v___y_2822_);
lean_dec_ref(v___y_2819_);
lean_dec_ref(v_code_2348_);
v_a_2842_ = lean_ctor_get(v___x_2837_, 0);
v_isSharedCheck_2849_ = !lean_is_exclusive(v___x_2837_);
if (v_isSharedCheck_2849_ == 0)
{
v___x_2844_ = v___x_2837_;
v_isShared_2845_ = v_isSharedCheck_2849_;
goto v_resetjp_2843_;
}
else
{
lean_inc(v_a_2842_);
lean_dec(v___x_2837_);
v___x_2844_ = lean_box(0);
v_isShared_2845_ = v_isSharedCheck_2849_;
goto v_resetjp_2843_;
}
v_resetjp_2843_:
{
lean_object* v___x_2847_; 
if (v_isShared_2845_ == 0)
{
v___x_2847_ = v___x_2844_;
goto v_reusejp_2846_;
}
else
{
lean_object* v_reuseFailAlloc_2848_; 
v_reuseFailAlloc_2848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2848_, 0, v_a_2842_);
v___x_2847_ = v_reuseFailAlloc_2848_;
goto v_reusejp_2846_;
}
v_reusejp_2846_:
{
return v___x_2847_;
}
}
}
}
else
{
lean_object* v_a_2850_; lean_object* v___x_2852_; uint8_t v_isShared_2853_; uint8_t v_isSharedCheck_2857_; 
lean_dec(v_val_2835_);
lean_dec_ref(v___y_2828_);
lean_dec_ref(v___y_2822_);
lean_dec_ref(v___y_2820_);
lean_dec_ref(v___y_2819_);
lean_dec_ref(v_code_2348_);
v_a_2850_ = lean_ctor_get(v___x_2836_, 0);
v_isSharedCheck_2857_ = !lean_is_exclusive(v___x_2836_);
if (v_isSharedCheck_2857_ == 0)
{
v___x_2852_ = v___x_2836_;
v_isShared_2853_ = v_isSharedCheck_2857_;
goto v_resetjp_2851_;
}
else
{
lean_inc(v_a_2850_);
lean_dec(v___x_2836_);
v___x_2852_ = lean_box(0);
v_isShared_2853_ = v_isSharedCheck_2857_;
goto v_resetjp_2851_;
}
v_resetjp_2851_:
{
lean_object* v___x_2855_; 
if (v_isShared_2853_ == 0)
{
v___x_2855_ = v___x_2852_;
goto v_reusejp_2854_;
}
else
{
lean_object* v_reuseFailAlloc_2856_; 
v_reuseFailAlloc_2856_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2856_, 0, v_a_2850_);
v___x_2855_ = v_reuseFailAlloc_2856_;
goto v_reusejp_2854_;
}
v_reusejp_2854_:
{
return v___x_2855_;
}
}
}
}
else
{
lean_inc(v_value_2832_);
lean_inc_ref(v_type_2831_);
lean_inc(v_fvarId_2830_);
lean_dec(v_a_2834_);
v___y_2772_ = v___y_2819_;
v___y_2773_ = v___y_2821_;
v___y_2774_ = v___y_2822_;
v_decl_2775_ = v___y_2820_;
v_fvarId_2776_ = v_fvarId_2830_;
v_type_2777_ = v_type_2831_;
v_value_2778_ = v_value_2832_;
v___y_2779_ = v___y_2823_;
v___y_2780_ = v___y_2824_;
v___y_2781_ = v___y_2825_;
v___y_2782_ = v___y_2826_;
v___y_2783_ = v___y_2827_;
v___y_2784_ = v___y_2828_;
v___y_2785_ = v___y_2829_;
goto v___jp_2771_;
}
}
else
{
lean_object* v_a_2858_; lean_object* v___x_2860_; uint8_t v_isShared_2861_; uint8_t v_isSharedCheck_2865_; 
lean_dec_ref(v___y_2828_);
lean_dec_ref(v___y_2822_);
lean_dec_ref(v___y_2820_);
lean_dec_ref(v___y_2819_);
lean_dec_ref(v_code_2348_);
v_a_2858_ = lean_ctor_get(v___x_2833_, 0);
v_isSharedCheck_2865_ = !lean_is_exclusive(v___x_2833_);
if (v_isSharedCheck_2865_ == 0)
{
v___x_2860_ = v___x_2833_;
v_isShared_2861_ = v_isSharedCheck_2865_;
goto v_resetjp_2859_;
}
else
{
lean_inc(v_a_2858_);
lean_dec(v___x_2833_);
v___x_2860_ = lean_box(0);
v_isShared_2861_ = v_isSharedCheck_2865_;
goto v_resetjp_2859_;
}
v_resetjp_2859_:
{
lean_object* v___x_2863_; 
if (v_isShared_2861_ == 0)
{
v___x_2863_ = v___x_2860_;
goto v_reusejp_2862_;
}
else
{
lean_object* v_reuseFailAlloc_2864_; 
v_reuseFailAlloc_2864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2864_, 0, v_a_2858_);
v___x_2863_ = v_reuseFailAlloc_2864_;
goto v_reusejp_2862_;
}
v_reusejp_2862_:
{
return v___x_2863_;
}
}
}
}
v___jp_2866_:
{
uint8_t v___x_2871_; 
v___x_2871_ = l_Lean_instBEqFVarId_beq(v___y_2867_, v___y_2868_);
lean_dec(v___y_2867_);
if (v___x_2871_ == 0)
{
lean_object* v___x_2872_; lean_object* v___x_2873_; 
lean_dec_ref(v___y_2869_);
lean_dec_ref(v_code_2348_);
v___x_2872_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2872_, 0, v___y_2868_);
lean_ctor_set(v___x_2872_, 1, v___y_2870_);
v___x_2873_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2873_, 0, v___x_2872_);
return v___x_2873_;
}
else
{
size_t v___x_2874_; size_t v___x_2875_; uint8_t v___x_2876_; 
v___x_2874_ = lean_ptr_addr(v___y_2869_);
lean_dec_ref(v___y_2869_);
v___x_2875_ = lean_ptr_addr(v___y_2870_);
v___x_2876_ = lean_usize_dec_eq(v___x_2874_, v___x_2875_);
if (v___x_2876_ == 0)
{
lean_object* v___x_2877_; lean_object* v___x_2878_; 
lean_dec_ref(v_code_2348_);
v___x_2877_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2877_, 0, v___y_2868_);
lean_ctor_set(v___x_2877_, 1, v___y_2870_);
v___x_2878_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2878_, 0, v___x_2877_);
return v___x_2878_;
}
else
{
lean_object* v___x_2879_; 
lean_dec_ref(v___y_2870_);
lean_dec(v___y_2868_);
v___x_2879_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2879_, 0, v_code_2348_);
return v___x_2879_;
}
}
}
v___jp_2880_:
{
lean_object* v___x_2883_; 
v___x_2883_ = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_2881_);
if (lean_ptr_tag(v___x_2883_) == 0)
{
lean_object* v___x_2885_; uint8_t v_isShared_2886_; uint8_t v_isSharedCheck_2891_; 
v_isSharedCheck_2891_ = !lean_is_exclusive(v___x_2883_);
if (v_isSharedCheck_2891_ == 0)
{
lean_object* v_unused_2892_; 
v_unused_2892_ = lean_ctor_get(v___x_2883_, 0);
lean_dec(v_unused_2892_);
v___x_2885_ = v___x_2883_;
v_isShared_2886_ = v_isSharedCheck_2891_;
goto v_resetjp_2884_;
}
else
{
lean_dec(v___x_2883_);
v___x_2885_ = lean_box(0);
v_isShared_2886_ = v_isSharedCheck_2891_;
goto v_resetjp_2884_;
}
v_resetjp_2884_:
{
lean_object* v___x_2887_; lean_object* v___x_2889_; 
v___x_2887_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_2887_, 0, v___y_2882_);
if (v_isShared_2886_ == 0)
{
lean_ctor_set(v___x_2885_, 0, v___x_2887_);
v___x_2889_ = v___x_2885_;
goto v_reusejp_2888_;
}
else
{
lean_object* v_reuseFailAlloc_2890_; 
v_reuseFailAlloc_2890_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2890_, 0, v___x_2887_);
v___x_2889_ = v_reuseFailAlloc_2890_;
goto v_reusejp_2888_;
}
v_reusejp_2888_:
{
return v___x_2889_;
}
}
}
else
{
lean_object* v_a_2893_; lean_object* v___x_2895_; uint8_t v_isShared_2896_; uint8_t v_isSharedCheck_2900_; 
lean_dec_ref(v___y_2882_);
v_a_2893_ = lean_ctor_get(v___x_2883_, 0);
v_isSharedCheck_2900_ = !lean_is_exclusive(v___x_2883_);
if (v_isSharedCheck_2900_ == 0)
{
v___x_2895_ = v___x_2883_;
v_isShared_2896_ = v_isSharedCheck_2900_;
goto v_resetjp_2894_;
}
else
{
lean_inc(v_a_2893_);
lean_dec(v___x_2883_);
v___x_2895_ = lean_box(0);
v_isShared_2896_ = v_isSharedCheck_2900_;
goto v_resetjp_2894_;
}
v_resetjp_2894_:
{
lean_object* v___x_2898_; 
if (v_isShared_2896_ == 0)
{
v___x_2898_ = v___x_2895_;
goto v_reusejp_2897_;
}
else
{
lean_object* v_reuseFailAlloc_2899_; 
v_reuseFailAlloc_2899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2899_, 0, v_a_2893_);
v___x_2898_ = v_reuseFailAlloc_2899_;
goto v_reusejp_2897_;
}
v_reusejp_2897_:
{
return v___x_2898_;
}
}
}
}
v___jp_2901_:
{
uint8_t v___x_2911_; 
v___x_2911_ = lean_nat_dec_lt(v___y_2904_, v___y_2903_);
lean_dec(v___y_2904_);
if (v___x_2911_ == 0)
{
lean_dec_ref(v___y_2909_);
lean_dec_ref(v___y_2907_);
lean_dec(v___y_2903_);
v___y_2881_ = v___y_2905_;
v___y_2882_ = v___y_2910_;
goto v___jp_2880_;
}
else
{
lean_object* v___x_2912_; size_t v___x_2913_; size_t v___x_2914_; lean_object* v___x_2915_; 
v___x_2912_ = lean_box(0);
v___x_2913_ = ((size_t)0ULL);
v___x_2914_ = lean_usize_of_nat(v___y_2903_);
lean_dec(v___y_2903_);
v___x_2915_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10___redArg(v___y_2909_, v___x_2913_, v___x_2914_, v___x_2912_, v___y_2906_, v___y_2908_, v___y_2907_, v___y_2902_);
lean_dec_ref(v___y_2907_);
lean_dec_ref(v___y_2909_);
if (lean_ptr_tag(v___x_2915_) == 0)
{
lean_dec_ref_known(v___x_2915_, 1);
v___y_2881_ = v___y_2905_;
v___y_2882_ = v___y_2910_;
goto v___jp_2880_;
}
else
{
lean_object* v_a_2916_; lean_object* v___x_2918_; uint8_t v_isShared_2919_; uint8_t v_isSharedCheck_2923_; 
lean_dec_ref(v___y_2910_);
v_a_2916_ = lean_ctor_get(v___x_2915_, 0);
v_isSharedCheck_2923_ = !lean_is_exclusive(v___x_2915_);
if (v_isSharedCheck_2923_ == 0)
{
v___x_2918_ = v___x_2915_;
v_isShared_2919_ = v_isSharedCheck_2923_;
goto v_resetjp_2917_;
}
else
{
lean_inc(v_a_2916_);
lean_dec(v___x_2915_);
v___x_2918_ = lean_box(0);
v_isShared_2919_ = v_isSharedCheck_2923_;
goto v_resetjp_2917_;
}
v_resetjp_2917_:
{
lean_object* v___x_2921_; 
if (v_isShared_2919_ == 0)
{
v___x_2921_ = v___x_2918_;
goto v_reusejp_2920_;
}
else
{
lean_object* v_reuseFailAlloc_2922_; 
v_reuseFailAlloc_2922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2922_, 0, v_a_2916_);
v___x_2921_ = v_reuseFailAlloc_2922_;
goto v_reusejp_2920_;
}
v_reusejp_2920_:
{
return v___x_2921_;
}
}
}
}
}
v___jp_2924_:
{
lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; 
v___x_2929_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2929_, 0, v___y_2925_);
lean_ctor_set(v___x_2929_, 1, v___y_2928_);
lean_ctor_set(v___x_2929_, 2, v___y_2926_);
lean_ctor_set(v___x_2929_, 3, v___y_2927_);
v___x_2930_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2930_, 0, v___x_2929_);
v___x_2931_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2931_, 0, v___x_2930_);
return v___x_2931_;
}
v___jp_2932_:
{
lean_object* v___x_2946_; uint8_t v___x_2947_; 
v___x_2946_ = lean_array_get_size(v___y_2939_);
v___x_2947_ = lean_nat_dec_lt(v___y_2935_, v___x_2946_);
if (v___x_2947_ == 0)
{
lean_dec(v___y_2938_);
lean_dec(v___y_2937_);
lean_dec_ref(v___y_2936_);
lean_dec_ref(v___y_2934_);
lean_dec(v___y_2933_);
lean_dec_ref(v_code_2348_);
v___y_2902_ = v___y_2945_;
v___y_2903_ = v___x_2946_;
v___y_2904_ = v___y_2935_;
v___y_2905_ = v___y_2941_;
v___y_2906_ = v___y_2942_;
v___y_2907_ = v___y_2944_;
v___y_2908_ = v___y_2943_;
v___y_2909_ = v___y_2939_;
v___y_2910_ = v___y_2940_;
goto v___jp_2901_;
}
else
{
if (v___x_2947_ == 0)
{
lean_dec(v___y_2938_);
lean_dec(v___y_2937_);
lean_dec_ref(v___y_2936_);
lean_dec_ref(v___y_2934_);
lean_dec(v___y_2933_);
lean_dec_ref(v_code_2348_);
v___y_2902_ = v___y_2945_;
v___y_2903_ = v___x_2946_;
v___y_2904_ = v___y_2935_;
v___y_2905_ = v___y_2941_;
v___y_2906_ = v___y_2942_;
v___y_2907_ = v___y_2944_;
v___y_2908_ = v___y_2943_;
v___y_2909_ = v___y_2939_;
v___y_2910_ = v___y_2940_;
goto v___jp_2901_;
}
else
{
size_t v___x_2948_; size_t v___x_2949_; uint8_t v___x_2950_; 
v___x_2948_ = ((size_t)0ULL);
v___x_2949_ = lean_usize_of_nat(v___x_2946_);
v___x_2950_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__11(v___y_2939_, v___x_2948_, v___x_2949_);
if (v___x_2950_ == 0)
{
lean_dec(v___y_2938_);
lean_dec(v___y_2937_);
lean_dec_ref(v___y_2936_);
lean_dec_ref(v___y_2934_);
lean_dec(v___y_2933_);
lean_dec_ref(v_code_2348_);
v___y_2902_ = v___y_2945_;
v___y_2903_ = v___x_2946_;
v___y_2904_ = v___y_2935_;
v___y_2905_ = v___y_2941_;
v___y_2906_ = v___y_2942_;
v___y_2907_ = v___y_2944_;
v___y_2908_ = v___y_2943_;
v___y_2909_ = v___y_2939_;
v___y_2910_ = v___y_2940_;
goto v___jp_2901_;
}
else
{
lean_object* v___x_2951_; 
lean_dec_ref(v___y_2944_);
lean_dec(v___y_2935_);
lean_inc(v___y_2938_);
v___x_2951_ = l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(v___y_2938_, v___y_2941_);
if (lean_ptr_tag(v___x_2951_) == 0)
{
lean_object* v___x_2953_; uint8_t v_isShared_2954_; uint8_t v_isSharedCheck_2965_; 
v_isSharedCheck_2965_ = !lean_is_exclusive(v___x_2951_);
if (v_isSharedCheck_2965_ == 0)
{
lean_object* v_unused_2966_; 
v_unused_2966_ = lean_ctor_get(v___x_2951_, 0);
lean_dec(v_unused_2966_);
v___x_2953_ = v___x_2951_;
v_isShared_2954_ = v_isSharedCheck_2965_;
goto v_resetjp_2952_;
}
else
{
lean_dec(v___x_2951_);
v___x_2953_ = lean_box(0);
v_isShared_2954_ = v_isSharedCheck_2965_;
goto v_resetjp_2952_;
}
v_resetjp_2952_:
{
size_t v___x_2955_; size_t v___x_2956_; uint8_t v___x_2957_; 
v___x_2955_ = lean_ptr_addr(v___y_2934_);
lean_dec_ref(v___y_2934_);
v___x_2956_ = lean_ptr_addr(v___y_2939_);
v___x_2957_ = lean_usize_dec_eq(v___x_2955_, v___x_2956_);
if (v___x_2957_ == 0)
{
lean_del_object(v___x_2953_);
lean_dec_ref(v___y_2936_);
lean_dec(v___y_2933_);
lean_dec_ref(v_code_2348_);
v___y_2925_ = v___y_2937_;
v___y_2926_ = v___y_2938_;
v___y_2927_ = v___y_2939_;
v___y_2928_ = v___y_2940_;
goto v___jp_2924_;
}
else
{
size_t v___x_2958_; size_t v___x_2959_; uint8_t v___x_2960_; 
v___x_2958_ = lean_ptr_addr(v___y_2936_);
lean_dec_ref(v___y_2936_);
v___x_2959_ = lean_ptr_addr(v___y_2940_);
v___x_2960_ = lean_usize_dec_eq(v___x_2958_, v___x_2959_);
if (v___x_2960_ == 0)
{
lean_del_object(v___x_2953_);
lean_dec(v___y_2933_);
lean_dec_ref(v_code_2348_);
v___y_2925_ = v___y_2937_;
v___y_2926_ = v___y_2938_;
v___y_2927_ = v___y_2939_;
v___y_2928_ = v___y_2940_;
goto v___jp_2924_;
}
else
{
uint8_t v___x_2961_; 
v___x_2961_ = l_Lean_instBEqFVarId_beq(v___y_2933_, v___y_2938_);
lean_dec(v___y_2933_);
if (v___x_2961_ == 0)
{
lean_del_object(v___x_2953_);
lean_dec_ref(v_code_2348_);
v___y_2925_ = v___y_2937_;
v___y_2926_ = v___y_2938_;
v___y_2927_ = v___y_2939_;
v___y_2928_ = v___y_2940_;
goto v___jp_2924_;
}
else
{
lean_object* v___x_2963_; 
lean_dec_ref(v___y_2940_);
lean_dec_ref(v___y_2939_);
lean_dec(v___y_2938_);
lean_dec(v___y_2937_);
if (v_isShared_2954_ == 0)
{
lean_ctor_set(v___x_2953_, 0, v_code_2348_);
v___x_2963_ = v___x_2953_;
goto v_reusejp_2962_;
}
else
{
lean_object* v_reuseFailAlloc_2964_; 
v_reuseFailAlloc_2964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2964_, 0, v_code_2348_);
v___x_2963_ = v_reuseFailAlloc_2964_;
goto v_reusejp_2962_;
}
v_reusejp_2962_:
{
return v___x_2963_;
}
}
}
}
}
}
else
{
lean_object* v_a_2967_; lean_object* v___x_2969_; uint8_t v_isShared_2970_; uint8_t v_isSharedCheck_2974_; 
lean_dec_ref(v___y_2940_);
lean_dec_ref(v___y_2939_);
lean_dec(v___y_2938_);
lean_dec(v___y_2937_);
lean_dec_ref(v___y_2936_);
lean_dec_ref(v___y_2934_);
lean_dec(v___y_2933_);
lean_dec_ref(v_code_2348_);
v_a_2967_ = lean_ctor_get(v___x_2951_, 0);
v_isSharedCheck_2974_ = !lean_is_exclusive(v___x_2951_);
if (v_isSharedCheck_2974_ == 0)
{
v___x_2969_ = v___x_2951_;
v_isShared_2970_ = v_isSharedCheck_2974_;
goto v_resetjp_2968_;
}
else
{
lean_inc(v_a_2967_);
lean_dec(v___x_2951_);
v___x_2969_ = lean_box(0);
v_isShared_2970_ = v_isSharedCheck_2974_;
goto v_resetjp_2968_;
}
v_resetjp_2968_:
{
lean_object* v___x_2972_; 
if (v_isShared_2970_ == 0)
{
v___x_2972_ = v___x_2969_;
goto v_reusejp_2971_;
}
else
{
lean_object* v_reuseFailAlloc_2973_; 
v_reuseFailAlloc_2973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2973_, 0, v_a_2967_);
v___x_2972_ = v_reuseFailAlloc_2973_;
goto v_reusejp_2971_;
}
v_reusejp_2971_:
{
return v___x_2972_;
}
}
}
}
}
}
}
v___jp_2975_:
{
lean_object* v___x_2978_; 
v___x_2978_ = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_2976_);
if (lean_ptr_tag(v___x_2978_) == 0)
{
lean_object* v___x_2980_; uint8_t v_isShared_2981_; uint8_t v_isSharedCheck_2985_; 
v_isSharedCheck_2985_ = !lean_is_exclusive(v___x_2978_);
if (v_isSharedCheck_2985_ == 0)
{
lean_object* v_unused_2986_; 
v_unused_2986_ = lean_ctor_get(v___x_2978_, 0);
lean_dec(v_unused_2986_);
v___x_2980_ = v___x_2978_;
v_isShared_2981_ = v_isSharedCheck_2985_;
goto v_resetjp_2979_;
}
else
{
lean_dec(v___x_2978_);
v___x_2980_ = lean_box(0);
v_isShared_2981_ = v_isSharedCheck_2985_;
goto v_resetjp_2979_;
}
v_resetjp_2979_:
{
lean_object* v___x_2983_; 
if (v_isShared_2981_ == 0)
{
lean_ctor_set(v___x_2980_, 0, v___y_2977_);
v___x_2983_ = v___x_2980_;
goto v_reusejp_2982_;
}
else
{
lean_object* v_reuseFailAlloc_2984_; 
v_reuseFailAlloc_2984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2984_, 0, v___y_2977_);
v___x_2983_ = v_reuseFailAlloc_2984_;
goto v_reusejp_2982_;
}
v_reusejp_2982_:
{
return v___x_2983_;
}
}
}
else
{
lean_object* v_a_2987_; lean_object* v___x_2989_; uint8_t v_isShared_2990_; uint8_t v_isSharedCheck_2994_; 
lean_dec_ref(v___y_2977_);
v_a_2987_ = lean_ctor_get(v___x_2978_, 0);
v_isSharedCheck_2994_ = !lean_is_exclusive(v___x_2978_);
if (v_isSharedCheck_2994_ == 0)
{
v___x_2989_ = v___x_2978_;
v_isShared_2990_ = v_isSharedCheck_2994_;
goto v_resetjp_2988_;
}
else
{
lean_inc(v_a_2987_);
lean_dec(v___x_2978_);
v___x_2989_ = lean_box(0);
v_isShared_2990_ = v_isSharedCheck_2994_;
goto v_resetjp_2988_;
}
v_resetjp_2988_:
{
lean_object* v___x_2992_; 
if (v_isShared_2990_ == 0)
{
v___x_2992_ = v___x_2989_;
goto v_reusejp_2991_;
}
else
{
lean_object* v_reuseFailAlloc_2993_; 
v_reuseFailAlloc_2993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2993_, 0, v_a_2987_);
v___x_2992_ = v_reuseFailAlloc_2993_;
goto v_reusejp_2991_;
}
v_reusejp_2991_:
{
return v___x_2992_;
}
}
}
}
v___jp_2995_:
{
uint8_t v___x_3002_; 
v___x_3002_ = lean_nat_dec_lt(v___y_2998_, v___y_3001_);
lean_dec(v___y_2998_);
if (v___x_3002_ == 0)
{
lean_dec(v___y_3001_);
lean_dec_ref(v___y_3000_);
v___y_2976_ = v___y_2996_;
v___y_2977_ = v___y_2997_;
goto v___jp_2975_;
}
else
{
lean_object* v___x_3003_; size_t v___x_3004_; size_t v___x_3005_; lean_object* v___x_3006_; 
v___x_3003_ = lean_box(0);
v___x_3004_ = ((size_t)0ULL);
v___x_3005_ = lean_usize_of_nat(v___y_3001_);
lean_dec(v___y_3001_);
v___x_3006_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12___redArg(v___y_3000_, v___x_3004_, v___x_3005_, v___x_3003_, v___y_2999_);
lean_dec_ref(v___y_3000_);
if (lean_ptr_tag(v___x_3006_) == 0)
{
lean_dec_ref_known(v___x_3006_, 1);
v___y_2976_ = v___y_2996_;
v___y_2977_ = v___y_2997_;
goto v___jp_2975_;
}
else
{
lean_object* v_a_3007_; lean_object* v___x_3009_; uint8_t v_isShared_3010_; uint8_t v_isSharedCheck_3014_; 
lean_dec_ref(v___y_2997_);
v_a_3007_ = lean_ctor_get(v___x_3006_, 0);
v_isSharedCheck_3014_ = !lean_is_exclusive(v___x_3006_);
if (v_isSharedCheck_3014_ == 0)
{
v___x_3009_ = v___x_3006_;
v_isShared_3010_ = v_isSharedCheck_3014_;
goto v_resetjp_3008_;
}
else
{
lean_inc(v_a_3007_);
lean_dec(v___x_3006_);
v___x_3009_ = lean_box(0);
v_isShared_3010_ = v_isSharedCheck_3014_;
goto v_resetjp_3008_;
}
v_resetjp_3008_:
{
lean_object* v___x_3012_; 
if (v_isShared_3010_ == 0)
{
v___x_3012_ = v___x_3009_;
goto v_reusejp_3011_;
}
else
{
lean_object* v_reuseFailAlloc_3013_; 
v_reuseFailAlloc_3013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3013_, 0, v_a_3007_);
v___x_3012_ = v_reuseFailAlloc_3013_;
goto v_reusejp_3011_;
}
v_reusejp_3011_:
{
return v___x_3012_;
}
}
}
}
}
v___jp_3015_:
{
switch(lean_ptr_tag(v_code_2348_))
{
case 0:
{
lean_object* v_decl_3023_; lean_object* v_k_3024_; uint8_t v___x_3025_; uint8_t v___x_3026_; lean_object* v___x_3027_; 
v_decl_3023_ = lean_ctor_get(v_code_2348_, 0);
v_k_3024_ = lean_ctor_get(v_code_2348_, 1);
v___x_3025_ = 0;
v___x_3026_ = 0;
lean_inc_ref(v_decl_3023_);
v___x_3027_ = l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4___redArg(v___x_3025_, v___x_3026_, v_decl_3023_, v___y_3017_, v___y_3020_);
if (lean_ptr_tag(v___x_3027_) == 0)
{
lean_object* v_a_3028_; uint8_t v___x_3029_; 
v_a_3028_ = lean_ctor_get(v___x_3027_, 0);
lean_inc(v_a_3028_);
lean_dec_ref_known(v___x_3027_, 1);
v___x_3029_ = l_Lean_Compiler_LCNF_instBEqLetDecl_beq(v___x_3025_, v_decl_3023_, v_a_3028_);
if (v___x_3029_ == 0)
{
lean_object* v___x_3030_; 
v___x_3030_ = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_3017_);
if (lean_ptr_tag(v___x_3030_) == 0)
{
lean_dec_ref_known(v___x_3030_, 1);
lean_inc_ref(v_k_3024_);
lean_inc_ref(v_decl_3023_);
v___y_2819_ = v_decl_3023_;
v___y_2820_ = v_a_3028_;
v___y_2821_ = v___x_3025_;
v___y_2822_ = v_k_3024_;
v___y_2823_ = v___y_3016_;
v___y_2824_ = v___y_3017_;
v___y_2825_ = v___y_3018_;
v___y_2826_ = v___y_3019_;
v___y_2827_ = v___y_3020_;
v___y_2828_ = v___y_3021_;
v___y_2829_ = v___y_3022_;
goto v___jp_2818_;
}
else
{
lean_object* v_a_3031_; lean_object* v___x_3033_; uint8_t v_isShared_3034_; uint8_t v_isSharedCheck_3038_; 
lean_dec(v_a_3028_);
lean_dec_ref_known(v_code_2348_, 2);
lean_dec_ref(v___y_3021_);
v_a_3031_ = lean_ctor_get(v___x_3030_, 0);
v_isSharedCheck_3038_ = !lean_is_exclusive(v___x_3030_);
if (v_isSharedCheck_3038_ == 0)
{
v___x_3033_ = v___x_3030_;
v_isShared_3034_ = v_isSharedCheck_3038_;
goto v_resetjp_3032_;
}
else
{
lean_inc(v_a_3031_);
lean_dec(v___x_3030_);
v___x_3033_ = lean_box(0);
v_isShared_3034_ = v_isSharedCheck_3038_;
goto v_resetjp_3032_;
}
v_resetjp_3032_:
{
lean_object* v___x_3036_; 
if (v_isShared_3034_ == 0)
{
v___x_3036_ = v___x_3033_;
goto v_reusejp_3035_;
}
else
{
lean_object* v_reuseFailAlloc_3037_; 
v_reuseFailAlloc_3037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3037_, 0, v_a_3031_);
v___x_3036_ = v_reuseFailAlloc_3037_;
goto v_reusejp_3035_;
}
v_reusejp_3035_:
{
return v___x_3036_;
}
}
}
}
else
{
lean_inc_ref(v_k_3024_);
lean_inc_ref(v_decl_3023_);
v___y_2819_ = v_decl_3023_;
v___y_2820_ = v_a_3028_;
v___y_2821_ = v___x_3025_;
v___y_2822_ = v_k_3024_;
v___y_2823_ = v___y_3016_;
v___y_2824_ = v___y_3017_;
v___y_2825_ = v___y_3018_;
v___y_2826_ = v___y_3019_;
v___y_2827_ = v___y_3020_;
v___y_2828_ = v___y_3021_;
v___y_2829_ = v___y_3022_;
goto v___jp_2818_;
}
}
else
{
lean_object* v_a_3039_; lean_object* v___x_3041_; uint8_t v_isShared_3042_; uint8_t v_isSharedCheck_3046_; 
lean_dec_ref_known(v_code_2348_, 2);
lean_dec_ref(v___y_3021_);
v_a_3039_ = lean_ctor_get(v___x_3027_, 0);
v_isSharedCheck_3046_ = !lean_is_exclusive(v___x_3027_);
if (v_isSharedCheck_3046_ == 0)
{
v___x_3041_ = v___x_3027_;
v_isShared_3042_ = v_isSharedCheck_3046_;
goto v_resetjp_3040_;
}
else
{
lean_inc(v_a_3039_);
lean_dec(v___x_3027_);
v___x_3041_ = lean_box(0);
v_isShared_3042_ = v_isSharedCheck_3046_;
goto v_resetjp_3040_;
}
v_resetjp_3040_:
{
lean_object* v___x_3044_; 
if (v_isShared_3042_ == 0)
{
v___x_3044_ = v___x_3041_;
goto v_reusejp_3043_;
}
else
{
lean_object* v_reuseFailAlloc_3045_; 
v_reuseFailAlloc_3045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3045_, 0, v_a_3039_);
v___x_3044_ = v_reuseFailAlloc_3045_;
goto v_reusejp_3043_;
}
v_reusejp_3043_:
{
return v___x_3044_;
}
}
}
}
case 3:
{
lean_object* v_fvarId_3047_; lean_object* v_args_3048_; uint8_t v___x_3049_; uint8_t v___x_3050_; lean_object* v___x_3051_; lean_object* v_subst_3052_; lean_object* v___x_3053_; 
v_fvarId_3047_ = lean_ctor_get(v_code_2348_, 0);
v_args_3048_ = lean_ctor_get(v_code_2348_, 1);
v___x_3049_ = 0;
v___x_3050_ = 0;
v___x_3051_ = lean_st_ref_get(v___y_3017_);
v_subst_3052_ = lean_ctor_get(v___x_3051_, 0);
lean_inc_ref(v_subst_3052_);
lean_dec(v___x_3051_);
lean_inc(v_fvarId_3047_);
v___x_3053_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_3052_, v_fvarId_3047_, v___x_3050_);
lean_dec_ref(v_subst_3052_);
if (!lean_is_scalar(v___x_3053_))
{
lean_object* v_fvarId_3054_; lean_object* v___x_3055_; 
v_fvarId_3054_ = lean_ctor_get(v___x_3053_, 0);
lean_inc(v_fvarId_3054_);
lean_dec_ref_known(v___x_3053_, 1);
lean_inc_ref(v_args_3048_);
v___x_3055_ = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5___redArg(v___x_3049_, v___x_3050_, v_args_3048_, v___y_3017_);
if (lean_ptr_tag(v___x_3055_) == 0)
{
lean_object* v_a_3056_; lean_object* v___x_3057_; 
v_a_3056_ = lean_ctor_get(v___x_3055_, 0);
lean_inc_n(v_a_3056_, 2);
lean_dec_ref_known(v___x_3055_, 1);
v___x_3057_ = l_Lean_Compiler_LCNF_Simp_inlineJp_x3f(v_fvarId_3054_, v_a_3056_, v___y_3016_, v___y_3017_, v___y_3018_, v___y_3019_, v___y_3020_, v___y_3021_, v___y_3022_);
if (lean_ptr_tag(v___x_3057_) == 0)
{
lean_object* v_a_3058_; 
v_a_3058_ = lean_ctor_get(v___x_3057_, 0);
lean_inc(v_a_3058_);
lean_dec_ref_known(v___x_3057_, 1);
if (lean_obj_tag(v_a_3058_) == 1)
{
lean_object* v_val_3059_; 
lean_dec(v_a_3056_);
lean_dec(v_fvarId_3054_);
lean_dec_ref_known(v_code_2348_, 2);
v_val_3059_ = lean_ctor_get(v_a_3058_, 0);
lean_inc(v_val_3059_);
lean_dec_ref_known(v_a_3058_, 1);
v_code_2348_ = v_val_3059_;
v_a_2349_ = v___y_3016_;
v_a_2350_ = v___y_3017_;
v_a_2351_ = v___y_3018_;
v_a_2352_ = v___y_3019_;
v_a_2353_ = v___y_3020_;
v_a_2354_ = v___y_3021_;
v_a_2355_ = v___y_3022_;
goto _start;
}
else
{
lean_object* v___x_3061_; 
lean_dec(v_a_3058_);
lean_dec_ref(v___y_3021_);
lean_inc(v_fvarId_3054_);
v___x_3061_ = l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(v_fvarId_3054_, v___y_3017_);
if (lean_ptr_tag(v___x_3061_) == 0)
{
lean_object* v___x_3062_; lean_object* v___x_3063_; uint8_t v___x_3064_; 
lean_dec_ref_known(v___x_3061_, 1);
v___x_3062_ = lean_unsigned_to_nat(0u);
v___x_3063_ = lean_array_get_size(v_a_3056_);
v___x_3064_ = lean_nat_dec_lt(v___x_3062_, v___x_3063_);
if (v___x_3064_ == 0)
{
lean_inc_ref(v_args_3048_);
lean_inc(v_fvarId_3047_);
v___y_2867_ = v_fvarId_3047_;
v___y_2868_ = v_fvarId_3054_;
v___y_2869_ = v_args_3048_;
v___y_2870_ = v_a_3056_;
goto v___jp_2866_;
}
else
{
lean_object* v___x_3065_; size_t v___x_3066_; size_t v___x_3067_; lean_object* v___x_3068_; 
v___x_3065_ = lean_box(0);
v___x_3066_ = ((size_t)0ULL);
v___x_3067_ = lean_usize_of_nat(v___x_3063_);
v___x_3068_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6___redArg(v_a_3056_, v___x_3066_, v___x_3067_, v___x_3065_, v___y_3017_);
if (lean_ptr_tag(v___x_3068_) == 0)
{
lean_dec_ref_known(v___x_3068_, 1);
lean_inc_ref(v_args_3048_);
lean_inc(v_fvarId_3047_);
v___y_2867_ = v_fvarId_3047_;
v___y_2868_ = v_fvarId_3054_;
v___y_2869_ = v_args_3048_;
v___y_2870_ = v_a_3056_;
goto v___jp_2866_;
}
else
{
lean_object* v_a_3069_; lean_object* v___x_3071_; uint8_t v_isShared_3072_; uint8_t v_isSharedCheck_3076_; 
lean_dec(v_a_3056_);
lean_dec(v_fvarId_3054_);
lean_dec_ref_known(v_code_2348_, 2);
v_a_3069_ = lean_ctor_get(v___x_3068_, 0);
v_isSharedCheck_3076_ = !lean_is_exclusive(v___x_3068_);
if (v_isSharedCheck_3076_ == 0)
{
v___x_3071_ = v___x_3068_;
v_isShared_3072_ = v_isSharedCheck_3076_;
goto v_resetjp_3070_;
}
else
{
lean_inc(v_a_3069_);
lean_dec(v___x_3068_);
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
else
{
lean_object* v_a_3077_; lean_object* v___x_3079_; uint8_t v_isShared_3080_; uint8_t v_isSharedCheck_3084_; 
lean_dec(v_a_3056_);
lean_dec(v_fvarId_3054_);
lean_dec_ref_known(v_code_2348_, 2);
v_a_3077_ = lean_ctor_get(v___x_3061_, 0);
v_isSharedCheck_3084_ = !lean_is_exclusive(v___x_3061_);
if (v_isSharedCheck_3084_ == 0)
{
v___x_3079_ = v___x_3061_;
v_isShared_3080_ = v_isSharedCheck_3084_;
goto v_resetjp_3078_;
}
else
{
lean_inc(v_a_3077_);
lean_dec(v___x_3061_);
v___x_3079_ = lean_box(0);
v_isShared_3080_ = v_isSharedCheck_3084_;
goto v_resetjp_3078_;
}
v_resetjp_3078_:
{
lean_object* v___x_3082_; 
if (v_isShared_3080_ == 0)
{
v___x_3082_ = v___x_3079_;
goto v_reusejp_3081_;
}
else
{
lean_object* v_reuseFailAlloc_3083_; 
v_reuseFailAlloc_3083_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3083_, 0, v_a_3077_);
v___x_3082_ = v_reuseFailAlloc_3083_;
goto v_reusejp_3081_;
}
v_reusejp_3081_:
{
return v___x_3082_;
}
}
}
}
}
else
{
lean_object* v_a_3085_; lean_object* v___x_3087_; uint8_t v_isShared_3088_; uint8_t v_isSharedCheck_3092_; 
lean_dec(v_a_3056_);
lean_dec(v_fvarId_3054_);
lean_dec_ref_known(v_code_2348_, 2);
lean_dec_ref(v___y_3021_);
v_a_3085_ = lean_ctor_get(v___x_3057_, 0);
v_isSharedCheck_3092_ = !lean_is_exclusive(v___x_3057_);
if (v_isSharedCheck_3092_ == 0)
{
v___x_3087_ = v___x_3057_;
v_isShared_3088_ = v_isSharedCheck_3092_;
goto v_resetjp_3086_;
}
else
{
lean_inc(v_a_3085_);
lean_dec(v___x_3057_);
v___x_3087_ = lean_box(0);
v_isShared_3088_ = v_isSharedCheck_3092_;
goto v_resetjp_3086_;
}
v_resetjp_3086_:
{
lean_object* v___x_3090_; 
if (v_isShared_3088_ == 0)
{
v___x_3090_ = v___x_3087_;
goto v_reusejp_3089_;
}
else
{
lean_object* v_reuseFailAlloc_3091_; 
v_reuseFailAlloc_3091_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3091_, 0, v_a_3085_);
v___x_3090_ = v_reuseFailAlloc_3091_;
goto v_reusejp_3089_;
}
v_reusejp_3089_:
{
return v___x_3090_;
}
}
}
}
else
{
lean_object* v_a_3093_; lean_object* v___x_3095_; uint8_t v_isShared_3096_; uint8_t v_isSharedCheck_3100_; 
lean_dec(v_fvarId_3054_);
lean_dec_ref_known(v_code_2348_, 2);
lean_dec_ref(v___y_3021_);
v_a_3093_ = lean_ctor_get(v___x_3055_, 0);
v_isSharedCheck_3100_ = !lean_is_exclusive(v___x_3055_);
if (v_isSharedCheck_3100_ == 0)
{
v___x_3095_ = v___x_3055_;
v_isShared_3096_ = v_isSharedCheck_3100_;
goto v_resetjp_3094_;
}
else
{
lean_inc(v_a_3093_);
lean_dec(v___x_3055_);
v___x_3095_ = lean_box(0);
v_isShared_3096_ = v_isSharedCheck_3100_;
goto v_resetjp_3094_;
}
v_resetjp_3094_:
{
lean_object* v___x_3098_; 
if (v_isShared_3096_ == 0)
{
v___x_3098_ = v___x_3095_;
goto v_reusejp_3097_;
}
else
{
lean_object* v_reuseFailAlloc_3099_; 
v_reuseFailAlloc_3099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3099_, 0, v_a_3093_);
v___x_3098_ = v_reuseFailAlloc_3099_;
goto v_reusejp_3097_;
}
v_reusejp_3097_:
{
return v___x_3098_;
}
}
}
}
else
{
lean_object* v___x_3101_; 
lean_dec_ref_known(v_code_2348_, 2);
v___x_3101_ = l_Lean_Compiler_LCNF_mkReturnErased(v___x_3049_, v___y_3019_, v___y_3020_, v___y_3021_, v___y_3022_);
lean_dec_ref(v___y_3021_);
return v___x_3101_;
}
}
case 4:
{
lean_object* v_cases_3102_; lean_object* v___x_3103_; 
v_cases_3102_ = lean_ctor_get(v_code_2348_, 0);
lean_inc_ref(v_cases_3102_);
v___x_3103_ = l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f(v_cases_3102_, v___y_3016_, v___y_3017_, v___y_3018_, v___y_3019_, v___y_3020_, v___y_3021_, v___y_3022_);
if (lean_ptr_tag(v___x_3103_) == 0)
{
lean_object* v_a_3104_; lean_object* v___x_3106_; uint8_t v_isShared_3107_; uint8_t v_isSharedCheck_3176_; 
v_a_3104_ = lean_ctor_get(v___x_3103_, 0);
v_isSharedCheck_3176_ = !lean_is_exclusive(v___x_3103_);
if (v_isSharedCheck_3176_ == 0)
{
v___x_3106_ = v___x_3103_;
v_isShared_3107_ = v_isSharedCheck_3176_;
goto v_resetjp_3105_;
}
else
{
lean_inc(v_a_3104_);
lean_dec(v___x_3103_);
v___x_3106_ = lean_box(0);
v_isShared_3107_ = v_isSharedCheck_3176_;
goto v_resetjp_3105_;
}
v_resetjp_3105_:
{
if (lean_obj_tag(v_a_3104_) == 1)
{
lean_object* v_val_3108_; lean_object* v___x_3110_; 
lean_dec_ref_known(v_code_2348_, 1);
lean_dec_ref(v___y_3021_);
v_val_3108_ = lean_ctor_get(v_a_3104_, 0);
lean_inc(v_val_3108_);
lean_dec_ref_known(v_a_3104_, 1);
if (v_isShared_3107_ == 0)
{
lean_ctor_set(v___x_3106_, 0, v_val_3108_);
v___x_3110_ = v___x_3106_;
goto v_reusejp_3109_;
}
else
{
lean_object* v_reuseFailAlloc_3111_; 
v_reuseFailAlloc_3111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3111_, 0, v_val_3108_);
v___x_3110_ = v_reuseFailAlloc_3111_;
goto v_reusejp_3109_;
}
v_reusejp_3109_:
{
return v___x_3110_;
}
}
else
{
lean_object* v_typeName_3112_; lean_object* v_resultType_3113_; lean_object* v_discr_3114_; lean_object* v_alts_3115_; uint8_t v___x_3116_; uint8_t v___x_3117_; lean_object* v___x_3118_; lean_object* v_subst_3119_; lean_object* v___x_3120_; 
lean_del_object(v___x_3106_);
lean_dec(v_a_3104_);
v_typeName_3112_ = lean_ctor_get(v_cases_3102_, 0);
v_resultType_3113_ = lean_ctor_get(v_cases_3102_, 1);
v_discr_3114_ = lean_ctor_get(v_cases_3102_, 2);
v_alts_3115_ = lean_ctor_get(v_cases_3102_, 3);
v___x_3116_ = 0;
v___x_3117_ = 0;
v___x_3118_ = lean_st_ref_get(v___y_3017_);
v_subst_3119_ = lean_ctor_get(v___x_3118_, 0);
lean_inc_ref(v_subst_3119_);
lean_dec(v___x_3118_);
lean_inc(v_discr_3114_);
v___x_3120_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_3119_, v_discr_3114_, v___x_3117_);
lean_dec_ref(v_subst_3119_);
if (!lean_is_scalar(v___x_3120_))
{
lean_object* v_fvarId_3121_; lean_object* v___x_3122_; lean_object* v_subst_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; 
v_fvarId_3121_ = lean_ctor_get(v___x_3120_, 0);
lean_inc_n(v_fvarId_3121_, 2);
lean_dec_ref_known(v___x_3120_, 1);
v___x_3122_ = lean_st_ref_get(v___y_3017_);
v_subst_3123_ = lean_ctor_get(v___x_3122_, 0);
lean_inc_ref(v_subst_3123_);
lean_dec(v___x_3122_);
lean_inc_ref(v_resultType_3113_);
v___x_3124_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v___x_3116_, v_subst_3123_, v___x_3117_, v_resultType_3113_);
lean_dec_ref(v_subst_3123_);
v___x_3125_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_3115_);
v___x_3126_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Simp_simp_spec__8(v_fvarId_3121_, v___x_3125_, v_alts_3115_, v___y_3016_, v___y_3017_, v___y_3018_, v___y_3019_, v___y_3020_, v___y_3021_, v___y_3022_);
if (lean_ptr_tag(v___x_3126_) == 0)
{
lean_object* v_a_3127_; lean_object* v___x_3128_; 
v_a_3127_ = lean_ctor_get(v___x_3126_, 0);
lean_inc(v_a_3127_);
lean_dec_ref_known(v___x_3126_, 1);
v___x_3128_ = l_Lean_Compiler_LCNF_Simp_addDefaultAlt(v_a_3127_, v___y_3016_, v___y_3017_, v___y_3018_, v___y_3019_, v___y_3020_, v___y_3021_, v___y_3022_);
if (lean_ptr_tag(v___x_3128_) == 0)
{
lean_object* v_a_3129_; lean_object* v___x_3131_; uint8_t v_isShared_3132_; uint8_t v_isSharedCheck_3158_; 
v_a_3129_ = lean_ctor_get(v___x_3128_, 0);
v_isSharedCheck_3158_ = !lean_is_exclusive(v___x_3128_);
if (v_isSharedCheck_3158_ == 0)
{
v___x_3131_ = v___x_3128_;
v_isShared_3132_ = v_isSharedCheck_3158_;
goto v_resetjp_3130_;
}
else
{
lean_inc(v_a_3129_);
lean_dec(v___x_3128_);
v___x_3131_ = lean_box(0);
v_isShared_3132_ = v_isSharedCheck_3158_;
goto v_resetjp_3130_;
}
v_resetjp_3130_:
{
lean_object* v___x_3133_; lean_object* v___x_3134_; uint8_t v___x_3135_; 
v___x_3133_ = lean_array_get_size(v_a_3129_);
v___x_3134_ = lean_unsigned_to_nat(1u);
v___x_3135_ = lean_nat_dec_eq(v___x_3133_, v___x_3134_);
if (v___x_3135_ == 0)
{
lean_del_object(v___x_3131_);
lean_inc(v_typeName_3112_);
lean_inc_ref(v_resultType_3113_);
lean_inc_ref(v_alts_3115_);
lean_inc(v_discr_3114_);
v___y_2933_ = v_discr_3114_;
v___y_2934_ = v_alts_3115_;
v___y_2935_ = v___x_3125_;
v___y_2936_ = v_resultType_3113_;
v___y_2937_ = v_typeName_3112_;
v___y_2938_ = v_fvarId_3121_;
v___y_2939_ = v_a_3129_;
v___y_2940_ = v___x_3124_;
v___y_2941_ = v___y_3017_;
v___y_2942_ = v___y_3019_;
v___y_2943_ = v___y_3020_;
v___y_2944_ = v___y_3021_;
v___y_2945_ = v___y_3022_;
goto v___jp_2932_;
}
else
{
lean_object* v___x_3136_; 
v___x_3136_ = lean_array_fget_borrowed(v_a_3129_, v___x_3125_);
if (lean_obj_tag(v___x_3136_) == 0)
{
lean_object* v_params_3137_; lean_object* v_code_3138_; lean_object* v___x_3139_; uint8_t v___x_3140_; 
lean_del_object(v___x_3131_);
v_params_3137_ = lean_ctor_get(v___x_3136_, 1);
v_code_3138_ = lean_ctor_get(v___x_3136_, 2);
v___x_3139_ = lean_array_get_size(v_params_3137_);
v___x_3140_ = lean_nat_dec_lt(v___x_3125_, v___x_3139_);
if (v___x_3140_ == 0)
{
lean_inc_ref(v_code_3138_);
lean_inc_ref(v_params_3137_);
lean_dec(v_a_3129_);
lean_dec_ref(v___x_3124_);
lean_dec(v_fvarId_3121_);
lean_dec_ref_known(v_code_2348_, 1);
lean_dec_ref(v___y_3021_);
v___y_2996_ = v___y_3017_;
v___y_2997_ = v_code_3138_;
v___y_2998_ = v___x_3125_;
v___y_2999_ = v___y_3020_;
v___y_3000_ = v_params_3137_;
v___y_3001_ = v___x_3139_;
goto v___jp_2995_;
}
else
{
if (v___x_3140_ == 0)
{
lean_inc_ref(v_code_3138_);
lean_inc_ref(v_params_3137_);
lean_dec(v_a_3129_);
lean_dec_ref(v___x_3124_);
lean_dec(v_fvarId_3121_);
lean_dec_ref_known(v_code_2348_, 1);
lean_dec_ref(v___y_3021_);
v___y_2996_ = v___y_3017_;
v___y_2997_ = v_code_3138_;
v___y_2998_ = v___x_3125_;
v___y_2999_ = v___y_3020_;
v___y_3000_ = v_params_3137_;
v___y_3001_ = v___x_3139_;
goto v___jp_2995_;
}
else
{
size_t v___x_3141_; size_t v___x_3142_; lean_object* v___x_3143_; 
v___x_3141_ = ((size_t)0ULL);
v___x_3142_ = lean_usize_of_nat(v___x_3139_);
v___x_3143_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13___redArg(v_params_3137_, v___x_3141_, v___x_3142_, v___y_3017_);
if (lean_ptr_tag(v___x_3143_) == 0)
{
lean_object* v_a_3144_; uint8_t v___x_3145_; 
v_a_3144_ = lean_ctor_get(v___x_3143_, 0);
lean_inc(v_a_3144_);
lean_dec_ref_known(v___x_3143_, 1);
v___x_3145_ = lean_unbox(v_a_3144_);
lean_dec(v_a_3144_);
if (v___x_3145_ == 0)
{
lean_inc_ref(v_code_3138_);
lean_inc_ref(v_params_3137_);
lean_dec(v_a_3129_);
lean_dec_ref(v___x_3124_);
lean_dec(v_fvarId_3121_);
lean_dec_ref_known(v_code_2348_, 1);
lean_dec_ref(v___y_3021_);
v___y_2996_ = v___y_3017_;
v___y_2997_ = v_code_3138_;
v___y_2998_ = v___x_3125_;
v___y_2999_ = v___y_3020_;
v___y_3000_ = v_params_3137_;
v___y_3001_ = v___x_3139_;
goto v___jp_2995_;
}
else
{
lean_inc(v_typeName_3112_);
lean_inc_ref(v_resultType_3113_);
lean_inc_ref(v_alts_3115_);
lean_inc(v_discr_3114_);
v___y_2933_ = v_discr_3114_;
v___y_2934_ = v_alts_3115_;
v___y_2935_ = v___x_3125_;
v___y_2936_ = v_resultType_3113_;
v___y_2937_ = v_typeName_3112_;
v___y_2938_ = v_fvarId_3121_;
v___y_2939_ = v_a_3129_;
v___y_2940_ = v___x_3124_;
v___y_2941_ = v___y_3017_;
v___y_2942_ = v___y_3019_;
v___y_2943_ = v___y_3020_;
v___y_2944_ = v___y_3021_;
v___y_2945_ = v___y_3022_;
goto v___jp_2932_;
}
}
else
{
lean_object* v_a_3146_; lean_object* v___x_3148_; uint8_t v_isShared_3149_; uint8_t v_isSharedCheck_3153_; 
lean_dec(v_a_3129_);
lean_dec_ref(v___x_3124_);
lean_dec(v_fvarId_3121_);
lean_dec_ref_known(v_code_2348_, 1);
lean_dec_ref(v___y_3021_);
v_a_3146_ = lean_ctor_get(v___x_3143_, 0);
v_isSharedCheck_3153_ = !lean_is_exclusive(v___x_3143_);
if (v_isSharedCheck_3153_ == 0)
{
v___x_3148_ = v___x_3143_;
v_isShared_3149_ = v_isSharedCheck_3153_;
goto v_resetjp_3147_;
}
else
{
lean_inc(v_a_3146_);
lean_dec(v___x_3143_);
v___x_3148_ = lean_box(0);
v_isShared_3149_ = v_isSharedCheck_3153_;
goto v_resetjp_3147_;
}
v_resetjp_3147_:
{
lean_object* v___x_3151_; 
if (v_isShared_3149_ == 0)
{
v___x_3151_ = v___x_3148_;
goto v_reusejp_3150_;
}
else
{
lean_object* v_reuseFailAlloc_3152_; 
v_reuseFailAlloc_3152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3152_, 0, v_a_3146_);
v___x_3151_ = v_reuseFailAlloc_3152_;
goto v_reusejp_3150_;
}
v_reusejp_3150_:
{
return v___x_3151_;
}
}
}
}
}
}
else
{
lean_object* v_code_3154_; lean_object* v___x_3156_; 
lean_inc_ref(v___x_3136_);
lean_dec(v_a_3129_);
lean_dec_ref(v___x_3124_);
lean_dec(v_fvarId_3121_);
lean_dec_ref_known(v_code_2348_, 1);
lean_dec_ref(v___y_3021_);
v_code_3154_ = lean_ctor_get(v___x_3136_, 0);
lean_inc_ref(v_code_3154_);
lean_dec_ref_known(v___x_3136_, 1);
if (v_isShared_3132_ == 0)
{
lean_ctor_set(v___x_3131_, 0, v_code_3154_);
v___x_3156_ = v___x_3131_;
goto v_reusejp_3155_;
}
else
{
lean_object* v_reuseFailAlloc_3157_; 
v_reuseFailAlloc_3157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3157_, 0, v_code_3154_);
v___x_3156_ = v_reuseFailAlloc_3157_;
goto v_reusejp_3155_;
}
v_reusejp_3155_:
{
return v___x_3156_;
}
}
}
}
}
else
{
lean_object* v_a_3159_; lean_object* v___x_3161_; uint8_t v_isShared_3162_; uint8_t v_isSharedCheck_3166_; 
lean_dec_ref(v___x_3124_);
lean_dec(v_fvarId_3121_);
lean_dec_ref_known(v_code_2348_, 1);
lean_dec_ref(v___y_3021_);
v_a_3159_ = lean_ctor_get(v___x_3128_, 0);
v_isSharedCheck_3166_ = !lean_is_exclusive(v___x_3128_);
if (v_isSharedCheck_3166_ == 0)
{
v___x_3161_ = v___x_3128_;
v_isShared_3162_ = v_isSharedCheck_3166_;
goto v_resetjp_3160_;
}
else
{
lean_inc(v_a_3159_);
lean_dec(v___x_3128_);
v___x_3161_ = lean_box(0);
v_isShared_3162_ = v_isSharedCheck_3166_;
goto v_resetjp_3160_;
}
v_resetjp_3160_:
{
lean_object* v___x_3164_; 
if (v_isShared_3162_ == 0)
{
v___x_3164_ = v___x_3161_;
goto v_reusejp_3163_;
}
else
{
lean_object* v_reuseFailAlloc_3165_; 
v_reuseFailAlloc_3165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3165_, 0, v_a_3159_);
v___x_3164_ = v_reuseFailAlloc_3165_;
goto v_reusejp_3163_;
}
v_reusejp_3163_:
{
return v___x_3164_;
}
}
}
}
else
{
lean_object* v_a_3167_; lean_object* v___x_3169_; uint8_t v_isShared_3170_; uint8_t v_isSharedCheck_3174_; 
lean_dec_ref(v___x_3124_);
lean_dec(v_fvarId_3121_);
lean_dec_ref_known(v_code_2348_, 1);
lean_dec_ref(v___y_3021_);
v_a_3167_ = lean_ctor_get(v___x_3126_, 0);
v_isSharedCheck_3174_ = !lean_is_exclusive(v___x_3126_);
if (v_isSharedCheck_3174_ == 0)
{
v___x_3169_ = v___x_3126_;
v_isShared_3170_ = v_isSharedCheck_3174_;
goto v_resetjp_3168_;
}
else
{
lean_inc(v_a_3167_);
lean_dec(v___x_3126_);
v___x_3169_ = lean_box(0);
v_isShared_3170_ = v_isSharedCheck_3174_;
goto v_resetjp_3168_;
}
v_resetjp_3168_:
{
lean_object* v___x_3172_; 
if (v_isShared_3170_ == 0)
{
v___x_3172_ = v___x_3169_;
goto v_reusejp_3171_;
}
else
{
lean_object* v_reuseFailAlloc_3173_; 
v_reuseFailAlloc_3173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3173_, 0, v_a_3167_);
v___x_3172_ = v_reuseFailAlloc_3173_;
goto v_reusejp_3171_;
}
v_reusejp_3171_:
{
return v___x_3172_;
}
}
}
}
else
{
lean_object* v___x_3175_; 
lean_dec_ref_known(v_code_2348_, 1);
v___x_3175_ = l_Lean_Compiler_LCNF_mkReturnErased(v___x_3116_, v___y_3019_, v___y_3020_, v___y_3021_, v___y_3022_);
lean_dec_ref(v___y_3021_);
return v___x_3175_;
}
}
}
}
else
{
lean_object* v_a_3177_; lean_object* v___x_3179_; uint8_t v_isShared_3180_; uint8_t v_isSharedCheck_3184_; 
lean_dec_ref_known(v_code_2348_, 1);
lean_dec_ref(v___y_3021_);
v_a_3177_ = lean_ctor_get(v___x_3103_, 0);
v_isSharedCheck_3184_ = !lean_is_exclusive(v___x_3103_);
if (v_isSharedCheck_3184_ == 0)
{
v___x_3179_ = v___x_3103_;
v_isShared_3180_ = v_isSharedCheck_3184_;
goto v_resetjp_3178_;
}
else
{
lean_inc(v_a_3177_);
lean_dec(v___x_3103_);
v___x_3179_ = lean_box(0);
v_isShared_3180_ = v_isSharedCheck_3184_;
goto v_resetjp_3178_;
}
v_resetjp_3178_:
{
lean_object* v___x_3182_; 
if (v_isShared_3180_ == 0)
{
v___x_3182_ = v___x_3179_;
goto v_reusejp_3181_;
}
else
{
lean_object* v_reuseFailAlloc_3183_; 
v_reuseFailAlloc_3183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3183_, 0, v_a_3177_);
v___x_3182_ = v_reuseFailAlloc_3183_;
goto v_reusejp_3181_;
}
v_reusejp_3181_:
{
return v___x_3182_;
}
}
}
}
case 5:
{
lean_object* v_fvarId_3185_; uint8_t v___x_3186_; uint8_t v___x_3187_; lean_object* v___x_3188_; lean_object* v_subst_3189_; lean_object* v___x_3190_; 
v_fvarId_3185_ = lean_ctor_get(v_code_2348_, 0);
v___x_3186_ = 0;
v___x_3187_ = 0;
v___x_3188_ = lean_st_ref_get(v___y_3017_);
v_subst_3189_ = lean_ctor_get(v___x_3188_, 0);
lean_inc_ref(v_subst_3189_);
lean_dec(v___x_3188_);
lean_inc(v_fvarId_3185_);
v___x_3190_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_3189_, v_fvarId_3185_, v___x_3187_);
lean_dec_ref(v_subst_3189_);
if (!lean_is_scalar(v___x_3190_))
{
lean_object* v_fvarId_3191_; lean_object* v___x_3192_; 
lean_dec_ref(v___y_3021_);
v_fvarId_3191_ = lean_ctor_get(v___x_3190_, 0);
lean_inc_n(v_fvarId_3191_, 2);
lean_dec_ref_known(v___x_3190_, 1);
v___x_3192_ = l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(v_fvarId_3191_, v___y_3017_);
if (lean_ptr_tag(v___x_3192_) == 0)
{
lean_object* v___x_3194_; uint8_t v_isShared_3195_; uint8_t v_isSharedCheck_3211_; 
v_isSharedCheck_3211_ = !lean_is_exclusive(v___x_3192_);
if (v_isSharedCheck_3211_ == 0)
{
lean_object* v_unused_3212_; 
v_unused_3212_ = lean_ctor_get(v___x_3192_, 0);
lean_dec(v_unused_3212_);
v___x_3194_ = v___x_3192_;
v_isShared_3195_ = v_isSharedCheck_3211_;
goto v_resetjp_3193_;
}
else
{
lean_dec(v___x_3192_);
v___x_3194_ = lean_box(0);
v_isShared_3195_ = v_isSharedCheck_3211_;
goto v_resetjp_3193_;
}
v_resetjp_3193_:
{
uint8_t v___x_3196_; 
v___x_3196_ = l_Lean_instBEqFVarId_beq(v_fvarId_3185_, v_fvarId_3191_);
if (v___x_3196_ == 0)
{
lean_object* v___x_3198_; uint8_t v_isShared_3199_; uint8_t v_isSharedCheck_3206_; 
v_isSharedCheck_3206_ = !lean_is_exclusive(v_code_2348_);
if (v_isSharedCheck_3206_ == 0)
{
lean_object* v_unused_3207_; 
v_unused_3207_ = lean_ctor_get(v_code_2348_, 0);
lean_dec(v_unused_3207_);
v___x_3198_ = v_code_2348_;
v_isShared_3199_ = v_isSharedCheck_3206_;
goto v_resetjp_3197_;
}
else
{
lean_dec(v_code_2348_);
v___x_3198_ = lean_box(0);
v_isShared_3199_ = v_isSharedCheck_3206_;
goto v_resetjp_3197_;
}
v_resetjp_3197_:
{
lean_object* v___x_3201_; 
if (v_isShared_3199_ == 0)
{
lean_ctor_set(v___x_3198_, 0, v_fvarId_3191_);
v___x_3201_ = v___x_3198_;
goto v_reusejp_3200_;
}
else
{
lean_object* v_reuseFailAlloc_3205_; 
v_reuseFailAlloc_3205_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3205_, 0, v_fvarId_3191_);
v___x_3201_ = v_reuseFailAlloc_3205_;
goto v_reusejp_3200_;
}
v_reusejp_3200_:
{
lean_object* v___x_3203_; 
if (v_isShared_3195_ == 0)
{
lean_ctor_set(v___x_3194_, 0, v___x_3201_);
v___x_3203_ = v___x_3194_;
goto v_reusejp_3202_;
}
else
{
lean_object* v_reuseFailAlloc_3204_; 
v_reuseFailAlloc_3204_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3204_, 0, v___x_3201_);
v___x_3203_ = v_reuseFailAlloc_3204_;
goto v_reusejp_3202_;
}
v_reusejp_3202_:
{
return v___x_3203_;
}
}
}
}
else
{
lean_object* v___x_3209_; 
lean_dec(v_fvarId_3191_);
if (v_isShared_3195_ == 0)
{
lean_ctor_set(v___x_3194_, 0, v_code_2348_);
v___x_3209_ = v___x_3194_;
goto v_reusejp_3208_;
}
else
{
lean_object* v_reuseFailAlloc_3210_; 
v_reuseFailAlloc_3210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3210_, 0, v_code_2348_);
v___x_3209_ = v_reuseFailAlloc_3210_;
goto v_reusejp_3208_;
}
v_reusejp_3208_:
{
return v___x_3209_;
}
}
}
}
else
{
lean_object* v_a_3213_; lean_object* v___x_3215_; uint8_t v_isShared_3216_; uint8_t v_isSharedCheck_3220_; 
lean_dec(v_fvarId_3191_);
lean_dec_ref_known(v_code_2348_, 1);
v_a_3213_ = lean_ctor_get(v___x_3192_, 0);
v_isSharedCheck_3220_ = !lean_is_exclusive(v___x_3192_);
if (v_isSharedCheck_3220_ == 0)
{
v___x_3215_ = v___x_3192_;
v_isShared_3216_ = v_isSharedCheck_3220_;
goto v_resetjp_3214_;
}
else
{
lean_inc(v_a_3213_);
lean_dec(v___x_3192_);
v___x_3215_ = lean_box(0);
v_isShared_3216_ = v_isSharedCheck_3220_;
goto v_resetjp_3214_;
}
v_resetjp_3214_:
{
lean_object* v___x_3218_; 
if (v_isShared_3216_ == 0)
{
v___x_3218_ = v___x_3215_;
goto v_reusejp_3217_;
}
else
{
lean_object* v_reuseFailAlloc_3219_; 
v_reuseFailAlloc_3219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3219_, 0, v_a_3213_);
v___x_3218_ = v_reuseFailAlloc_3219_;
goto v_reusejp_3217_;
}
v_reusejp_3217_:
{
return v___x_3218_;
}
}
}
}
else
{
lean_object* v___x_3221_; 
lean_dec_ref_known(v_code_2348_, 1);
v___x_3221_ = l_Lean_Compiler_LCNF_mkReturnErased(v___x_3186_, v___y_3019_, v___y_3020_, v___y_3021_, v___y_3022_);
lean_dec_ref(v___y_3021_);
return v___x_3221_;
}
}
case 6:
{
lean_object* v_type_3222_; uint8_t v___x_3223_; uint8_t v___x_3224_; lean_object* v___x_3225_; lean_object* v_subst_3226_; lean_object* v___x_3227_; size_t v___x_3228_; size_t v___x_3229_; uint8_t v___x_3230_; 
lean_dec_ref(v___y_3021_);
v_type_3222_ = lean_ctor_get(v_code_2348_, 0);
v___x_3223_ = 0;
v___x_3224_ = 0;
v___x_3225_ = lean_st_ref_get(v___y_3017_);
v_subst_3226_ = lean_ctor_get(v___x_3225_, 0);
lean_inc_ref(v_subst_3226_);
lean_dec(v___x_3225_);
lean_inc_ref(v_type_3222_);
v___x_3227_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v___x_3223_, v_subst_3226_, v___x_3224_, v_type_3222_);
lean_dec_ref(v_subst_3226_);
v___x_3228_ = lean_ptr_addr(v_type_3222_);
v___x_3229_ = lean_ptr_addr(v___x_3227_);
v___x_3230_ = lean_usize_dec_eq(v___x_3228_, v___x_3229_);
if (v___x_3230_ == 0)
{
lean_object* v___x_3232_; uint8_t v_isShared_3233_; uint8_t v_isSharedCheck_3238_; 
v_isSharedCheck_3238_ = !lean_is_exclusive(v_code_2348_);
if (v_isSharedCheck_3238_ == 0)
{
lean_object* v_unused_3239_; 
v_unused_3239_ = lean_ctor_get(v_code_2348_, 0);
lean_dec(v_unused_3239_);
v___x_3232_ = v_code_2348_;
v_isShared_3233_ = v_isSharedCheck_3238_;
goto v_resetjp_3231_;
}
else
{
lean_dec(v_code_2348_);
v___x_3232_ = lean_box(0);
v_isShared_3233_ = v_isSharedCheck_3238_;
goto v_resetjp_3231_;
}
v_resetjp_3231_:
{
lean_object* v___x_3235_; 
if (v_isShared_3233_ == 0)
{
lean_ctor_set(v___x_3232_, 0, v___x_3227_);
v___x_3235_ = v___x_3232_;
goto v_reusejp_3234_;
}
else
{
lean_object* v_reuseFailAlloc_3237_; 
v_reuseFailAlloc_3237_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3237_, 0, v___x_3227_);
v___x_3235_ = v_reuseFailAlloc_3237_;
goto v_reusejp_3234_;
}
v_reusejp_3234_:
{
lean_object* v___x_3236_; 
v___x_3236_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3236_, 0, v___x_3235_);
return v___x_3236_;
}
}
}
else
{
lean_object* v___x_3240_; 
lean_dec_ref(v___x_3227_);
v___x_3240_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3240_, 0, v_code_2348_);
return v___x_3240_;
}
}
default: 
{
lean_object* v_decl_3241_; lean_object* v_k_3242_; 
v_decl_3241_ = lean_ctor_get(v_code_2348_, 0);
v_k_3242_ = lean_ctor_get(v_code_2348_, 1);
lean_inc_ref(v_k_3242_);
lean_inc_ref(v_decl_3241_);
v_decl_2494_ = v_decl_3241_;
v_k_2495_ = v_k_3242_;
v___y_2496_ = v___y_3016_;
v___y_2497_ = v___y_3017_;
v___y_2498_ = v___y_3018_;
v___y_2499_ = v___y_3019_;
v___y_2500_ = v___y_3020_;
v___y_2501_ = v___y_3021_;
v___y_2502_ = v___y_3022_;
goto v___jp_2493_;
}
}
}
v___jp_3250_:
{
lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; 
v___x_3251_ = lean_unsigned_to_nat(1u);
v___x_3252_ = lean_nat_add(v_currRecDepth_3244_, v___x_3251_);
lean_dec(v_currRecDepth_3244_);
v___x_3253_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3253_, 0, v_toCold_3243_);
lean_ctor_set(v___x_3253_, 1, v___x_3252_);
lean_ctor_set(v___x_3253_, 2, v_ref_3245_);
lean_ctor_set_uint16(v___x_3253_, sizeof(void*)*3, v_optionFlags_3246_);
lean_ctor_set_uint8(v___x_3253_, sizeof(void*)*3 + 2, v_suppressElabErrors_3247_);
lean_ctor_set_uint8(v___x_3253_, sizeof(void*)*3 + 3, v_checkDeprecated_3248_);
lean_ctor_set_uint8(v___x_3253_, sizeof(void*)*3 + 4, v_isRecordingDeps_3249_);
v___x_3254_ = l_Lean_Compiler_LCNF_Simp_incVisited___redArg(v_a_2350_);
if (lean_ptr_tag(v___x_3254_) == 0)
{
lean_object* v___x_3255_; lean_object* v_visited_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; uint8_t v___x_3260_; 
lean_dec_ref_known(v___x_3254_, 1);
v___x_3255_ = lean_st_ref_get(v_a_2350_);
v_visited_3256_ = lean_ctor_get(v___x_3255_, 4);
lean_inc(v_visited_3256_);
lean_dec(v___x_3255_);
v___x_3257_ = lean_unsigned_to_nat(128u);
v___x_3258_ = lean_nat_mod(v_visited_3256_, v___x_3257_);
lean_dec(v_visited_3256_);
v___x_3259_ = lean_unsigned_to_nat(0u);
v___x_3260_ = lean_nat_dec_eq(v___x_3258_, v___x_3259_);
lean_dec(v___x_3258_);
if (v___x_3260_ == 0)
{
v___y_3016_ = v_a_2349_;
v___y_3017_ = v_a_2350_;
v___y_3018_ = v_a_2351_;
v___y_3019_ = v_a_2352_;
v___y_3020_ = v_a_2353_;
v___y_3021_ = v___x_3253_;
v___y_3022_ = v_a_2355_;
goto v___jp_3015_;
}
else
{
lean_object* v___x_3261_; lean_object* v___x_3262_; 
v___x_3261_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simp___closed__4));
v___x_3262_ = l_Lean_Core_checkSystem(v___x_3261_, v___x_3253_, v_a_2355_);
if (lean_ptr_tag(v___x_3262_) == 0)
{
lean_dec_ref_known(v___x_3262_, 1);
v___y_3016_ = v_a_2349_;
v___y_3017_ = v_a_2350_;
v___y_3018_ = v_a_2351_;
v___y_3019_ = v_a_2352_;
v___y_3020_ = v_a_2353_;
v___y_3021_ = v___x_3253_;
v___y_3022_ = v_a_2355_;
goto v___jp_3015_;
}
else
{
lean_object* v_a_3263_; lean_object* v___x_3265_; uint8_t v_isShared_3266_; uint8_t v_isSharedCheck_3270_; 
lean_dec_ref_known(v___x_3253_, 3);
lean_dec_ref(v_code_2348_);
v_a_3263_ = lean_ctor_get(v___x_3262_, 0);
v_isSharedCheck_3270_ = !lean_is_exclusive(v___x_3262_);
if (v_isSharedCheck_3270_ == 0)
{
v___x_3265_ = v___x_3262_;
v_isShared_3266_ = v_isSharedCheck_3270_;
goto v_resetjp_3264_;
}
else
{
lean_inc(v_a_3263_);
lean_dec(v___x_3262_);
v___x_3265_ = lean_box(0);
v_isShared_3266_ = v_isSharedCheck_3270_;
goto v_resetjp_3264_;
}
v_resetjp_3264_:
{
lean_object* v___x_3268_; 
if (v_isShared_3266_ == 0)
{
v___x_3268_ = v___x_3265_;
goto v_reusejp_3267_;
}
else
{
lean_object* v_reuseFailAlloc_3269_; 
v_reuseFailAlloc_3269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3269_, 0, v_a_3263_);
v___x_3268_ = v_reuseFailAlloc_3269_;
goto v_reusejp_3267_;
}
v_reusejp_3267_:
{
return v___x_3268_;
}
}
}
}
}
else
{
lean_object* v_a_3271_; lean_object* v___x_3273_; uint8_t v_isShared_3274_; uint8_t v_isSharedCheck_3278_; 
lean_dec_ref_known(v___x_3253_, 3);
lean_dec_ref(v_code_2348_);
v_a_3271_ = lean_ctor_get(v___x_3254_, 0);
v_isSharedCheck_3278_ = !lean_is_exclusive(v___x_3254_);
if (v_isSharedCheck_3278_ == 0)
{
v___x_3273_ = v___x_3254_;
v_isShared_3274_ = v_isSharedCheck_3278_;
goto v_resetjp_3272_;
}
else
{
lean_inc(v_a_3271_);
lean_dec(v___x_3254_);
v___x_3273_ = lean_box(0);
v_isShared_3274_ = v_isSharedCheck_3278_;
goto v_resetjp_3272_;
}
v_resetjp_3272_:
{
lean_object* v___x_3276_; 
if (v_isShared_3274_ == 0)
{
v___x_3276_ = v___x_3273_;
goto v_reusejp_3275_;
}
else
{
lean_object* v_reuseFailAlloc_3277_; 
v_reuseFailAlloc_3277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3277_, 0, v_a_3271_);
v___x_3276_ = v_reuseFailAlloc_3277_;
goto v_reusejp_3275_;
}
v_reusejp_3275_:
{
return v___x_3276_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpFunDecl(lean_object* v_decl_3284_, lean_object* v_a_3285_, lean_object* v_a_3286_, lean_object* v_a_3287_, lean_object* v_a_3288_, lean_object* v_a_3289_, lean_object* v_a_3290_, lean_object* v_a_3291_){
_start:
{
lean_object* v_params_3293_; lean_object* v_type_3294_; lean_object* v_value_3295_; uint8_t v___x_3296_; uint8_t v___x_3297_; lean_object* v___x_3298_; lean_object* v_subst_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; 
v_params_3293_ = lean_ctor_get(v_decl_3284_, 2);
v_type_3294_ = lean_ctor_get(v_decl_3284_, 3);
v_value_3295_ = lean_ctor_get(v_decl_3284_, 4);
v___x_3296_ = 0;
v___x_3297_ = 0;
v___x_3298_ = lean_st_ref_get(v_a_3286_);
v_subst_3299_ = lean_ctor_get(v___x_3298_, 0);
lean_inc_ref(v_subst_3299_);
lean_dec(v___x_3298_);
lean_inc_ref(v_type_3294_);
v___x_3300_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v___x_3296_, v_subst_3299_, v___x_3297_, v_type_3294_);
lean_dec_ref(v_subst_3299_);
lean_inc_ref(v_params_3293_);
v___x_3301_ = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17(v___x_3296_, v___x_3297_, v_params_3293_, v_a_3285_, v_a_3286_, v_a_3287_, v_a_3288_, v_a_3289_, v_a_3290_, v_a_3291_);
if (lean_ptr_tag(v___x_3301_) == 0)
{
lean_object* v_a_3302_; lean_object* v___x_3303_; 
v_a_3302_ = lean_ctor_get(v___x_3301_, 0);
lean_inc(v_a_3302_);
lean_dec_ref_known(v___x_3301_, 1);
lean_inc_ref(v_a_3290_);
lean_inc_ref(v_value_3295_);
v___x_3303_ = l_Lean_Compiler_LCNF_Simp_simp(v_value_3295_, v_a_3285_, v_a_3286_, v_a_3287_, v_a_3288_, v_a_3289_, v_a_3290_, v_a_3291_);
if (lean_ptr_tag(v___x_3303_) == 0)
{
lean_object* v_a_3304_; lean_object* v___x_3305_; 
v_a_3304_ = lean_ctor_get(v___x_3303_, 0);
lean_inc(v_a_3304_);
lean_dec_ref_known(v___x_3303_, 1);
v___x_3305_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_3296_, v_decl_3284_, v___x_3300_, v_a_3302_, v_a_3304_, v_a_3289_);
return v___x_3305_;
}
else
{
lean_object* v_a_3306_; lean_object* v___x_3308_; uint8_t v_isShared_3309_; uint8_t v_isSharedCheck_3313_; 
lean_dec(v_a_3302_);
lean_dec_ref(v___x_3300_);
lean_dec_ref(v_decl_3284_);
v_a_3306_ = lean_ctor_get(v___x_3303_, 0);
v_isSharedCheck_3313_ = !lean_is_exclusive(v___x_3303_);
if (v_isSharedCheck_3313_ == 0)
{
v___x_3308_ = v___x_3303_;
v_isShared_3309_ = v_isSharedCheck_3313_;
goto v_resetjp_3307_;
}
else
{
lean_inc(v_a_3306_);
lean_dec(v___x_3303_);
v___x_3308_ = lean_box(0);
v_isShared_3309_ = v_isSharedCheck_3313_;
goto v_resetjp_3307_;
}
v_resetjp_3307_:
{
lean_object* v___x_3311_; 
if (v_isShared_3309_ == 0)
{
v___x_3311_ = v___x_3308_;
goto v_reusejp_3310_;
}
else
{
lean_object* v_reuseFailAlloc_3312_; 
v_reuseFailAlloc_3312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3312_, 0, v_a_3306_);
v___x_3311_ = v_reuseFailAlloc_3312_;
goto v_reusejp_3310_;
}
v_reusejp_3310_:
{
return v___x_3311_;
}
}
}
}
else
{
lean_object* v_a_3314_; lean_object* v___x_3316_; uint8_t v_isShared_3317_; uint8_t v_isSharedCheck_3321_; 
lean_dec_ref(v___x_3300_);
lean_dec_ref(v_decl_3284_);
v_a_3314_ = lean_ctor_get(v___x_3301_, 0);
v_isSharedCheck_3321_ = !lean_is_exclusive(v___x_3301_);
if (v_isSharedCheck_3321_ == 0)
{
v___x_3316_ = v___x_3301_;
v_isShared_3317_ = v_isSharedCheck_3321_;
goto v_resetjp_3315_;
}
else
{
lean_inc(v_a_3314_);
lean_dec(v___x_3301_);
v___x_3316_ = lean_box(0);
v_isShared_3317_ = v_isSharedCheck_3321_;
goto v_resetjp_3315_;
}
v_resetjp_3315_:
{
lean_object* v___x_3319_; 
if (v_isShared_3317_ == 0)
{
v___x_3319_ = v___x_3316_;
goto v_reusejp_3318_;
}
else
{
lean_object* v_reuseFailAlloc_3320_; 
v_reuseFailAlloc_3320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3320_, 0, v_a_3314_);
v___x_3319_ = v_reuseFailAlloc_3320_;
goto v_reusejp_3318_;
}
v_reusejp_3318_:
{
return v___x_3319_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpFunDecl___boxed(lean_object* v_decl_3322_, lean_object* v_a_3323_, lean_object* v_a_3324_, lean_object* v_a_3325_, lean_object* v_a_3326_, lean_object* v_a_3327_, lean_object* v_a_3328_, lean_object* v_a_3329_, lean_object* v_a_3330_){
_start:
{
lean_object* v_res_3331_; 
v_res_3331_ = l_Lean_Compiler_LCNF_Simp_simpFunDecl(v_decl_3322_, v_a_3323_, v_a_3324_, v_a_3325_, v_a_3326_, v_a_3327_, v_a_3328_, v_a_3329_);
lean_dec(v_a_3329_);
lean_dec_ref(v_a_3328_);
lean_dec(v_a_3327_);
lean_dec_ref(v_a_3326_);
lean_dec_ref(v_a_3325_);
lean_dec(v_a_3324_);
lean_dec_ref(v_a_3323_);
return v_res_3331_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Simp_simp_spec__8___boxed(lean_object* v_fvarId_3332_, lean_object* v_i_3333_, lean_object* v_as_3334_, lean_object* v___y_3335_, lean_object* v___y_3336_, lean_object* v___y_3337_, lean_object* v___y_3338_, lean_object* v___y_3339_, lean_object* v___y_3340_, lean_object* v___y_3341_, lean_object* v___y_3342_){
_start:
{
lean_object* v_res_3343_; 
v_res_3343_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Simp_simp_spec__8(v_fvarId_3332_, v_i_3333_, v_as_3334_, v___y_3335_, v___y_3336_, v___y_3337_, v___y_3338_, v___y_3339_, v___y_3340_, v___y_3341_);
lean_dec(v___y_3341_);
lean_dec_ref(v___y_3340_);
lean_dec(v___y_3339_);
lean_dec_ref(v___y_3338_);
lean_dec_ref(v___y_3337_);
lean_dec(v___y_3336_);
lean_dec_ref(v___y_3335_);
return v_res_3343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f___boxed(lean_object* v_cases_3344_, lean_object* v_a_3345_, lean_object* v_a_3346_, lean_object* v_a_3347_, lean_object* v_a_3348_, lean_object* v_a_3349_, lean_object* v_a_3350_, lean_object* v_a_3351_, lean_object* v_a_3352_){
_start:
{
lean_object* v_res_3353_; 
v_res_3353_ = l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f(v_cases_3344_, v_a_3345_, v_a_3346_, v_a_3347_, v_a_3348_, v_a_3349_, v_a_3350_, v_a_3351_);
lean_dec(v_a_3351_);
lean_dec_ref(v_a_3350_);
lean_dec(v_a_3349_);
lean_dec_ref(v_a_3348_);
lean_dec_ref(v_a_3347_);
lean_dec(v_a_3346_);
lean_dec_ref(v_a_3345_);
return v_res_3353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___boxed(lean_object* v_letDecl_3354_, lean_object* v_k_3355_, lean_object* v_a_3356_, lean_object* v_a_3357_, lean_object* v_a_3358_, lean_object* v_a_3359_, lean_object* v_a_3360_, lean_object* v_a_3361_, lean_object* v_a_3362_, lean_object* v_a_3363_){
_start:
{
lean_object* v_res_3364_; 
v_res_3364_ = l_Lean_Compiler_LCNF_Simp_inlineApp_x3f(v_letDecl_3354_, v_k_3355_, v_a_3356_, v_a_3357_, v_a_3358_, v_a_3359_, v_a_3360_, v_a_3361_, v_a_3362_);
lean_dec(v_a_3362_);
lean_dec_ref(v_a_3361_);
lean_dec(v_a_3360_);
lean_dec_ref(v_a_3359_);
lean_dec_ref(v_a_3358_);
lean_dec(v_a_3357_);
lean_dec_ref(v_a_3356_);
return v_res_3364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simp___boxed(lean_object* v_code_3365_, lean_object* v_a_3366_, lean_object* v_a_3367_, lean_object* v_a_3368_, lean_object* v_a_3369_, lean_object* v_a_3370_, lean_object* v_a_3371_, lean_object* v_a_3372_, lean_object* v_a_3373_){
_start:
{
lean_object* v_res_3374_; 
v_res_3374_ = l_Lean_Compiler_LCNF_Simp_simp(v_code_3365_, v_a_3366_, v_a_3367_, v_a_3368_, v_a_3369_, v_a_3370_, v_a_3371_, v_a_3372_);
lean_dec(v_a_3372_);
lean_dec(v_a_3370_);
lean_dec_ref(v_a_3369_);
lean_dec_ref(v_a_3368_);
lean_dec(v_a_3367_);
lean_dec_ref(v_a_3366_);
return v_res_3374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4(uint8_t v_pu_3375_, uint8_t v_t_3376_, lean_object* v_decl_3377_, lean_object* v___y_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_){
_start:
{
lean_object* v___x_3386_; 
v___x_3386_ = l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4___redArg(v_pu_3375_, v_t_3376_, v_decl_3377_, v___y_3379_, v___y_3382_);
return v___x_3386_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4___boxed(lean_object* v_pu_3387_, lean_object* v_t_3388_, lean_object* v_decl_3389_, lean_object* v___y_3390_, lean_object* v___y_3391_, lean_object* v___y_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_){
_start:
{
uint8_t v_pu_boxed_3398_; uint8_t v_t_boxed_3399_; lean_object* v_res_3400_; 
v_pu_boxed_3398_ = lean_unbox(v_pu_3387_);
v_t_boxed_3399_ = lean_unbox(v_t_3388_);
v_res_3400_ = l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4(v_pu_boxed_3398_, v_t_boxed_3399_, v_decl_3389_, v___y_3390_, v___y_3391_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_);
lean_dec(v___y_3396_);
lean_dec_ref(v___y_3395_);
lean_dec(v___y_3394_);
lean_dec_ref(v___y_3393_);
lean_dec_ref(v___y_3392_);
lean_dec(v___y_3391_);
lean_dec_ref(v___y_3390_);
return v_res_3400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5(uint8_t v_pu_3401_, uint8_t v_t_3402_, lean_object* v_args_3403_, lean_object* v___y_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_){
_start:
{
lean_object* v___x_3412_; 
v___x_3412_ = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5___redArg(v_pu_3401_, v_t_3402_, v_args_3403_, v___y_3405_);
return v___x_3412_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5___boxed(lean_object* v_pu_3413_, lean_object* v_t_3414_, lean_object* v_args_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_, lean_object* v___y_3421_, lean_object* v___y_3422_, lean_object* v___y_3423_){
_start:
{
uint8_t v_pu_boxed_3424_; uint8_t v_t_boxed_3425_; lean_object* v_res_3426_; 
v_pu_boxed_3424_ = lean_unbox(v_pu_3413_);
v_t_boxed_3425_ = lean_unbox(v_t_3414_);
v_res_3426_ = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5(v_pu_boxed_3424_, v_t_boxed_3425_, v_args_3415_, v___y_3416_, v___y_3417_, v___y_3418_, v___y_3419_, v___y_3420_, v___y_3421_, v___y_3422_);
lean_dec(v___y_3422_);
lean_dec_ref(v___y_3421_);
lean_dec(v___y_3420_);
lean_dec_ref(v___y_3419_);
lean_dec_ref(v___y_3418_);
lean_dec(v___y_3417_);
lean_dec_ref(v___y_3416_);
return v_res_3426_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__0(lean_object* v_inst_3427_, lean_object* v_R_3428_, lean_object* v_a_3429_, lean_object* v_b_3430_){
_start:
{
lean_object* v___x_3431_; 
v___x_3431_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__0___redArg(v_a_3429_, v_b_3430_);
return v___x_3431_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1(lean_object* v_00_u03b2_3432_, lean_object* v_x_3433_, lean_object* v_x_3434_, lean_object* v_x_3435_){
_start:
{
lean_object* v___x_3436_; 
v___x_3436_ = l_Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1___redArg(v_x_3433_, v_x_3434_, v_x_3435_);
return v___x_3436_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6(lean_object* v_as_3437_, size_t v_i_3438_, size_t v_stop_3439_, lean_object* v_b_3440_, lean_object* v___y_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_){
_start:
{
lean_object* v___x_3449_; 
v___x_3449_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6___redArg(v_as_3437_, v_i_3438_, v_stop_3439_, v_b_3440_, v___y_3442_);
return v___x_3449_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6___boxed(lean_object* v_as_3450_, lean_object* v_i_3451_, lean_object* v_stop_3452_, lean_object* v_b_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_, lean_object* v___y_3461_){
_start:
{
size_t v_i_boxed_3462_; size_t v_stop_boxed_3463_; lean_object* v_res_3464_; 
v_i_boxed_3462_ = lean_unbox_usize(v_i_3451_);
lean_dec(v_i_3451_);
v_stop_boxed_3463_ = lean_unbox_usize(v_stop_3452_);
lean_dec(v_stop_3452_);
v_res_3464_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6(v_as_3450_, v_i_boxed_3462_, v_stop_boxed_3463_, v_b_3453_, v___y_3454_, v___y_3455_, v___y_3456_, v___y_3457_, v___y_3458_, v___y_3459_, v___y_3460_);
lean_dec(v___y_3460_);
lean_dec_ref(v___y_3459_);
lean_dec(v___y_3458_);
lean_dec_ref(v___y_3457_);
lean_dec_ref(v___y_3456_);
lean_dec(v___y_3455_);
lean_dec_ref(v___y_3454_);
lean_dec_ref(v_as_3450_);
return v_res_3464_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7(lean_object* v_as_3465_, size_t v_i_3466_, size_t v_stop_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_, lean_object* v___y_3472_, lean_object* v___y_3473_, lean_object* v___y_3474_){
_start:
{
lean_object* v___x_3476_; 
v___x_3476_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7___redArg(v_as_3465_, v_i_3466_, v_stop_3467_, v___y_3474_);
return v___x_3476_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7___boxed(lean_object* v_as_3477_, lean_object* v_i_3478_, lean_object* v_stop_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_){
_start:
{
size_t v_i_boxed_3488_; size_t v_stop_boxed_3489_; lean_object* v_res_3490_; 
v_i_boxed_3488_ = lean_unbox_usize(v_i_3478_);
lean_dec(v_i_3478_);
v_stop_boxed_3489_ = lean_unbox_usize(v_stop_3479_);
lean_dec(v_stop_3479_);
v_res_3490_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7(v_as_3477_, v_i_boxed_3488_, v_stop_boxed_3489_, v___y_3480_, v___y_3481_, v___y_3482_, v___y_3483_, v___y_3484_, v___y_3485_, v___y_3486_);
lean_dec(v___y_3486_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3484_);
lean_dec_ref(v___y_3483_);
lean_dec_ref(v___y_3482_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3480_);
lean_dec_ref(v_as_3477_);
return v_res_3490_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9(lean_object* v_as_3491_, size_t v_i_3492_, size_t v_stop_3493_, lean_object* v_b_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_, lean_object* v___y_3497_, lean_object* v___y_3498_){
_start:
{
lean_object* v___x_3500_; 
v___x_3500_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9___redArg(v_as_3491_, v_i_3492_, v_stop_3493_, v_b_3494_, v___y_3496_);
return v___x_3500_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9___boxed(lean_object* v_as_3501_, lean_object* v_i_3502_, lean_object* v_stop_3503_, lean_object* v_b_3504_, lean_object* v___y_3505_, lean_object* v___y_3506_, lean_object* v___y_3507_, lean_object* v___y_3508_, lean_object* v___y_3509_){
_start:
{
size_t v_i_boxed_3510_; size_t v_stop_boxed_3511_; lean_object* v_res_3512_; 
v_i_boxed_3510_ = lean_unbox_usize(v_i_3502_);
lean_dec(v_i_3502_);
v_stop_boxed_3511_ = lean_unbox_usize(v_stop_3503_);
lean_dec(v_stop_3503_);
v_res_3512_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9(v_as_3501_, v_i_boxed_3510_, v_stop_boxed_3511_, v_b_3504_, v___y_3505_, v___y_3506_, v___y_3507_, v___y_3508_);
lean_dec(v___y_3508_);
lean_dec_ref(v___y_3507_);
lean_dec(v___y_3506_);
lean_dec_ref(v___y_3505_);
lean_dec_ref(v_as_3501_);
return v_res_3512_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10(lean_object* v_as_3513_, size_t v_i_3514_, size_t v_stop_3515_, lean_object* v_b_3516_, lean_object* v___y_3517_, lean_object* v___y_3518_, lean_object* v___y_3519_, lean_object* v___y_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_){
_start:
{
lean_object* v___x_3525_; 
v___x_3525_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10___redArg(v_as_3513_, v_i_3514_, v_stop_3515_, v_b_3516_, v___y_3520_, v___y_3521_, v___y_3522_, v___y_3523_);
return v___x_3525_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10___boxed(lean_object* v_as_3526_, lean_object* v_i_3527_, lean_object* v_stop_3528_, lean_object* v_b_3529_, lean_object* v___y_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_, lean_object* v___y_3535_, lean_object* v___y_3536_, lean_object* v___y_3537_){
_start:
{
size_t v_i_boxed_3538_; size_t v_stop_boxed_3539_; lean_object* v_res_3540_; 
v_i_boxed_3538_ = lean_unbox_usize(v_i_3527_);
lean_dec(v_i_3527_);
v_stop_boxed_3539_ = lean_unbox_usize(v_stop_3528_);
lean_dec(v_stop_3528_);
v_res_3540_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10(v_as_3526_, v_i_boxed_3538_, v_stop_boxed_3539_, v_b_3529_, v___y_3530_, v___y_3531_, v___y_3532_, v___y_3533_, v___y_3534_, v___y_3535_, v___y_3536_);
lean_dec(v___y_3536_);
lean_dec_ref(v___y_3535_);
lean_dec(v___y_3534_);
lean_dec_ref(v___y_3533_);
lean_dec_ref(v___y_3532_);
lean_dec(v___y_3531_);
lean_dec_ref(v___y_3530_);
lean_dec_ref(v_as_3526_);
return v_res_3540_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12(lean_object* v_as_3541_, size_t v_i_3542_, size_t v_stop_3543_, lean_object* v_b_3544_, lean_object* v___y_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_, lean_object* v___y_3549_, lean_object* v___y_3550_, lean_object* v___y_3551_){
_start:
{
lean_object* v___x_3553_; 
v___x_3553_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12___redArg(v_as_3541_, v_i_3542_, v_stop_3543_, v_b_3544_, v___y_3549_);
return v___x_3553_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12___boxed(lean_object* v_as_3554_, lean_object* v_i_3555_, lean_object* v_stop_3556_, lean_object* v_b_3557_, lean_object* v___y_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_, lean_object* v___y_3563_, lean_object* v___y_3564_, lean_object* v___y_3565_){
_start:
{
size_t v_i_boxed_3566_; size_t v_stop_boxed_3567_; lean_object* v_res_3568_; 
v_i_boxed_3566_ = lean_unbox_usize(v_i_3555_);
lean_dec(v_i_3555_);
v_stop_boxed_3567_ = lean_unbox_usize(v_stop_3556_);
lean_dec(v_stop_3556_);
v_res_3568_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12(v_as_3554_, v_i_boxed_3566_, v_stop_boxed_3567_, v_b_3557_, v___y_3558_, v___y_3559_, v___y_3560_, v___y_3561_, v___y_3562_, v___y_3563_, v___y_3564_);
lean_dec(v___y_3564_);
lean_dec_ref(v___y_3563_);
lean_dec(v___y_3562_);
lean_dec_ref(v___y_3561_);
lean_dec_ref(v___y_3560_);
lean_dec(v___y_3559_);
lean_dec_ref(v___y_3558_);
lean_dec_ref(v_as_3554_);
return v_res_3568_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13(lean_object* v_as_3569_, size_t v_i_3570_, size_t v_stop_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_, lean_object* v___y_3574_, lean_object* v___y_3575_, lean_object* v___y_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_){
_start:
{
lean_object* v___x_3580_; 
v___x_3580_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13___redArg(v_as_3569_, v_i_3570_, v_stop_3571_, v___y_3573_);
return v___x_3580_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13___boxed(lean_object* v_as_3581_, lean_object* v_i_3582_, lean_object* v_stop_3583_, lean_object* v___y_3584_, lean_object* v___y_3585_, lean_object* v___y_3586_, lean_object* v___y_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_, lean_object* v___y_3590_, lean_object* v___y_3591_){
_start:
{
size_t v_i_boxed_3592_; size_t v_stop_boxed_3593_; lean_object* v_res_3594_; 
v_i_boxed_3592_ = lean_unbox_usize(v_i_3582_);
lean_dec(v_i_3582_);
v_stop_boxed_3593_ = lean_unbox_usize(v_stop_3583_);
lean_dec(v_stop_3583_);
v_res_3594_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13(v_as_3581_, v_i_boxed_3592_, v_stop_boxed_3593_, v___y_3584_, v___y_3585_, v___y_3586_, v___y_3587_, v___y_3588_, v___y_3589_, v___y_3590_);
lean_dec(v___y_3590_);
lean_dec_ref(v___y_3589_);
lean_dec(v___y_3588_);
lean_dec_ref(v___y_3587_);
lean_dec_ref(v___y_3586_);
lean_dec(v___y_3585_);
lean_dec_ref(v___y_3584_);
lean_dec_ref(v_as_3581_);
return v_res_3594_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15(lean_object* v_as_3595_, size_t v_sz_3596_, size_t v_i_3597_, lean_object* v_b_3598_, lean_object* v___y_3599_, lean_object* v___y_3600_, lean_object* v___y_3601_, lean_object* v___y_3602_, lean_object* v___y_3603_, lean_object* v___y_3604_, lean_object* v___y_3605_){
_start:
{
lean_object* v___x_3607_; 
v___x_3607_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15___redArg(v_as_3595_, v_sz_3596_, v_i_3597_, v_b_3598_, v___y_3600_);
return v___x_3607_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15___boxed(lean_object* v_as_3608_, lean_object* v_sz_3609_, lean_object* v_i_3610_, lean_object* v_b_3611_, lean_object* v___y_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_, lean_object* v___y_3615_, lean_object* v___y_3616_, lean_object* v___y_3617_, lean_object* v___y_3618_, lean_object* v___y_3619_){
_start:
{
size_t v_sz_boxed_3620_; size_t v_i_boxed_3621_; lean_object* v_res_3622_; 
v_sz_boxed_3620_ = lean_unbox_usize(v_sz_3609_);
lean_dec(v_sz_3609_);
v_i_boxed_3621_ = lean_unbox_usize(v_i_3610_);
lean_dec(v_i_3610_);
v_res_3622_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15(v_as_3608_, v_sz_boxed_3620_, v_i_boxed_3621_, v_b_3611_, v___y_3612_, v___y_3613_, v___y_3614_, v___y_3615_, v___y_3616_, v___y_3617_, v___y_3618_);
lean_dec(v___y_3618_);
lean_dec_ref(v___y_3617_);
lean_dec(v___y_3616_);
lean_dec_ref(v___y_3615_);
lean_dec_ref(v___y_3614_);
lean_dec(v___y_3613_);
lean_dec_ref(v___y_3612_);
lean_dec_ref(v_as_3608_);
return v_res_3622_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1(lean_object* v_00_u03b2_3623_, lean_object* v_x_3624_, size_t v_x_3625_, size_t v_x_3626_, lean_object* v_x_3627_, lean_object* v_x_3628_){
_start:
{
lean_object* v___x_3629_; 
v___x_3629_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg(v_x_3624_, v_x_3625_, v_x_3626_, v_x_3627_, v_x_3628_);
return v___x_3629_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___boxed(lean_object* v_00_u03b2_3630_, lean_object* v_x_3631_, lean_object* v_x_3632_, lean_object* v_x_3633_, lean_object* v_x_3634_, lean_object* v_x_3635_){
_start:
{
size_t v_x_42779__boxed_3636_; size_t v_x_42780__boxed_3637_; lean_object* v_res_3638_; 
v_x_42779__boxed_3636_ = lean_unbox_usize(v_x_3632_);
lean_dec(v_x_3632_);
v_x_42780__boxed_3637_ = lean_unbox_usize(v_x_3633_);
lean_dec(v_x_3633_);
v_res_3638_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1(v_00_u03b2_3630_, v_x_3631_, v_x_42779__boxed_3636_, v_x_42780__boxed_3637_, v_x_3634_, v_x_3635_);
return v_res_3638_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18(uint8_t v_pu_3639_, uint8_t v_t_3640_, lean_object* v_i_3641_, lean_object* v_as_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_, lean_object* v___y_3648_, lean_object* v___y_3649_){
_start:
{
lean_object* v___x_3651_; 
v___x_3651_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18___redArg(v_pu_3639_, v_t_3640_, v_i_3641_, v_as_3642_, v___y_3644_, v___y_3647_);
return v___x_3651_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18___boxed(lean_object* v_pu_3652_, lean_object* v_t_3653_, lean_object* v_i_3654_, lean_object* v_as_3655_, lean_object* v___y_3656_, lean_object* v___y_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_, lean_object* v___y_3660_, lean_object* v___y_3661_, lean_object* v___y_3662_, lean_object* v___y_3663_){
_start:
{
uint8_t v_pu_boxed_3664_; uint8_t v_t_boxed_3665_; lean_object* v_res_3666_; 
v_pu_boxed_3664_ = lean_unbox(v_pu_3652_);
v_t_boxed_3665_ = lean_unbox(v_t_3653_);
v_res_3666_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18(v_pu_boxed_3664_, v_t_boxed_3665_, v_i_3654_, v_as_3655_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_, v___y_3661_, v___y_3662_);
lean_dec(v___y_3662_);
lean_dec_ref(v___y_3661_);
lean_dec(v___y_3660_);
lean_dec_ref(v___y_3659_);
lean_dec_ref(v___y_3658_);
lean_dec(v___y_3657_);
lean_dec_ref(v___y_3656_);
return v_res_3666_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8(lean_object* v_00_u03b2_3667_, lean_object* v_n_3668_, lean_object* v_k_3669_, lean_object* v_v_3670_){
_start:
{
lean_object* v___x_3671_; 
v___x_3671_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8___redArg(v_n_3668_, v_k_3669_, v_v_3670_);
return v___x_3671_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9(lean_object* v_00_u03b2_3672_, size_t v_depth_3673_, lean_object* v_keys_3674_, lean_object* v_vals_3675_, lean_object* v_heq_3676_, lean_object* v_i_3677_, lean_object* v_entries_3678_){
_start:
{
lean_object* v___x_3679_; 
v___x_3679_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9___redArg(v_depth_3673_, v_keys_3674_, v_vals_3675_, v_i_3677_, v_entries_3678_);
return v___x_3679_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9___boxed(lean_object* v_00_u03b2_3680_, lean_object* v_depth_3681_, lean_object* v_keys_3682_, lean_object* v_vals_3683_, lean_object* v_heq_3684_, lean_object* v_i_3685_, lean_object* v_entries_3686_){
_start:
{
size_t v_depth_boxed_3687_; lean_object* v_res_3688_; 
v_depth_boxed_3687_ = lean_unbox_usize(v_depth_3681_);
lean_dec(v_depth_3681_);
v_res_3688_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9(v_00_u03b2_3680_, v_depth_boxed_3687_, v_keys_3682_, v_vals_3683_, v_heq_3684_, v_i_3685_, v_entries_3686_);
lean_dec_ref(v_vals_3683_);
lean_dec_ref(v_keys_3682_);
return v_res_3688_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8_spec__19(lean_object* v_00_u03b2_3689_, lean_object* v_x_3690_, lean_object* v_x_3691_, lean_object* v_x_3692_, lean_object* v_x_3693_){
_start:
{
lean_object* v___x_3694_; 
v___x_3694_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8_spec__19___redArg(v_x_3690_, v_x_3691_, v_x_3692_, v_x_3693_);
return v___x_3694_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_InlineCandidate(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_InlineProj(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_Used(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_DefaultAlt(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_SimpValue(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_ConstantFold(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_Main(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_Simp_InlineCandidate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_InlineProj(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_Used(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_DefaultAlt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_SimpValue(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_ConstantFold(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_Simp_Main(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_Simp_InlineCandidate(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_Simp_InlineProj(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_Simp_Used(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_Simp_DefaultAlt(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_Simp_SimpValue(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_Simp_ConstantFold(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_Simp_Main(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_Simp_InlineCandidate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_Simp_InlineProj(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_Simp_Used(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_Simp_DefaultAlt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_Simp_SimpValue(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_Simp_ConstantFold(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_Simp_Main(builtin);
}
#ifdef __cplusplus
}
#endif
