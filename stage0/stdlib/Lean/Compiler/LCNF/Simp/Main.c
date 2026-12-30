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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_shouldInlineLocal___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_betaReduce(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_replaceExprFVars___redArg(uint8_t, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxParam(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Compiler_LCNF_eraseParam___redArg(uint8_t, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedArg___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isUsed___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
struct lean_results_1 l_Lean_Compiler_LCNF_isInductiveWithNoCtors___redArg(lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_InlineCandidateInfo_arity(lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_eraseFunDecl___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedFunDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(uint8_t, lean_object*, uint8_t, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isOnceOrMustInline___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_Code_isFun___redArg(lean_object*);
uint8_t l_Lean_Compiler_LCNF_isEtaExpandCandidateCore(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_normFunDeclImp(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_FunDecl_etaExpand(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_ConstantFold_foldConstants(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_attachCodeDecls(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_hasLocalInst___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getPhase___redArg(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getDeclAt_x3f(lean_object*, uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_Phase_toPurity(uint8_t);
lean_object* l_Lean_Compiler_LCNF_Decl_getArity___redArg(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkNewParams(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxFunDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_inlineProjInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedLetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isErased(lean_object*);
uint8_t l_Lean_Compiler_LCNF_instBEqLetValue_beq(uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpValue_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Alt_getParams(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(uint8_t, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_instBEqLetDecl_beq(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_normFVarImp___redArg(lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(uint8_t, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Compiler_LCNF_mkReturnErased(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_findCtor_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_CtorInfo_getName(lean_object*);
lean_object* l_Lean_Compiler_LCNF_Cases_extractAlt_x21(uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseCode___redArg(uint8_t, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseParams___redArg(uint8_t, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_DiscrM_0__Lean_Compiler_LCNF_Simp_withDiscrCtorImp_updateCtx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Code_inferType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addDefaultAlt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_incVisited___redArg(lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_inferAppType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxJpDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_CompilerM_codeBind(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
uint8_t l_Lean_Compiler_LCNF_Code_isReturnOf___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Code_internalize(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_specializePartialApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_specializePartialApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_inlineJp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineJp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_x"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 1, 28, 251, 11, 9, 217, 106)}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1(uint8_t, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isReturnOf___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isReturnOf___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isReturnOf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isReturnOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_elimVar_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_elimVar_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_elimVar_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_elimVar_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5___redArg(uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__11(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Compiler_LCNF_Simp_simp_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Compiler_LCNF_Simp_simp_spec__3___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Simp_simp_spec__3(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13___redArg(lean_object*, size_t, size_t, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_inlineApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Simp_simp_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simp___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "LCNF simp"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simp___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simp___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpFunDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Simp_simp_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1___redArg(lean_object* v_as_158_, size_t v_sz_159_, size_t v_i_160_, lean_object* v_b_161_){
_start:
{
uint8_t v___x_163_; 
v___x_163_ = lean_usize_dec_lt(v_i_160_, v_sz_159_);
if (v___x_163_ == 0)
{
uint8_t v_tag_164_; 
v_tag_164_ = 0;
struct lean_results_1 _res = {v_b_161_, v_tag_164_};
return _res;
}
else
{
lean_object* v_snd_165_; lean_object* v_fst_166_; lean_object* v___x_168_; uint8_t v_isShared_169_; uint8_t v_isSharedCheck_201_; 
v_snd_165_ = lean_ctor_get(v_b_161_, 1);
v_fst_166_ = lean_ctor_get(v_b_161_, 0);
v_isSharedCheck_201_ = !lean_is_exclusive(v_b_161_);
if (v_isSharedCheck_201_ == 0)
{
v___x_168_ = v_b_161_;
v_isShared_169_ = v_isSharedCheck_201_;
goto v_resetjp_167_;
}
else
{
lean_inc(v_snd_165_);
lean_inc(v_fst_166_);
lean_dec(v_b_161_);
v___x_168_ = lean_box(0);
v_isShared_169_ = v_isSharedCheck_201_;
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
uint8_t v_tag_176_; 
v_tag_176_ = 0;
struct lean_results_1 _res = {v___x_175_, v_tag_176_};
return _res;
}
}
else
{
lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_197_; 
lean_inc(v_stop_172_);
lean_inc(v_start_171_);
lean_inc_ref(v_array_170_);
v_isSharedCheck_197_ = !lean_is_exclusive(v_snd_165_);
if (v_isSharedCheck_197_ == 0)
{
lean_object* v_unused_198_; lean_object* v_unused_199_; lean_object* v_unused_200_; 
v_unused_198_ = lean_ctor_get(v_snd_165_, 2);
lean_dec(v_unused_198_);
v_unused_199_ = lean_ctor_get(v_snd_165_, 1);
lean_dec(v_unused_199_);
v_unused_200_ = lean_ctor_get(v_snd_165_, 0);
lean_dec(v_unused_200_);
v___x_179_ = v_snd_165_;
v_isShared_180_ = v_isSharedCheck_197_;
goto v_resetjp_178_;
}
else
{
lean_dec(v_snd_165_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_197_;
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
lean_object* v_reuseFailAlloc_196_; 
v_reuseFailAlloc_196_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_196_, 0, v_array_170_);
lean_ctor_set(v_reuseFailAlloc_196_, 1, v___x_185_);
lean_ctor_set(v_reuseFailAlloc_196_, 2, v_stop_172_);
v___x_187_ = v_reuseFailAlloc_196_;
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
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v___x_188_);
lean_ctor_set(v_reuseFailAlloc_195_, 1, v___x_187_);
v___x_190_ = v_reuseFailAlloc_195_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1___redArg___boxed(lean_object* v_as_202_, lean_object* v_sz_203_, lean_object* v_i_204_, lean_object* v_b_205_, lean_object* v___y_206_){
_start:
{
size_t v_sz_boxed_207_; size_t v_i_boxed_208_; lean_object* v_res_209_; 
v_sz_boxed_207_ = lean_unbox_usize(v_sz_203_);
lean_dec(v_sz_203_);
v_i_boxed_208_ = lean_unbox_usize(v_i_204_);
lean_dec(v_i_204_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1___redArg(v_as_202_, v_sz_boxed_207_, v_i_boxed_208_, v_b_205_);
v_res_209_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_209_, 0, _res.v0);
}
lean_dec_ref(v_as_202_);
return v_res_209_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2___redArg(lean_object* v_a_210_, lean_object* v_b_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_){
_start:
{
lean_object* v_array_217_; lean_object* v_start_218_; lean_object* v_stop_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_256_; 
v_array_217_ = lean_ctor_get(v_a_210_, 0);
v_start_218_ = lean_ctor_get(v_a_210_, 1);
v_stop_219_ = lean_ctor_get(v_a_210_, 2);
v_isSharedCheck_256_ = !lean_is_exclusive(v_a_210_);
if (v_isSharedCheck_256_ == 0)
{
v___x_221_ = v_a_210_;
v_isShared_222_ = v_isSharedCheck_256_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_stop_219_);
lean_inc(v_start_218_);
lean_inc(v_array_217_);
lean_dec(v_a_210_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_256_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
uint8_t v___x_223_; 
v___x_223_ = lean_nat_dec_lt(v_start_218_, v_stop_219_);
if (v___x_223_ == 0)
{
uint8_t v_tag_224_; 
lean_del_object(v___x_221_);
lean_dec(v_stop_219_);
lean_dec(v_start_218_);
lean_dec_ref(v_array_217_);
v_tag_224_ = 0;
struct lean_results_1 _res = {v_b_211_, v_tag_224_};
return _res;
}
else
{
lean_object* v_fst_225_; lean_object* v_snd_226_; lean_object* v___x_228_; uint8_t v_isShared_229_; uint8_t v_isSharedCheck_255_; 
v_fst_225_ = lean_ctor_get(v_b_211_, 0);
v_snd_226_ = lean_ctor_get(v_b_211_, 1);
v_isSharedCheck_255_ = !lean_is_exclusive(v_b_211_);
if (v_isSharedCheck_255_ == 0)
{
v___x_228_ = v_b_211_;
v_isShared_229_ = v_isSharedCheck_255_;
goto v_resetjp_227_;
}
else
{
lean_inc(v_snd_226_);
lean_inc(v_fst_225_);
lean_dec(v_b_211_);
v___x_228_ = lean_box(0);
v_isShared_229_ = v_isSharedCheck_255_;
goto v_resetjp_227_;
}
v_resetjp_227_:
{
lean_object* v___x_230_; lean_object* v_fvarId_231_; lean_object* v_type_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_236_; 
v___x_230_ = lean_array_fget_borrowed(v_array_217_, v_start_218_);
v_fvarId_231_ = lean_ctor_get(v___x_230_, 0);
lean_inc(v_fvarId_231_);
v_type_232_ = lean_ctor_get(v___x_230_, 2);
lean_inc_ref(v_type_232_);
v___x_233_ = lean_unsigned_to_nat(1u);
v___x_234_ = lean_nat_add(v_start_218_, v___x_233_);
lean_dec(v_start_218_);
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 1, v___x_234_);
v___x_236_ = v___x_221_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v_array_217_);
lean_ctor_set(v_reuseFailAlloc_254_, 1, v___x_234_);
lean_ctor_set(v_reuseFailAlloc_254_, 2, v_stop_219_);
v___x_236_ = v_reuseFailAlloc_254_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
uint8_t v___x_237_; lean_object* v___y_238_; uint8_t v___y_239_; 
v___x_237_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_replaceExprFVars___redArg(v___x_237_, v_type_232_, v_fst_225_, v___x_223_);
v___y_238_ = _res.v0;
v___y_239_ = _res.v1;
}
if (v___y_239_ == 0)
{
uint8_t v___x_240_; lean_object* v___y_241_; uint8_t v___y_242_; 
v___x_240_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxParam(v___x_237_, v___y_238_, v___x_240_, v___y_212_, v___y_213_, v___y_214_, v___y_215_);
v___y_241_ = _res.v0;
v___y_242_ = _res.v1;
}
if (v___y_242_ == 0)
{
lean_object* v_fvarId_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_248_; 
v_fvarId_243_ = lean_ctor_get(v___y_241_, 0);
lean_inc(v_fvarId_243_);
v___x_244_ = lean_array_push(v_snd_226_, v___y_241_);
v___x_245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_245_, 0, v_fvarId_243_);
v___x_246_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0___redArg(v_fst_225_, v_fvarId_231_, v___x_245_);
if (v_isShared_229_ == 0)
{
lean_ctor_set(v___x_228_, 1, v___x_244_);
lean_ctor_set(v___x_228_, 0, v___x_246_);
v___x_248_ = v___x_228_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_251_; 
v_reuseFailAlloc_251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_251_, 0, v___x_246_);
lean_ctor_set(v_reuseFailAlloc_251_, 1, v___x_244_);
v___x_248_ = v_reuseFailAlloc_251_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
v_a_210_ = v___x_236_;
v_b_211_ = v___x_248_;
goto _start;
}
}
else
{
uint8_t v_tag_252_; 
lean_dec_ref(v___x_236_);
lean_dec(v_fvarId_231_);
lean_del_object(v___x_228_);
lean_dec(v_snd_226_);
lean_dec(v_fst_225_);
v_tag_252_ = 1;
struct lean_results_1 _res = {v___y_241_, v_tag_252_};
return _res;
}
}
else
{
uint8_t v_tag_253_; 
lean_dec_ref(v___x_236_);
lean_dec(v_fvarId_231_);
lean_del_object(v___x_228_);
lean_dec(v_snd_226_);
lean_dec(v_fst_225_);
v_tag_253_ = 1;
struct lean_results_1 _res = {v___y_238_, v_tag_253_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2___redArg___boxed(lean_object* v_a_257_, lean_object* v_b_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_){
_start:
{
lean_object* v_res_264_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2___redArg(v_a_257_, v_b_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_);
v_res_264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_264_, 0, _res.v0);
}
lean_dec(v___y_262_);
lean_dec_ref(v___y_261_);
lean_dec(v___y_260_);
lean_dec_ref(v___y_259_);
return v_res_264_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__0(void){
_start:
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; 
v___x_265_ = lean_box(0);
v___x_266_ = lean_unsigned_to_nat(16u);
v___x_267_ = lean_mk_array(v___x_266_, v___x_265_);
return v___x_267_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__1(void){
_start:
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v_subst_270_; 
v___x_268_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__0, &l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__0_once, _init_l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__0);
v___x_269_ = lean_unsigned_to_nat(0u);
v_subst_270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_subst_270_, 0, v___x_269_);
lean_ctor_set(v_subst_270_, 1, v___x_268_);
return v_subst_270_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_specializePartialApp(lean_object* v_info_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_){
_start:
{
lean_object* v_params_285_; lean_object* v_value_286_; lean_object* v_args_287_; lean_object* v___x_288_; lean_object* v_subst_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; size_t v_sz_293_; size_t v___x_294_; lean_object* v___y_295_; uint8_t v___y_296_; 
v_params_285_ = lean_ctor_get(v_info_276_, 0);
lean_inc_ref(v_params_285_);
v_value_286_ = lean_ctor_get(v_info_276_, 1);
lean_inc_ref(v_value_286_);
v_args_287_ = lean_ctor_get(v_info_276_, 3);
lean_inc_ref(v_args_287_);
lean_dec_ref(v_info_276_);
v___x_288_ = lean_unsigned_to_nat(0u);
v_subst_289_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__1, &l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__1_once, _init_l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__1);
v___x_290_ = lean_array_get_size(v_args_287_);
v___x_291_ = l_Array_toSubarray___redArg(v_args_287_, v___x_288_, v___x_290_);
v___x_292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_292_, 0, v_subst_289_);
lean_ctor_set(v___x_292_, 1, v___x_291_);
v_sz_293_ = lean_array_size(v_params_285_);
v___x_294_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1___redArg(v_params_285_, v_sz_293_, v___x_294_, v___x_292_);
v___y_295_ = _res.v0;
v___y_296_ = _res.v1;
}
if (v___y_296_ == 0)
{
lean_object* v_fst_297_; lean_object* v___x_299_; uint8_t v_isShared_300_; uint8_t v_isSharedCheck_327_; 
v_fst_297_ = lean_ctor_get(v___y_295_, 0);
v_isSharedCheck_327_ = !lean_is_exclusive(v___y_295_);
if (v_isSharedCheck_327_ == 0)
{
lean_object* v_unused_328_; 
v_unused_328_ = lean_ctor_get(v___y_295_, 1);
lean_dec(v_unused_328_);
v___x_299_ = v___y_295_;
v_isShared_300_ = v_isSharedCheck_327_;
goto v_resetjp_298_;
}
else
{
lean_inc(v_fst_297_);
lean_dec(v___y_295_);
v___x_299_ = lean_box(0);
v_isShared_300_ = v_isSharedCheck_327_;
goto v_resetjp_298_;
}
v_resetjp_298_:
{
lean_object* v___x_301_; lean_object* v_lower_303_; lean_object* v_upper_304_; lean_object* v___x_325_; uint8_t v___x_326_; 
v___x_301_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__2));
v___x_325_ = lean_array_get_size(v_params_285_);
v___x_326_ = lean_nat_dec_le(v___x_290_, v___x_288_);
if (v___x_326_ == 0)
{
v_lower_303_ = v___x_290_;
v_upper_304_ = v___x_325_;
goto v___jp_302_;
}
else
{
v_lower_303_ = v___x_288_;
v_upper_304_ = v___x_325_;
goto v___jp_302_;
}
v___jp_302_:
{
lean_object* v___x_305_; lean_object* v___x_307_; 
v___x_305_ = l_Array_toSubarray___redArg(v_params_285_, v_lower_303_, v_upper_304_);
if (v_isShared_300_ == 0)
{
lean_ctor_set(v___x_299_, 1, v___x_301_);
v___x_307_ = v___x_299_;
goto v_reusejp_306_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v_fst_297_);
lean_ctor_set(v_reuseFailAlloc_324_, 1, v___x_301_);
v___x_307_ = v_reuseFailAlloc_324_;
goto v_reusejp_306_;
}
v_reusejp_306_:
{
lean_object* v___y_308_; uint8_t v___y_309_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2___redArg(v___x_305_, v___x_307_, v_a_280_, v_a_281_, v_a_282_, v_a_283_);
v___y_308_ = _res.v0;
v___y_309_ = _res.v1;
}
if (v___y_309_ == 0)
{
lean_object* v_fst_310_; lean_object* v_snd_311_; uint8_t v___x_312_; uint8_t v___x_313_; lean_object* v___y_314_; uint8_t v___y_315_; 
v_fst_310_ = lean_ctor_get(v___y_308_, 0);
lean_inc(v_fst_310_);
v_snd_311_ = lean_ctor_get(v___y_308_, 1);
lean_inc(v_snd_311_);
lean_dec(v___y_308_);
v___x_312_ = 0;
v___x_313_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_internalize(v___x_312_, v_value_286_, v_fst_310_, v___x_313_, v_a_280_, v_a_281_, v_a_282_, v_a_283_);
v___y_314_ = _res.v0;
v___y_315_ = _res.v1;
}
if (v___y_315_ == 0)
{
lean_object* v___y_316_; uint8_t v___y_317_; 
lean_inc(v___y_314_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg(v___y_314_, v___x_313_, v_a_278_, v_a_280_, v_a_281_, v_a_282_, v_a_283_);
v___y_316_ = _res.v0;
v___y_317_ = _res.v1;
}
if (v___y_317_ == 0)
{
lean_object* v___x_318_; 
lean_dec(v___y_316_);
v___x_318_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__4));
return l_Lean_Compiler_LCNF_mkAuxFunDecl(v_snd_311_, v___y_314_, v___x_318_, v_a_280_, v_a_281_, v_a_282_, v_a_283_);
}
else
{
uint8_t v_tag_321_; 
lean_dec(v___y_314_);
lean_dec(v_snd_311_);
v_tag_321_ = 1;
struct lean_results_1 _res = {v___y_316_, v_tag_321_};
return _res;
}
}
else
{
uint8_t v_tag_322_; 
lean_dec(v_snd_311_);
v_tag_322_ = 1;
struct lean_results_1 _res = {v___y_314_, v_tag_322_};
return _res;
}
}
else
{
uint8_t v_tag_323_; 
lean_dec_ref(v_value_286_);
v_tag_323_ = 1;
struct lean_results_1 _res = {v___y_308_, v_tag_323_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_329_; 
lean_dec_ref(v_value_286_);
lean_dec_ref(v_params_285_);
v_tag_329_ = 1;
struct lean_results_1 _res = {v___y_295_, v_tag_329_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_specializePartialApp___boxed(lean_object* v_info_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_){
_start:
{
lean_object* v_res_339_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_specializePartialApp(v_info_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_);
v_res_339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_339_, 0, _res.v0);
}
lean_dec(v_a_337_);
lean_dec_ref(v_a_336_);
lean_dec(v_a_335_);
lean_dec_ref(v_a_334_);
lean_dec_ref(v_a_333_);
lean_dec(v_a_332_);
lean_dec_ref(v_a_331_);
return v_res_339_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0(lean_object* v_00_u03b2_340_, lean_object* v_m_341_, lean_object* v_a_342_, lean_object* v_b_343_){
_start:
{
lean_object* v___x_344_; 
v___x_344_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0___redArg(v_m_341_, v_a_342_, v_b_343_);
return v___x_344_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1(lean_object* v_as_345_, size_t v_sz_346_, size_t v_i_347_, lean_object* v_b_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1___redArg(v_as_345_, v_sz_346_, v_i_347_, v_b_348_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1___boxed(lean_object* v_as_359_, lean_object* v_sz_360_, lean_object* v_i_361_, lean_object* v_b_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_){
_start:
{
size_t v_sz_boxed_371_; size_t v_i_boxed_372_; lean_object* v_res_373_; 
v_sz_boxed_371_ = lean_unbox_usize(v_sz_360_);
lean_dec(v_sz_360_);
v_i_boxed_372_ = lean_unbox_usize(v_i_361_);
lean_dec(v_i_361_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__1(v_as_359_, v_sz_boxed_371_, v_i_boxed_372_, v_b_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_);
v_res_373_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_373_, 0, _res.v0);
}
lean_dec(v___y_369_);
lean_dec_ref(v___y_368_);
lean_dec(v___y_367_);
lean_dec_ref(v___y_366_);
lean_dec_ref(v___y_365_);
lean_dec(v___y_364_);
lean_dec_ref(v___y_363_);
lean_dec_ref(v_as_359_);
return v_res_373_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2(lean_object* v_inst_374_, lean_object* v_R_375_, lean_object* v_a_376_, lean_object* v_b_377_, lean_object* v_c_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2___redArg(v_a_376_, v_b_377_, v___y_382_, v___y_383_, v___y_384_, v___y_385_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2___boxed(lean_object* v_inst_389_, lean_object* v_R_390_, lean_object* v_a_391_, lean_object* v_b_392_, lean_object* v_c_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_){
_start:
{
lean_object* v_res_402_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__2(v_inst_389_, v_R_390_, v_a_391_, v_b_392_, v_c_393_, v___y_394_, v___y_395_, v___y_396_, v___y_397_, v___y_398_, v___y_399_, v___y_400_);
v_res_402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_402_, 0, _res.v0);
}
lean_dec(v___y_400_);
lean_dec_ref(v___y_399_);
lean_dec(v___y_398_);
lean_dec_ref(v___y_397_);
lean_dec_ref(v___y_396_);
lean_dec(v___y_395_);
lean_dec_ref(v___y_394_);
return v_res_402_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__0(lean_object* v_00_u03b2_403_, lean_object* v_a_404_, lean_object* v_x_405_){
_start:
{
uint8_t v___x_406_; 
v___x_406_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__0___redArg(v_a_404_, v_x_405_);
return v___x_406_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__0___boxed(lean_object* v_00_u03b2_407_, lean_object* v_a_408_, lean_object* v_x_409_){
_start:
{
uint8_t v_res_410_; lean_object* v_r_411_; 
v_res_410_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__0(v_00_u03b2_407_, v_a_408_, v_x_409_);
lean_dec(v_x_409_);
lean_dec(v_a_408_);
v_r_411_ = lean_box(v_res_410_);
return v_r_411_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1(lean_object* v_00_u03b2_412_, lean_object* v_data_413_){
_start:
{
lean_object* v___x_414_; 
v___x_414_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1___redArg(v_data_413_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__2(lean_object* v_00_u03b2_415_, lean_object* v_a_416_, lean_object* v_b_417_, lean_object* v_x_418_){
_start:
{
lean_object* v___x_419_; 
v___x_419_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__2___redArg(v_a_416_, v_b_417_, v_x_418_);
return v___x_419_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_420_, lean_object* v_i_421_, lean_object* v_source_422_, lean_object* v_target_423_){
_start:
{
lean_object* v___x_424_; 
v___x_424_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1_spec__2___redArg(v_i_421_, v_source_422_, v_target_423_);
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_425_, lean_object* v_x_426_, lean_object* v_x_427_){
_start:
{
lean_object* v___x_428_; 
v___x_428_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0_spec__1_spec__2_spec__5___redArg(v_x_426_, v_x_427_);
return v___x_428_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_inlineJp_x3f(lean_object* v_fvarId_429_, lean_object* v_args_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_){
_start:
{
uint8_t v___x_439_; lean_object* v___y_440_; uint8_t v___y_441_; 
v___x_439_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_439_, v_fvarId_429_, v_a_435_);
v___y_440_ = _res.v0;
v___y_441_ = _res.v1;
}
if (v___y_441_ == 0)
{
if (lean_obj_tag(v___y_440_) == 1)
{
lean_object* v_val_442_; lean_object* v___x_444_; uint8_t v_isShared_445_; uint8_t v_isSharedCheck_465_; 
v_val_442_ = lean_ctor_get(v___y_440_, 0);
v_isSharedCheck_465_ = !lean_is_exclusive(v___y_440_);
if (v_isSharedCheck_465_ == 0)
{
v___x_444_ = v___y_440_;
v_isShared_445_ = v_isSharedCheck_465_;
goto v_resetjp_443_;
}
else
{
lean_inc(v_val_442_);
lean_dec(v___y_440_);
v___x_444_ = lean_box(0);
v_isShared_445_ = v_isSharedCheck_465_;
goto v_resetjp_443_;
}
v_resetjp_443_:
{
lean_object* v___y_446_; uint8_t v___y_447_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_shouldInlineLocal___redArg(v_val_442_, v_a_432_, v_a_434_);
v___y_446_ = _res.v0;
v___y_447_ = _res.v1;
}
if (v___y_447_ == 0)
{
uint8_t v___x_448_; 
v___x_448_ = lean_unbox(v___y_446_);
lean_dec(v___y_446_);
if (v___x_448_ == 0)
{
lean_object* v___x_449_; uint8_t v_tag_450_; 
lean_del_object(v___x_444_);
lean_dec(v_val_442_);
lean_dec_ref(v_args_430_);
v___x_449_ = lean_box(0);
v_tag_450_ = 0;
struct lean_results_1 _res = {v___x_449_, v_tag_450_};
return _res;
}
else
{
lean_object* v___y_451_; uint8_t v___y_452_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v_a_432_);
v___y_451_ = _res.v0;
v___y_452_ = _res.v1;
}
if (v___y_452_ == 0)
{
lean_object* v_params_453_; lean_object* v_value_454_; uint8_t v___x_455_; lean_object* v___y_456_; uint8_t v___y_457_; 
lean_dec(v___y_451_);
v_params_453_ = lean_ctor_get(v_val_442_, 2);
lean_inc_ref(v_params_453_);
v_value_454_ = lean_ctor_get(v_val_442_, 4);
lean_inc_ref(v_value_454_);
lean_dec(v_val_442_);
v___x_455_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_betaReduce(v_params_453_, v_value_454_, v_args_430_, v___x_455_, v_a_431_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
v___y_456_ = _res.v0;
v___y_457_ = _res.v1;
}
lean_dec_ref(v_params_453_);
if (v___y_457_ == 0)
{
lean_object* v___x_459_; 
if (v_isShared_445_ == 0)
{
lean_ctor_set(v___x_444_, 0, v___y_456_);
v___x_459_ = v___x_444_;
goto v_reusejp_458_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v___y_456_);
v___x_459_ = v_reuseFailAlloc_461_;
goto v_reusejp_458_;
}
v_reusejp_458_:
{
uint8_t v_tag_460_; 
v_tag_460_ = 0;
struct lean_results_1 _res = {v___x_459_, v_tag_460_};
return _res;
}
}
else
{
uint8_t v_tag_462_; 
lean_del_object(v___x_444_);
v_tag_462_ = 1;
struct lean_results_1 _res = {v___y_456_, v_tag_462_};
return _res;
}
}
else
{
uint8_t v_tag_463_; 
lean_del_object(v___x_444_);
lean_dec(v_val_442_);
lean_dec_ref(v_args_430_);
v_tag_463_ = 1;
struct lean_results_1 _res = {v___y_451_, v_tag_463_};
return _res;
}
}
}
else
{
uint8_t v_tag_464_; 
lean_del_object(v___x_444_);
lean_dec(v_val_442_);
lean_dec_ref(v_args_430_);
v_tag_464_ = 1;
struct lean_results_1 _res = {v___y_446_, v_tag_464_};
return _res;
}
}
}
else
{
lean_object* v___x_466_; uint8_t v_tag_467_; 
lean_dec(v___y_440_);
lean_dec_ref(v_args_430_);
v___x_466_ = lean_box(0);
v_tag_467_ = 0;
struct lean_results_1 _res = {v___x_466_, v_tag_467_};
return _res;
}
}
else
{
uint8_t v_tag_468_; 
lean_dec_ref(v_args_430_);
v_tag_468_ = 1;
struct lean_results_1 _res = {v___y_440_, v_tag_468_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineJp_x3f___boxed(lean_object* v_fvarId_469_, lean_object* v_args_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_){
_start:
{
lean_object* v_res_479_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_inlineJp_x3f(v_fvarId_469_, v_args_470_, v_a_471_, v_a_472_, v_a_473_, v_a_474_, v_a_475_, v_a_476_, v_a_477_);
v_res_479_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_479_, 0, _res.v0);
}
lean_dec(v_a_477_);
lean_dec_ref(v_a_476_);
lean_dec(v_a_475_);
lean_dec_ref(v_a_474_);
lean_dec_ref(v_a_473_);
lean_dec(v_a_472_);
lean_dec_ref(v_a_471_);
lean_dec(v_fvarId_469_);
return v_res_479_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0___redArg(lean_object* v_declName_480_, lean_object* v___y_481_){
_start:
{
lean_object* v___x_483_; lean_object* v_env_484_; uint8_t v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; uint8_t v_tag_488_; 
v___x_483_ = lean_st_ref_get(v___y_481_);
v_env_484_ = lean_ctor_get(v___x_483_, 0);
lean_inc_ref(v_env_484_);
lean_dec(v___x_483_);
v___x_485_ = l_Lean_isInstanceReducibleCore(v_env_484_, v_declName_480_);
lean_dec_ref(v_env_484_);
v___x_486_ = lean_box(v___x_485_);
v___x_487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_487_, 0, v___x_486_);
v_tag_488_ = 0;
struct lean_results_1 _res = {v___x_487_, v_tag_488_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0___redArg___boxed(lean_object* v_declName_489_, lean_object* v___y_490_, lean_object* v___y_491_){
_start:
{
lean_object* v_res_492_; 
{
struct lean_results_1 _res = l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0___redArg(v_declName_489_, v___y_490_);
v_res_492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_492_, 0, _res.v0);
}
lean_dec(v___y_490_);
return v_res_492_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0(lean_object* v_declName_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_){
_start:
{
return l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0___redArg(v_declName_493_, v___y_500_);
}
}
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0___boxed(lean_object* v_declName_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_){
_start:
{
lean_object* v_res_513_; 
{
struct lean_results_1 _res = l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0(v_declName_504_, v___y_505_, v___y_506_, v___y_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_);
v_res_513_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_513_, 0, _res.v0);
}
lean_dec(v___y_511_);
lean_dec_ref(v___y_510_);
lean_dec(v___y_509_);
lean_dec_ref(v___y_508_);
lean_dec_ref(v___y_507_);
lean_dec(v___y_506_);
lean_dec_ref(v___y_505_);
return v_res_513_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1___redArg(size_t v_sz_514_, size_t v_i_515_, lean_object* v_bs_516_){
_start:
{
uint8_t v___x_517_; 
v___x_517_ = lean_usize_dec_lt(v_i_515_, v_sz_514_);
if (v___x_517_ == 0)
{
return v_bs_516_;
}
else
{
lean_object* v_v_518_; lean_object* v_fvarId_519_; lean_object* v___x_520_; lean_object* v_bs_x27_521_; lean_object* v___x_522_; size_t v___x_523_; size_t v___x_524_; lean_object* v___x_525_; 
v_v_518_ = lean_array_uget_borrowed(v_bs_516_, v_i_515_);
v_fvarId_519_ = lean_ctor_get(v_v_518_, 0);
lean_inc(v_fvarId_519_);
v___x_520_ = lean_unsigned_to_nat(0u);
v_bs_x27_521_ = lean_array_uset(v_bs_516_, v_i_515_, v___x_520_);
v___x_522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_522_, 0, v_fvarId_519_);
v___x_523_ = ((size_t)1ULL);
v___x_524_ = lean_usize_add(v_i_515_, v___x_523_);
v___x_525_ = lean_array_uset(v_bs_x27_521_, v_i_515_, v___x_522_);
v_i_515_ = v___x_524_;
v_bs_516_ = v___x_525_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1___redArg___boxed(lean_object* v_sz_527_, lean_object* v_i_528_, lean_object* v_bs_529_){
_start:
{
size_t v_sz_boxed_530_; size_t v_i_boxed_531_; lean_object* v_res_532_; 
v_sz_boxed_530_ = lean_unbox_usize(v_sz_527_);
lean_dec(v_sz_527_);
v_i_boxed_531_ = lean_unbox_usize(v_i_528_);
lean_dec(v_i_528_);
v_res_532_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1___redArg(v_sz_boxed_530_, v_i_boxed_531_, v_bs_529_);
return v_res_532_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f(lean_object* v_letDecl_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_){
_start:
{
lean_object* v_config_548_; uint8_t v_etaPoly_549_; 
v_config_548_ = lean_ctor_get(v_a_537_, 1);
v_etaPoly_549_ = lean_ctor_get_uint8(v_config_548_, 0);
if (v_etaPoly_549_ == 0)
{
lean_object* v___x_550_; uint8_t v_tag_551_; 
lean_dec_ref(v_letDecl_536_);
v___x_550_ = lean_box(0);
v_tag_551_ = 0;
struct lean_results_1 _res = {v___x_550_, v_tag_551_};
return _res;
}
else
{
lean_object* v_value_552_; 
v_value_552_ = lean_ctor_get(v_letDecl_536_, 3);
lean_inc(v_value_552_);
if (lean_obj_tag(v_value_552_) == 3)
{
lean_object* v_fvarId_553_; lean_object* v_type_554_; lean_object* v_declName_555_; lean_object* v_us_556_; lean_object* v_args_557_; lean_object* v___x_559_; uint8_t v_isShared_560_; uint8_t v_isSharedCheck_638_; 
v_fvarId_553_ = lean_ctor_get(v_letDecl_536_, 0);
v_type_554_ = lean_ctor_get(v_letDecl_536_, 2);
v_declName_555_ = lean_ctor_get(v_value_552_, 0);
v_us_556_ = lean_ctor_get(v_value_552_, 1);
v_args_557_ = lean_ctor_get(v_value_552_, 2);
v_isSharedCheck_638_ = !lean_is_exclusive(v_value_552_);
if (v_isSharedCheck_638_ == 0)
{
v___x_559_ = v_value_552_;
v_isShared_560_ = v_isSharedCheck_638_;
goto v_resetjp_558_;
}
else
{
lean_inc(v_args_557_);
lean_inc(v_us_556_);
lean_inc(v_declName_555_);
lean_dec(v_value_552_);
v___x_559_ = lean_box(0);
v_isShared_560_ = v_isSharedCheck_638_;
goto v_resetjp_558_;
}
v_resetjp_558_:
{
lean_object* v___x_561_; lean_object* v_env_562_; uint8_t v___x_563_; lean_object* v___x_564_; 
v___x_561_ = lean_st_ref_get(v_a_543_);
v_env_562_ = lean_ctor_get(v___x_561_, 0);
lean_inc_ref(v_env_562_);
lean_dec(v___x_561_);
v___x_563_ = 0;
v___x_564_ = l_Lean_Environment_find_x3f(v_env_562_, v_declName_555_, v___x_563_);
lean_dec_ref(v_env_562_);
if (lean_obj_tag(v___x_564_) == 1)
{
lean_object* v_val_565_; lean_object* v___x_566_; lean_object* v___y_567_; uint8_t v___y_568_; 
v_val_565_ = lean_ctor_get(v___x_564_, 0);
lean_inc(v_val_565_);
lean_dec_ref_known(v___x_564_, 1);
v___x_566_ = l_Lean_ConstantInfo_type(v_val_565_);
lean_dec(v_val_565_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_hasLocalInst___redArg(v___x_566_, v_a_543_);
v___y_567_ = _res.v0;
v___y_568_ = _res.v1;
}
if (v___y_568_ == 0)
{
uint8_t v___x_569_; 
v___x_569_ = lean_unbox(v___y_567_);
lean_dec(v___y_567_);
if (v___x_569_ == 0)
{
lean_object* v___x_570_; uint8_t v_tag_571_; 
lean_del_object(v___x_559_);
lean_dec_ref(v_args_557_);
lean_dec(v_us_556_);
lean_dec(v_declName_555_);
lean_dec_ref(v_letDecl_536_);
v___x_570_ = lean_box(0);
v_tag_571_ = 0;
struct lean_results_1 _res = {v___x_570_, v_tag_571_};
return _res;
}
else
{
lean_object* v___y_572_; uint8_t v___y_573_; lean_object* v_val_574_; lean_object* v___x_576_; uint8_t v_isShared_577_; uint8_t v_isSharedCheck_634_; 
lean_inc(v_declName_555_);
{
struct lean_results_1 _res = l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__0___redArg(v_declName_555_, v_a_543_);
v___y_572_ = _res.v0;
v___y_573_ = _res.v1;
}
v_val_574_ = lean_ctor_get(v___y_572_, 0);
v_isSharedCheck_634_ = !lean_is_exclusive(v___y_572_);
if (v_isSharedCheck_634_ == 0)
{
v___x_576_ = v___y_572_;
v_isShared_577_ = v_isSharedCheck_634_;
goto v_resetjp_575_;
}
else
{
lean_inc(v_val_574_);
lean_dec(v___y_572_);
v___x_576_ = lean_box(0);
v_isShared_577_ = v_isSharedCheck_634_;
goto v_resetjp_575_;
}
v_resetjp_575_:
{
uint8_t v___x_578_; 
v___x_578_ = lean_unbox(v_val_574_);
lean_dec(v_val_574_);
if (v___x_578_ == 0)
{
lean_object* v___y_579_; uint8_t v___y_580_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_540_);
v___y_579_ = _res.v0;
v___y_580_ = _res.v1;
}
if (v___y_580_ == 0)
{
uint8_t v___x_581_; lean_object* v___y_582_; uint8_t v___y_583_; 
v___x_581_ = lean_unbox(v___y_579_);
lean_inc(v_declName_555_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getDeclAt_x3f(v_declName_555_, v___x_581_, v_a_542_, v_a_543_);
v___y_582_ = _res.v0;
v___y_583_ = _res.v1;
}
if (v___y_583_ == 0)
{
if (lean_obj_tag(v___y_582_) == 1)
{
lean_object* v_val_584_; lean_object* v___x_586_; uint8_t v_isShared_587_; uint8_t v_isSharedCheck_629_; 
v_val_584_ = lean_ctor_get(v___y_582_, 0);
v_isSharedCheck_629_ = !lean_is_exclusive(v___y_582_);
if (v_isSharedCheck_629_ == 0)
{
v___x_586_ = v___y_582_;
v_isShared_587_ = v_isSharedCheck_629_;
goto v_resetjp_585_;
}
else
{
lean_inc(v_val_584_);
lean_dec(v___y_582_);
v___x_586_ = lean_box(0);
v_isShared_587_ = v_isSharedCheck_629_;
goto v_resetjp_585_;
}
v_resetjp_585_:
{
uint8_t v___x_588_; uint8_t v___x_589_; 
v___x_588_ = lean_unbox(v___y_579_);
lean_dec(v___y_579_);
v___x_589_ = l_Lean_Compiler_LCNF_Phase_toPurity(v___x_588_);
if (v___x_589_ == 0)
{
lean_object* v___x_590_; lean_object* v___x_591_; uint8_t v___x_592_; 
v___x_590_ = lean_array_get_size(v_args_557_);
v___x_591_ = l_Lean_Compiler_LCNF_Decl_getArity___redArg(v_val_584_);
lean_dec(v_val_584_);
v___x_592_ = lean_nat_dec_lt(v___x_590_, v___x_591_);
lean_dec(v___x_591_);
if (v___x_592_ == 0)
{
lean_object* v___x_593_; uint8_t v_tag_594_; 
lean_del_object(v___x_586_);
lean_del_object(v___x_576_);
lean_del_object(v___x_559_);
lean_dec_ref(v_args_557_);
lean_dec(v_us_556_);
lean_dec(v_declName_555_);
lean_dec_ref(v_letDecl_536_);
v___x_593_ = lean_box(0);
v_tag_594_ = 0;
struct lean_results_1 _res = {v___x_593_, v_tag_594_};
return _res;
}
else
{
lean_object* v___y_595_; uint8_t v___y_596_; 
lean_inc_ref(v_type_554_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkNewParams(v___x_589_, v_type_554_, v_a_540_, v_a_541_, v_a_542_, v_a_543_);
v___y_595_ = _res.v0;
v___y_596_ = _res.v1;
}
if (v___y_596_ == 0)
{
size_t v_sz_597_; size_t v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_602_; 
v_sz_597_ = lean_array_size(v___y_595_);
v___x_598_ = ((size_t)0ULL);
lean_inc(v___y_595_);
v___x_599_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1___redArg(v_sz_597_, v___x_598_, v___y_595_);
v___x_600_ = l_Array_append___redArg(v_args_557_, v___x_599_);
lean_dec_ref(v___x_599_);
if (v_isShared_560_ == 0)
{
lean_ctor_set(v___x_559_, 2, v___x_600_);
v___x_602_ = v___x_559_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_627_; 
v_reuseFailAlloc_627_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_627_, 0, v_declName_555_);
lean_ctor_set(v_reuseFailAlloc_627_, 1, v_us_556_);
lean_ctor_set(v_reuseFailAlloc_627_, 2, v___x_600_);
v___x_602_ = v_reuseFailAlloc_627_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
lean_object* v___x_603_; lean_object* v___y_604_; uint8_t v___y_605_; 
v___x_603_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_589_, v___x_602_, v___x_603_, v_a_540_, v_a_541_, v_a_542_, v_a_543_);
v___y_604_ = _res.v0;
v___y_605_ = _res.v1;
}
if (v___y_605_ == 0)
{
lean_object* v_fvarId_606_; lean_object* v___x_608_; 
v_fvarId_606_ = lean_ctor_get(v___y_604_, 0);
lean_inc(v_fvarId_606_);
if (v_isShared_577_ == 0)
{
lean_ctor_set_tag(v___x_576_, 5);
lean_ctor_set(v___x_576_, 0, v_fvarId_606_);
v___x_608_ = v___x_576_;
goto v_reusejp_607_;
}
else
{
lean_object* v_reuseFailAlloc_625_; 
v_reuseFailAlloc_625_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_625_, 0, v_fvarId_606_);
v___x_608_ = v_reuseFailAlloc_625_;
goto v_reusejp_607_;
}
v_reusejp_607_:
{
lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___y_611_; uint8_t v___y_612_; 
v___x_609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_609_, 0, v___y_604_);
lean_ctor_set(v___x_609_, 1, v___x_608_);
v___x_610_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__4));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxFunDecl(v___y_595_, v___x_609_, v___x_610_, v_a_540_, v_a_541_, v_a_542_, v_a_543_);
v___y_611_ = _res.v0;
v___y_612_ = _res.v1;
}
if (v___y_612_ == 0)
{
lean_object* v_fvarId_613_; lean_object* v___x_615_; 
v_fvarId_613_ = lean_ctor_get(v___y_611_, 0);
lean_inc(v_fvarId_613_);
if (v_isShared_587_ == 0)
{
lean_ctor_set(v___x_586_, 0, v___y_611_);
v___x_615_ = v___x_586_;
goto v_reusejp_614_;
}
else
{
lean_object* v_reuseFailAlloc_623_; 
v_reuseFailAlloc_623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_623_, 0, v___y_611_);
v___x_615_ = v_reuseFailAlloc_623_;
goto v_reusejp_614_;
}
v_reusejp_614_:
{
lean_object* v___y_616_; uint8_t v___y_617_; 
lean_inc(v_fvarId_553_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(v_fvarId_553_, v_fvarId_613_, v_a_538_, v_a_540_, v_a_541_, v_a_542_, v_a_543_);
v___y_616_ = _res.v0;
v___y_617_ = _res.v1;
}
if (v___y_617_ == 0)
{
lean_object* v___y_618_; uint8_t v___y_619_; 
lean_dec(v___y_616_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg(v_letDecl_536_, v_a_538_, v_a_541_);
v___y_618_ = _res.v0;
v___y_619_ = _res.v1;
}
lean_dec_ref(v_letDecl_536_);
if (v___y_619_ == 0)
{
uint8_t v_tag_620_; 
lean_dec(v___y_618_);
v_tag_620_ = 0;
struct lean_results_1 _res = {v___x_615_, v_tag_620_};
return _res;
}
else
{
uint8_t v_tag_621_; 
lean_dec_ref(v___x_615_);
v_tag_621_ = 1;
struct lean_results_1 _res = {v___y_618_, v_tag_621_};
return _res;
}
}
else
{
uint8_t v_tag_622_; 
lean_dec_ref(v___x_615_);
lean_dec_ref(v_letDecl_536_);
v_tag_622_ = 1;
struct lean_results_1 _res = {v___y_616_, v_tag_622_};
return _res;
}
}
}
else
{
uint8_t v_tag_624_; 
lean_del_object(v___x_586_);
lean_dec_ref(v_letDecl_536_);
v_tag_624_ = 1;
struct lean_results_1 _res = {v___y_611_, v_tag_624_};
return _res;
}
}
}
else
{
uint8_t v_tag_626_; 
lean_dec(v___y_595_);
lean_del_object(v___x_586_);
lean_del_object(v___x_576_);
lean_dec_ref(v_letDecl_536_);
v_tag_626_ = 1;
struct lean_results_1 _res = {v___y_604_, v_tag_626_};
return _res;
}
}
}
else
{
uint8_t v_tag_628_; 
lean_del_object(v___x_586_);
lean_del_object(v___x_576_);
lean_del_object(v___x_559_);
lean_dec_ref(v_args_557_);
lean_dec(v_us_556_);
lean_dec(v_declName_555_);
lean_dec_ref(v_letDecl_536_);
v_tag_628_ = 1;
struct lean_results_1 _res = {v___y_595_, v_tag_628_};
return _res;
}
}
}
else
{
lean_del_object(v___x_586_);
lean_dec(v_val_584_);
lean_del_object(v___x_576_);
lean_del_object(v___x_559_);
lean_dec_ref(v_args_557_);
lean_dec(v_us_556_);
lean_dec(v_declName_555_);
lean_dec_ref(v_letDecl_536_);
goto v___jp_545_;
}
}
}
else
{
lean_dec(v___y_582_);
lean_dec(v___y_579_);
lean_del_object(v___x_576_);
lean_del_object(v___x_559_);
lean_dec_ref(v_args_557_);
lean_dec(v_us_556_);
lean_dec(v_declName_555_);
lean_dec_ref(v_letDecl_536_);
goto v___jp_545_;
}
}
else
{
uint8_t v_tag_630_; 
lean_dec(v___y_579_);
lean_del_object(v___x_576_);
lean_del_object(v___x_559_);
lean_dec_ref(v_args_557_);
lean_dec(v_us_556_);
lean_dec(v_declName_555_);
lean_dec_ref(v_letDecl_536_);
v_tag_630_ = 1;
struct lean_results_1 _res = {v___y_582_, v_tag_630_};
return _res;
}
}
else
{
uint8_t v_tag_631_; 
lean_del_object(v___x_576_);
lean_del_object(v___x_559_);
lean_dec_ref(v_args_557_);
lean_dec(v_us_556_);
lean_dec(v_declName_555_);
lean_dec_ref(v_letDecl_536_);
v_tag_631_ = 1;
struct lean_results_1 _res = {v___y_579_, v_tag_631_};
return _res;
}
}
else
{
lean_object* v___x_632_; uint8_t v_tag_633_; 
lean_del_object(v___x_576_);
lean_del_object(v___x_559_);
lean_dec_ref(v_args_557_);
lean_dec(v_us_556_);
lean_dec(v_declName_555_);
lean_dec_ref(v_letDecl_536_);
v___x_632_ = lean_box(0);
v_tag_633_ = 0;
struct lean_results_1 _res = {v___x_632_, v_tag_633_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_635_; 
lean_del_object(v___x_559_);
lean_dec_ref(v_args_557_);
lean_dec(v_us_556_);
lean_dec(v_declName_555_);
lean_dec_ref(v_letDecl_536_);
v_tag_635_ = 1;
struct lean_results_1 _res = {v___y_567_, v_tag_635_};
return _res;
}
}
else
{
lean_object* v___x_636_; uint8_t v_tag_637_; 
lean_dec(v___x_564_);
lean_del_object(v___x_559_);
lean_dec_ref(v_args_557_);
lean_dec(v_us_556_);
lean_dec(v_declName_555_);
lean_dec_ref(v_letDecl_536_);
v___x_636_ = lean_box(0);
v_tag_637_ = 0;
struct lean_results_1 _res = {v___x_636_, v_tag_637_};
return _res;
}
}
}
else
{
lean_object* v___x_639_; uint8_t v_tag_640_; 
lean_dec(v_value_552_);
lean_dec_ref(v_letDecl_536_);
v___x_639_ = lean_box(0);
v_tag_640_ = 0;
struct lean_results_1 _res = {v___x_639_, v_tag_640_};
return _res;
}
}
v___jp_545_:
{
lean_object* v___x_546_; uint8_t v_tag_547_; 
v___x_546_ = lean_box(0);
v_tag_547_ = 0;
struct lean_results_1 _res = {v___x_546_, v_tag_547_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___boxed(lean_object* v_letDecl_641_, lean_object* v_a_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_){
_start:
{
lean_object* v_res_650_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f(v_letDecl_641_, v_a_642_, v_a_643_, v_a_644_, v_a_645_, v_a_646_, v_a_647_, v_a_648_);
v_res_650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_650_, 0, _res.v0);
}
lean_dec(v_a_648_);
lean_dec_ref(v_a_647_);
lean_dec(v_a_646_);
lean_dec_ref(v_a_645_);
lean_dec_ref(v_a_644_);
lean_dec(v_a_643_);
lean_dec_ref(v_a_642_);
return v_res_650_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1(uint8_t v___x_651_, size_t v_sz_652_, size_t v_i_653_, lean_object* v_bs_654_){
_start:
{
lean_object* v___x_655_; 
v___x_655_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1___redArg(v_sz_652_, v_i_653_, v_bs_654_);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1___boxed(lean_object* v___x_656_, lean_object* v_sz_657_, lean_object* v_i_658_, lean_object* v_bs_659_){
_start:
{
uint8_t v___x_20128__boxed_660_; size_t v_sz_boxed_661_; size_t v_i_boxed_662_; lean_object* v_res_663_; 
v___x_20128__boxed_660_ = lean_unbox(v___x_656_);
v_sz_boxed_661_ = lean_unbox_usize(v_sz_657_);
lean_dec(v_sz_657_);
v_i_boxed_662_ = lean_unbox_usize(v_i_658_);
lean_dec(v_i_658_);
v_res_663_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Simp_etaPolyApp_x3f_spec__1(v___x_20128__boxed_660_, v_sz_boxed_661_, v_i_boxed_662_, v_bs_659_);
return v_res_663_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isReturnOf___redArg(lean_object* v_c_664_, lean_object* v_fvarId_665_, lean_object* v_a_666_){
_start:
{
if (lean_ptr_tag(v_c_664_) == 5)
{
lean_object* v_fvarId_668_; uint8_t v___x_669_; lean_object* v___x_670_; lean_object* v_subst_671_; lean_object* v___x_672_; 
v_fvarId_668_ = lean_ctor_get(v_c_664_, 0);
lean_inc(v_fvarId_668_);
lean_dec_ref_known(v_c_664_, 1);
v___x_669_ = 0;
v___x_670_ = lean_st_ref_get(v_a_666_);
v_subst_671_ = lean_ctor_get(v___x_670_, 0);
lean_inc_ref(v_subst_671_);
lean_dec(v___x_670_);
v___x_672_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_671_, v_fvarId_668_, v___x_669_);
lean_dec_ref(v_subst_671_);
if (!lean_is_scalar(v___x_672_))
{
lean_object* v_fvarId_673_; uint8_t v___x_674_; uint8_t v_tag_675_; lean_object* v___x_676_; 
v_fvarId_673_ = lean_ctor_get(v___x_672_, 0);
lean_inc(v_fvarId_673_);
lean_dec_ref_known(v___x_672_, 1);
v___x_674_ = l_Lean_instBEqFVarId_beq(v_fvarId_673_, v_fvarId_665_);
lean_dec(v_fvarId_673_);
v_tag_675_ = 0;
v___x_676_ = lean_box(v___x_674_);
struct lean_results_1 _res = {v___x_676_, v_tag_675_};
return _res;
}
else
{
uint8_t v_tag_677_; lean_object* v___x_678_; 
v_tag_677_ = 0;
v___x_678_ = lean_box(v___x_669_);
struct lean_results_1 _res = {v___x_678_, v_tag_677_};
return _res;
}
}
else
{
uint8_t v___x_679_; uint8_t v_tag_680_; lean_object* v___x_681_; 
lean_dec_ref(v_c_664_);
v___x_679_ = 0;
v_tag_680_ = 0;
v___x_681_ = lean_box(v___x_679_);
struct lean_results_1 _res = {v___x_681_, v_tag_680_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isReturnOf___redArg___boxed(lean_object* v_c_682_, lean_object* v_fvarId_683_, lean_object* v_a_684_, lean_object* v_a_685_){
_start:
{
lean_object* v_res_686_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_isReturnOf___redArg(v_c_682_, v_fvarId_683_, v_a_684_);
v_res_686_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_686_, 0, _res.v0);
}
lean_dec(v_a_684_);
lean_dec(v_fvarId_683_);
return v_res_686_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isReturnOf(lean_object* v_c_687_, lean_object* v_fvarId_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_isReturnOf___redArg(v_c_687_, v_fvarId_688_, v_a_690_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isReturnOf___boxed(lean_object* v_c_699_, lean_object* v_fvarId_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_, lean_object* v_a_708_){
_start:
{
lean_object* v_res_709_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_isReturnOf(v_c_699_, v_fvarId_700_, v_a_701_, v_a_702_, v_a_703_, v_a_704_, v_a_705_, v_a_706_, v_a_707_);
v_res_709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_709_, 0, _res.v0);
}
lean_dec(v_a_707_);
lean_dec_ref(v_a_706_);
lean_dec(v_a_705_);
lean_dec_ref(v_a_704_);
lean_dec_ref(v_a_703_);
lean_dec(v_a_702_);
lean_dec_ref(v_a_701_);
lean_dec(v_fvarId_700_);
return v_res_709_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_elimVar_x3f___redArg(lean_object* v_value_710_){
_start:
{
if (lean_obj_tag(v_value_710_) == 4)
{
lean_object* v_fvarId_715_; lean_object* v_args_716_; lean_object* v___x_717_; lean_object* v___x_718_; uint8_t v___x_719_; 
v_fvarId_715_ = lean_ctor_get(v_value_710_, 0);
v_args_716_ = lean_ctor_get(v_value_710_, 1);
v___x_717_ = lean_array_get_size(v_args_716_);
v___x_718_ = lean_unsigned_to_nat(0u);
v___x_719_ = lean_nat_dec_eq(v___x_717_, v___x_718_);
if (v___x_719_ == 0)
{
goto v___jp_712_;
}
else
{
lean_object* v___x_720_; uint8_t v_tag_721_; 
lean_inc(v_fvarId_715_);
v___x_720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_720_, 0, v_fvarId_715_);
v_tag_721_ = 0;
struct lean_results_1 _res = {v___x_720_, v_tag_721_};
return _res;
}
}
else
{
goto v___jp_712_;
}
v___jp_712_:
{
lean_object* v___x_713_; uint8_t v_tag_714_; 
v___x_713_ = lean_box(0);
v_tag_714_ = 0;
struct lean_results_1 _res = {v___x_713_, v_tag_714_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_elimVar_x3f___redArg___boxed(lean_object* v_value_722_, lean_object* v_a_723_){
_start:
{
lean_object* v_res_724_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_elimVar_x3f___redArg(v_value_722_);
v_res_724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_724_, 0, _res.v0);
}
lean_dec(v_value_722_);
return v_res_724_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_elimVar_x3f(lean_object* v_value_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_elimVar_x3f___redArg(v_value_725_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_elimVar_x3f___boxed(lean_object* v_value_736_, lean_object* v_a_737_, lean_object* v_a_738_, lean_object* v_a_739_, lean_object* v_a_740_, lean_object* v_a_741_, lean_object* v_a_742_, lean_object* v_a_743_, lean_object* v_a_744_){
_start:
{
lean_object* v_res_745_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_elimVar_x3f(v_value_736_, v_a_737_, v_a_738_, v_a_739_, v_a_740_, v_a_741_, v_a_742_, v_a_743_);
v_res_745_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_745_, 0, _res.v0);
}
lean_dec(v_a_743_);
lean_dec_ref(v_a_742_);
lean_dec(v_a_741_);
lean_dec_ref(v_a_740_);
lean_dec_ref(v_a_739_);
lean_dec(v_a_738_);
lean_dec_ref(v_a_737_);
lean_dec(v_value_736_);
return v_res_745_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__0(lean_object* v_a_746_, lean_object* v___x_747_, lean_object* v_fvarId_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_){
_start:
{
lean_object* v_fvarId_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; uint8_t v_tag_759_; 
v_fvarId_754_ = lean_ctor_get(v_a_746_, 0);
v___x_755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_755_, 0, v_fvarId_748_);
v___x_756_ = lean_mk_empty_array_with_capacity(v___x_747_);
v___x_757_ = lean_array_push(v___x_756_, v___x_755_);
lean_inc(v_fvarId_754_);
v___x_758_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_758_, 0, v_fvarId_754_);
lean_ctor_set(v___x_758_, 1, v___x_757_);
v_tag_759_ = 0;
struct lean_results_1 _res = {v___x_758_, v_tag_759_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__0___boxed(lean_object* v_a_760_, lean_object* v___x_761_, lean_object* v_fvarId_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_){
_start:
{
lean_object* v_res_768_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__0(v_a_760_, v___x_761_, v_fvarId_762_, v___y_763_, v___y_764_, v___y_765_, v___y_766_);
v_res_768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_768_, 0, _res.v0);
}
lean_dec(v___y_766_);
lean_dec_ref(v___y_765_);
lean_dec(v___y_764_);
lean_dec_ref(v___y_763_);
lean_dec(v___x_761_);
lean_dec_ref(v_a_760_);
return v_res_768_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5___redArg(uint8_t v_pu_769_, uint8_t v_t_770_, lean_object* v_args_771_, lean_object* v___y_772_){
_start:
{
lean_object* v___x_774_; lean_object* v_subst_775_; lean_object* v___x_776_; uint8_t v_tag_777_; 
v___x_774_ = lean_st_ref_get(v___y_772_);
v_subst_775_ = lean_ctor_get(v___x_774_, 0);
lean_inc_ref(v_subst_775_);
lean_dec(v___x_774_);
v___x_776_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_769_, v_subst_775_, v_args_771_, v_t_770_);
lean_dec_ref(v_subst_775_);
v_tag_777_ = 0;
struct lean_results_1 _res = {v___x_776_, v_tag_777_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5___redArg___boxed(lean_object* v_pu_778_, lean_object* v_t_779_, lean_object* v_args_780_, lean_object* v___y_781_, lean_object* v___y_782_){
_start:
{
uint8_t v_pu_boxed_783_; uint8_t v_t_boxed_784_; lean_object* v_res_785_; 
v_pu_boxed_783_ = lean_unbox(v_pu_778_);
v_t_boxed_784_ = lean_unbox(v_t_779_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5___redArg(v_pu_boxed_783_, v_t_boxed_784_, v_args_780_, v___y_781_);
v_res_785_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_785_, 0, _res.v0);
}
lean_dec(v___y_781_);
return v_res_785_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6___redArg(lean_object* v_as_786_, size_t v_i_787_, size_t v_stop_788_, lean_object* v_b_789_, lean_object* v___y_790_){
_start:
{
uint8_t v___x_792_; 
v___x_792_ = lean_usize_dec_eq(v_i_787_, v_stop_788_);
if (v___x_792_ == 0)
{
lean_object* v___x_793_; lean_object* v___y_794_; uint8_t v___y_795_; 
v___x_793_ = lean_array_uget_borrowed(v_as_786_, v_i_787_);
lean_inc(v___x_793_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedArg___redArg(v___x_793_, v___y_790_);
v___y_794_ = _res.v0;
v___y_795_ = _res.v1;
}
if (v___y_795_ == 0)
{
size_t v___x_796_; size_t v___x_797_; 
v___x_796_ = ((size_t)1ULL);
v___x_797_ = lean_usize_add(v_i_787_, v___x_796_);
v_i_787_ = v___x_797_;
v_b_789_ = v___y_794_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_794_, v___y_795_};
return _res;
}
}
else
{
uint8_t v_tag_800_; 
v_tag_800_ = 0;
struct lean_results_1 _res = {v_b_789_, v_tag_800_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6___redArg___boxed(lean_object* v_as_801_, lean_object* v_i_802_, lean_object* v_stop_803_, lean_object* v_b_804_, lean_object* v___y_805_, lean_object* v___y_806_){
_start:
{
size_t v_i_boxed_807_; size_t v_stop_boxed_808_; lean_object* v_res_809_; 
v_i_boxed_807_ = lean_unbox_usize(v_i_802_);
lean_dec(v_i_802_);
v_stop_boxed_808_ = lean_unbox_usize(v_stop_803_);
lean_dec(v_stop_803_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6___redArg(v_as_801_, v_i_boxed_807_, v_stop_boxed_808_, v_b_804_, v___y_805_);
v_res_809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_809_, 0, _res.v0);
}
lean_dec(v___y_805_);
lean_dec_ref(v_as_801_);
return v_res_809_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__11(lean_object* v_as_810_, size_t v_i_811_, size_t v_stop_812_){
_start:
{
uint8_t v___x_813_; 
v___x_813_ = lean_usize_dec_eq(v_i_811_, v_stop_812_);
if (v___x_813_ == 0)
{
uint8_t v___x_814_; lean_object* v___y_816_; lean_object* v___x_820_; 
v___x_814_ = 1;
v___x_820_ = lean_array_uget_borrowed(v_as_810_, v_i_811_);
switch(lean_obj_tag(v___x_820_))
{
case 0:
{
lean_object* v_code_821_; 
v_code_821_ = lean_ctor_get(v___x_820_, 2);
v___y_816_ = v_code_821_;
goto v___jp_815_;
}
case 1:
{
lean_object* v_code_822_; 
v_code_822_ = lean_ctor_get(v___x_820_, 1);
v___y_816_ = v_code_822_;
goto v___jp_815_;
}
case 2:
{
lean_object* v_code_823_; 
v_code_823_ = lean_ctor_get(v___x_820_, 0);
v___y_816_ = v_code_823_;
goto v___jp_815_;
}
default: LEAN_UNREACHABLE();
}
v___jp_815_:
{
if (lean_ptr_tag(v___y_816_) == 6)
{
size_t v___x_817_; size_t v___x_818_; 
v___x_817_ = ((size_t)1ULL);
v___x_818_ = lean_usize_add(v_i_811_, v___x_817_);
v_i_811_ = v___x_818_;
goto _start;
}
else
{
return v___x_814_;
}
}
}
else
{
uint8_t v___x_824_; 
v___x_824_ = 0;
return v___x_824_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__11___boxed(lean_object* v_as_825_, lean_object* v_i_826_, lean_object* v_stop_827_){
_start:
{
size_t v_i_boxed_828_; size_t v_stop_boxed_829_; uint8_t v_res_830_; lean_object* v_r_831_; 
v_i_boxed_828_ = lean_unbox_usize(v_i_826_);
lean_dec(v_i_826_);
v_stop_boxed_829_ = lean_unbox_usize(v_stop_827_);
lean_dec(v_stop_827_);
v_res_830_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__11(v_as_825_, v_i_boxed_828_, v_stop_boxed_829_);
lean_dec_ref(v_as_825_);
v_r_831_ = lean_box(v_res_830_);
return v_r_831_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18___redArg(uint8_t v_pu_832_, uint8_t v_t_833_, lean_object* v_i_834_, lean_object* v_as_835_, lean_object* v___y_836_, lean_object* v___y_837_){
_start:
{
lean_object* v___x_839_; uint8_t v___x_840_; 
v___x_839_ = lean_array_get_size(v_as_835_);
v___x_840_ = lean_nat_dec_lt(v_i_834_, v___x_839_);
if (v___x_840_ == 0)
{
uint8_t v_tag_841_; 
lean_dec(v_i_834_);
v_tag_841_ = 0;
struct lean_results_1 _res = {v_as_835_, v_tag_841_};
return _res;
}
else
{
lean_object* v_a_842_; lean_object* v_type_843_; lean_object* v___x_844_; lean_object* v_subst_845_; lean_object* v___x_846_; lean_object* v___y_847_; uint8_t v___y_848_; 
v_a_842_ = lean_array_fget_borrowed(v_as_835_, v_i_834_);
v_type_843_ = lean_ctor_get(v_a_842_, 2);
v___x_844_ = lean_st_ref_get(v___y_836_);
v_subst_845_ = lean_ctor_get(v___x_844_, 0);
lean_inc_ref(v_subst_845_);
lean_dec(v___x_844_);
lean_inc_ref(v_type_843_);
v___x_846_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_832_, v_subst_845_, v_t_833_, v_type_843_);
lean_dec_ref(v_subst_845_);
lean_inc(v_a_842_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(v_pu_832_, v_a_842_, v___x_846_, v___y_837_);
v___y_847_ = _res.v0;
v___y_848_ = _res.v1;
}
if (v___y_848_ == 0)
{
size_t v___x_849_; size_t v___x_850_; uint8_t v___x_851_; 
v___x_849_ = lean_ptr_addr(v_a_842_);
v___x_850_ = lean_ptr_addr(v___y_847_);
v___x_851_ = lean_usize_dec_eq(v___x_849_, v___x_850_);
if (v___x_851_ == 0)
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; 
v___x_852_ = lean_unsigned_to_nat(1u);
v___x_853_ = lean_nat_add(v_i_834_, v___x_852_);
v___x_854_ = lean_array_fset(v_as_835_, v_i_834_, v___y_847_);
lean_dec(v_i_834_);
v_i_834_ = v___x_853_;
v_as_835_ = v___x_854_;
goto _start;
}
else
{
lean_object* v___x_857_; lean_object* v___x_858_; 
lean_dec(v___y_847_);
v___x_857_ = lean_unsigned_to_nat(1u);
v___x_858_ = lean_nat_add(v_i_834_, v___x_857_);
lean_dec(v_i_834_);
v_i_834_ = v___x_858_;
goto _start;
}
}
else
{
uint8_t v_tag_861_; 
lean_dec_ref(v_as_835_);
lean_dec(v_i_834_);
v_tag_861_ = 1;
struct lean_results_1 _res = {v___y_847_, v_tag_861_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18___redArg___boxed(lean_object* v_pu_862_, lean_object* v_t_863_, lean_object* v_i_864_, lean_object* v_as_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_){
_start:
{
uint8_t v_pu_boxed_869_; uint8_t v_t_boxed_870_; lean_object* v_res_871_; 
v_pu_boxed_869_ = lean_unbox(v_pu_862_);
v_t_boxed_870_ = lean_unbox(v_t_863_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18___redArg(v_pu_boxed_869_, v_t_boxed_870_, v_i_864_, v_as_865_, v___y_866_, v___y_867_);
v_res_871_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_871_, 0, _res.v0);
}
lean_dec(v___y_867_);
lean_dec(v___y_866_);
return v_res_871_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17(uint8_t v_pu_872_, uint8_t v_t_873_, lean_object* v_ps_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_){
_start:
{
lean_object* v___x_883_; 
v___x_883_ = lean_unsigned_to_nat(0u);
return l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18___redArg(v_pu_872_, v_t_873_, v___x_883_, v_ps_874_, v___y_876_, v___y_879_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17___boxed(lean_object* v_pu_886_, lean_object* v_t_887_, lean_object* v_ps_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_){
_start:
{
uint8_t v_pu_boxed_897_; uint8_t v_t_boxed_898_; lean_object* v_res_899_; 
v_pu_boxed_897_ = lean_unbox(v_pu_886_);
v_t_boxed_898_ = lean_unbox(v_t_887_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17(v_pu_boxed_897_, v_t_boxed_898_, v_ps_888_, v___y_889_, v___y_890_, v___y_891_, v___y_892_, v___y_893_, v___y_894_, v___y_895_);
v_res_899_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_899_, 0, _res.v0);
}
lean_dec(v___y_895_);
lean_dec_ref(v___y_894_);
lean_dec(v___y_893_);
lean_dec_ref(v___y_892_);
lean_dec_ref(v___y_891_);
lean_dec(v___y_890_);
lean_dec_ref(v___y_889_);
return v_res_899_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4___redArg(uint8_t v_pu_900_, uint8_t v_t_901_, lean_object* v_decl_902_, lean_object* v___y_903_, lean_object* v___y_904_){
_start:
{
lean_object* v_type_906_; lean_object* v_value_907_; lean_object* v___x_908_; lean_object* v_subst_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v_subst_912_; lean_object* v___x_913_; 
v_type_906_ = lean_ctor_get(v_decl_902_, 2);
v_value_907_ = lean_ctor_get(v_decl_902_, 3);
v___x_908_ = lean_st_ref_get(v___y_903_);
v_subst_909_ = lean_ctor_get(v___x_908_, 0);
lean_inc_ref(v_subst_909_);
lean_dec(v___x_908_);
lean_inc_ref(v_type_906_);
v___x_910_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_900_, v_subst_909_, v_t_901_, v_type_906_);
lean_dec_ref(v_subst_909_);
v___x_911_ = lean_st_ref_get(v___y_903_);
v_subst_912_ = lean_ctor_get(v___x_911_, 0);
lean_inc_ref(v_subst_912_);
lean_dec(v___x_911_);
lean_inc(v_value_907_);
v___x_913_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(v_pu_900_, v_subst_912_, v_value_907_, v_t_901_);
lean_dec_ref(v_subst_912_);
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v_pu_900_, v_decl_902_, v___x_910_, v___x_913_, v___y_904_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4___redArg___boxed(lean_object* v_pu_916_, lean_object* v_t_917_, lean_object* v_decl_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_){
_start:
{
uint8_t v_pu_boxed_922_; uint8_t v_t_boxed_923_; lean_object* v_res_924_; 
v_pu_boxed_922_ = lean_unbox(v_pu_916_);
v_t_boxed_923_ = lean_unbox(v_t_917_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4___redArg(v_pu_boxed_922_, v_t_boxed_923_, v_decl_918_, v___y_919_, v___y_920_);
v_res_924_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_924_, 0, _res.v0);
}
lean_dec(v___y_920_);
lean_dec(v___y_919_);
return v_res_924_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__2(lean_object* v___y_925_, lean_object* v___f_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v_fvarId_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_){
_start:
{
lean_object* v___y_935_; uint8_t v___y_936_; 
lean_inc(v_fvarId_929_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(v_fvarId_929_, v___y_925_);
v___y_935_ = _res.v0;
v___y_936_ = _res.v1;
}
if (v___y_936_ == 0)
{
lean_object* v___x_937_; 
lean_dec(v___y_935_);
lean_inc(v___y_933_);
lean_inc_ref(v___y_932_);
lean_inc(v___y_931_);
lean_inc_ref(v___y_930_);
lean_inc_ref(v___y_928_);
lean_inc(v___y_925_);
lean_inc_ref(v___y_927_);
v___x_937_ = lean_apply_9(v___f_926_, v_fvarId_929_, v___y_927_, v___y_925_, v___y_928_, v___y_930_, v___y_931_, v___y_932_, v___y_933_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_937_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_937_);
lean_dec_ref(v___x_937_);
return _res;
}
else
{
uint8_t v_tag_938_; 
lean_dec(v_fvarId_929_);
lean_dec_ref(v___f_926_);
v_tag_938_ = 1;
struct lean_results_1 _res = {v___y_935_, v_tag_938_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__2___boxed(lean_object* v___y_939_, lean_object* v___f_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v_fvarId_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_){
_start:
{
lean_object* v_res_949_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__2(v___y_939_, v___f_940_, v___y_941_, v___y_942_, v_fvarId_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_);
v_res_949_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_949_, 0, _res.v0);
}
lean_dec(v___y_947_);
lean_dec_ref(v___y_946_);
lean_dec(v___y_945_);
lean_dec_ref(v___y_944_);
lean_dec_ref(v___y_942_);
lean_dec_ref(v___y_941_);
lean_dec(v___y_939_);
return v_res_949_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8_spec__19___redArg(lean_object* v_x_950_, lean_object* v_x_951_, lean_object* v_x_952_, lean_object* v_x_953_){
_start:
{
lean_object* v_ks_954_; lean_object* v_vs_955_; lean_object* v___x_957_; uint8_t v_isShared_958_; uint8_t v_isSharedCheck_979_; 
v_ks_954_ = lean_ctor_get(v_x_950_, 0);
v_vs_955_ = lean_ctor_get(v_x_950_, 1);
v_isSharedCheck_979_ = !lean_is_exclusive(v_x_950_);
if (v_isSharedCheck_979_ == 0)
{
v___x_957_ = v_x_950_;
v_isShared_958_ = v_isSharedCheck_979_;
goto v_resetjp_956_;
}
else
{
lean_inc(v_vs_955_);
lean_inc(v_ks_954_);
lean_dec(v_x_950_);
v___x_957_ = lean_box(0);
v_isShared_958_ = v_isSharedCheck_979_;
goto v_resetjp_956_;
}
v_resetjp_956_:
{
lean_object* v___x_959_; uint8_t v___x_960_; 
v___x_959_ = lean_array_get_size(v_ks_954_);
v___x_960_ = lean_nat_dec_lt(v_x_951_, v___x_959_);
if (v___x_960_ == 0)
{
lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_964_; 
lean_dec(v_x_951_);
v___x_961_ = lean_array_push(v_ks_954_, v_x_952_);
v___x_962_ = lean_array_push(v_vs_955_, v_x_953_);
if (v_isShared_958_ == 0)
{
lean_ctor_set(v___x_957_, 1, v___x_962_);
lean_ctor_set(v___x_957_, 0, v___x_961_);
v___x_964_ = v___x_957_;
goto v_reusejp_963_;
}
else
{
lean_object* v_reuseFailAlloc_965_; 
v_reuseFailAlloc_965_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_965_, 0, v___x_961_);
lean_ctor_set(v_reuseFailAlloc_965_, 1, v___x_962_);
v___x_964_ = v_reuseFailAlloc_965_;
goto v_reusejp_963_;
}
v_reusejp_963_:
{
return v___x_964_;
}
}
else
{
lean_object* v_k_x27_966_; uint8_t v___x_967_; 
v_k_x27_966_ = lean_array_fget_borrowed(v_ks_954_, v_x_951_);
v___x_967_ = lean_name_eq(v_x_952_, v_k_x27_966_);
if (v___x_967_ == 0)
{
lean_object* v___x_969_; 
if (v_isShared_958_ == 0)
{
v___x_969_ = v___x_957_;
goto v_reusejp_968_;
}
else
{
lean_object* v_reuseFailAlloc_973_; 
v_reuseFailAlloc_973_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_973_, 0, v_ks_954_);
lean_ctor_set(v_reuseFailAlloc_973_, 1, v_vs_955_);
v___x_969_ = v_reuseFailAlloc_973_;
goto v_reusejp_968_;
}
v_reusejp_968_:
{
lean_object* v___x_970_; lean_object* v___x_971_; 
v___x_970_ = lean_unsigned_to_nat(1u);
v___x_971_ = lean_nat_add(v_x_951_, v___x_970_);
lean_dec(v_x_951_);
v_x_950_ = v___x_969_;
v_x_951_ = v___x_971_;
goto _start;
}
}
else
{
lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_977_; 
v___x_974_ = lean_array_fset(v_ks_954_, v_x_951_, v_x_952_);
v___x_975_ = lean_array_fset(v_vs_955_, v_x_951_, v_x_953_);
lean_dec(v_x_951_);
if (v_isShared_958_ == 0)
{
lean_ctor_set(v___x_957_, 1, v___x_975_);
lean_ctor_set(v___x_957_, 0, v___x_974_);
v___x_977_ = v___x_957_;
goto v_reusejp_976_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v___x_974_);
lean_ctor_set(v_reuseFailAlloc_978_, 1, v___x_975_);
v___x_977_ = v_reuseFailAlloc_978_;
goto v_reusejp_976_;
}
v_reusejp_976_:
{
return v___x_977_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8___redArg(lean_object* v_n_980_, lean_object* v_k_981_, lean_object* v_v_982_){
_start:
{
lean_object* v___x_983_; lean_object* v___x_984_; 
v___x_983_ = lean_unsigned_to_nat(0u);
v___x_984_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8_spec__19___redArg(v_n_980_, v___x_983_, v_k_981_, v_v_982_);
return v___x_984_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_985_; 
v___x_985_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_985_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg(lean_object* v_x_986_, size_t v_x_987_, size_t v_x_988_, lean_object* v_x_989_, lean_object* v_x_990_){
_start:
{
if (lean_ptr_tag(v_x_986_) == 0)
{
lean_object* v_es_991_; size_t v___x_992_; size_t v___x_993_; lean_object* v_j_994_; lean_object* v___x_995_; uint8_t v___x_996_; 
v_es_991_ = lean_ctor_get(v_x_986_, 0);
v___x_992_ = ((size_t)31ULL);
v___x_993_ = lean_usize_land(v_x_987_, v___x_992_);
v_j_994_ = lean_usize_to_nat(v___x_993_);
v___x_995_ = lean_array_get_size(v_es_991_);
v___x_996_ = lean_nat_dec_lt(v_j_994_, v___x_995_);
if (v___x_996_ == 0)
{
lean_dec(v_j_994_);
lean_dec(v_x_990_);
lean_dec(v_x_989_);
return v_x_986_;
}
else
{
lean_object* v___x_998_; uint8_t v_isShared_999_; uint8_t v_isSharedCheck_1036_; 
lean_inc_ref(v_es_991_);
v_isSharedCheck_1036_ = !lean_is_exclusive(v_x_986_);
if (v_isSharedCheck_1036_ == 0)
{
lean_object* v_unused_1037_; 
v_unused_1037_ = lean_ctor_get(v_x_986_, 0);
lean_dec(v_unused_1037_);
v___x_998_ = v_x_986_;
v_isShared_999_ = v_isSharedCheck_1036_;
goto v_resetjp_997_;
}
else
{
lean_dec(v_x_986_);
v___x_998_ = lean_box(0);
v_isShared_999_ = v_isSharedCheck_1036_;
goto v_resetjp_997_;
}
v_resetjp_997_:
{
lean_object* v_xs_1000_; lean_object* v_v_1001_; lean_object* v___x_1002_; lean_object* v_xs_x27_1003_; lean_object* v___y_1005_; 
v_xs_1000_ = lean_ensure_exclusive_array(v_es_991_);
v_v_1001_ = lean_array_fget_borrowed(v_xs_1000_, v_j_994_);
v___x_1002_ = lean_box(0);
v_xs_x27_1003_ = lean_array_fset_exclusive_no_dec(v_xs_1000_, v_j_994_, v___x_1002_);
switch(lean_obj_tag(v_v_1001_))
{
case 0:
{
lean_object* v_key_1010_; lean_object* v_val_1011_; lean_object* v___x_1013_; uint8_t v_isShared_1014_; uint8_t v_isSharedCheck_1021_; 
v_key_1010_ = lean_ctor_get(v_v_1001_, 0);
v_val_1011_ = lean_ctor_get(v_v_1001_, 1);
v_isSharedCheck_1021_ = !lean_is_exclusive(v_v_1001_);
if (v_isSharedCheck_1021_ == 0)
{
v___x_1013_ = v_v_1001_;
v_isShared_1014_ = v_isSharedCheck_1021_;
goto v_resetjp_1012_;
}
else
{
lean_inc(v_val_1011_);
lean_inc(v_key_1010_);
lean_dec(v_v_1001_);
v___x_1013_ = lean_box(0);
v_isShared_1014_ = v_isSharedCheck_1021_;
goto v_resetjp_1012_;
}
v_resetjp_1012_:
{
uint8_t v___x_1015_; 
v___x_1015_ = lean_name_eq(v_x_989_, v_key_1010_);
if (v___x_1015_ == 0)
{
lean_object* v___x_1016_; lean_object* v___x_1017_; 
lean_del_object(v___x_1013_);
v___x_1016_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1010_, v_val_1011_, v_x_989_, v_x_990_);
v___x_1017_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1017_, 0, v___x_1016_);
v___y_1005_ = v___x_1017_;
goto v___jp_1004_;
}
else
{
lean_object* v___x_1019_; 
lean_dec(v_val_1011_);
lean_dec(v_key_1010_);
if (v_isShared_1014_ == 0)
{
lean_ctor_set(v___x_1013_, 1, v_x_990_);
lean_ctor_set(v___x_1013_, 0, v_x_989_);
v___x_1019_ = v___x_1013_;
goto v_reusejp_1018_;
}
else
{
lean_object* v_reuseFailAlloc_1020_; 
v_reuseFailAlloc_1020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1020_, 0, v_x_989_);
lean_ctor_set(v_reuseFailAlloc_1020_, 1, v_x_990_);
v___x_1019_ = v_reuseFailAlloc_1020_;
goto v_reusejp_1018_;
}
v_reusejp_1018_:
{
v___y_1005_ = v___x_1019_;
goto v___jp_1004_;
}
}
}
}
case 1:
{
lean_object* v_node_1022_; lean_object* v___x_1024_; uint8_t v_isShared_1025_; uint8_t v_isSharedCheck_1034_; 
v_node_1022_ = lean_ctor_get(v_v_1001_, 0);
v_isSharedCheck_1034_ = !lean_is_exclusive(v_v_1001_);
if (v_isSharedCheck_1034_ == 0)
{
v___x_1024_ = v_v_1001_;
v_isShared_1025_ = v_isSharedCheck_1034_;
goto v_resetjp_1023_;
}
else
{
lean_inc(v_node_1022_);
lean_dec(v_v_1001_);
v___x_1024_ = lean_box(0);
v_isShared_1025_ = v_isSharedCheck_1034_;
goto v_resetjp_1023_;
}
v_resetjp_1023_:
{
size_t v___x_1026_; size_t v___x_1027_; size_t v___x_1028_; size_t v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1032_; 
v___x_1026_ = ((size_t)5ULL);
v___x_1027_ = lean_usize_shift_right(v_x_987_, v___x_1026_);
v___x_1028_ = ((size_t)1ULL);
v___x_1029_ = lean_usize_add(v_x_988_, v___x_1028_);
v___x_1030_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg(v_node_1022_, v___x_1027_, v___x_1029_, v_x_989_, v_x_990_);
if (v_isShared_1025_ == 0)
{
lean_ctor_set(v___x_1024_, 0, v___x_1030_);
v___x_1032_ = v___x_1024_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v___x_1030_);
v___x_1032_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
v___y_1005_ = v___x_1032_;
goto v___jp_1004_;
}
}
}
case 2:
{
lean_object* v___x_1035_; 
v___x_1035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1035_, 0, v_x_989_);
lean_ctor_set(v___x_1035_, 1, v_x_990_);
v___y_1005_ = v___x_1035_;
goto v___jp_1004_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1004_:
{
lean_object* v___x_1006_; lean_object* v___x_1008_; 
v___x_1006_ = lean_array_fset(v_xs_x27_1003_, v_j_994_, v___y_1005_);
lean_dec(v_j_994_);
if (v_isShared_999_ == 0)
{
lean_ctor_set(v___x_998_, 0, v___x_1006_);
v___x_1008_ = v___x_998_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1009_; 
v_reuseFailAlloc_1009_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1009_, 0, v___x_1006_);
v___x_1008_ = v_reuseFailAlloc_1009_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
return v___x_1008_;
}
}
}
}
}
else
{
lean_object* v_ks_1038_; lean_object* v_vs_1039_; lean_object* v___x_1041_; uint8_t v_isShared_1042_; uint8_t v_isSharedCheck_1057_; 
v_ks_1038_ = lean_ctor_get(v_x_986_, 0);
v_vs_1039_ = lean_ctor_get(v_x_986_, 1);
v_isSharedCheck_1057_ = !lean_is_exclusive(v_x_986_);
if (v_isSharedCheck_1057_ == 0)
{
v___x_1041_ = v_x_986_;
v_isShared_1042_ = v_isSharedCheck_1057_;
goto v_resetjp_1040_;
}
else
{
lean_inc(v_vs_1039_);
lean_inc(v_ks_1038_);
lean_dec(v_x_986_);
v___x_1041_ = lean_box(0);
v_isShared_1042_ = v_isSharedCheck_1057_;
goto v_resetjp_1040_;
}
v_resetjp_1040_:
{
lean_object* v___x_1044_; 
if (v_isShared_1042_ == 0)
{
v___x_1044_ = v___x_1041_;
goto v_reusejp_1043_;
}
else
{
lean_object* v_reuseFailAlloc_1056_; 
v_reuseFailAlloc_1056_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1056_, 0, v_ks_1038_);
lean_ctor_set(v_reuseFailAlloc_1056_, 1, v_vs_1039_);
v___x_1044_ = v_reuseFailAlloc_1056_;
goto v_reusejp_1043_;
}
v_reusejp_1043_:
{
lean_object* v_newNode_1045_; size_t v___x_1046_; uint8_t v___x_1047_; 
v_newNode_1045_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8___redArg(v___x_1044_, v_x_989_, v_x_990_);
v___x_1046_ = ((size_t)7ULL);
v___x_1047_ = lean_usize_dec_le(v___x_1046_, v_x_988_);
if (v___x_1047_ == 0)
{
lean_object* v___x_1048_; lean_object* v___x_1049_; uint8_t v___x_1050_; 
v___x_1048_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1045_);
v___x_1049_ = lean_unsigned_to_nat(4u);
v___x_1050_ = lean_nat_dec_lt(v___x_1048_, v___x_1049_);
lean_dec(v___x_1048_);
if (v___x_1050_ == 0)
{
lean_object* v_ks_1051_; lean_object* v_vs_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; 
v_ks_1051_ = lean_ctor_get(v_newNode_1045_, 0);
lean_inc_ref(v_ks_1051_);
v_vs_1052_ = lean_ctor_get(v_newNode_1045_, 1);
lean_inc_ref(v_vs_1052_);
lean_dec_ref(v_newNode_1045_);
v___x_1053_ = lean_unsigned_to_nat(0u);
v___x_1054_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg___closed__0);
v___x_1055_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9___redArg(v_x_988_, v_ks_1051_, v_vs_1052_, v___x_1053_, v___x_1054_);
lean_dec_ref(v_vs_1052_);
lean_dec_ref(v_ks_1051_);
return v___x_1055_;
}
else
{
return v_newNode_1045_;
}
}
else
{
return v_newNode_1045_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9___redArg(size_t v_depth_1058_, lean_object* v_keys_1059_, lean_object* v_vals_1060_, lean_object* v_i_1061_, lean_object* v_entries_1062_){
_start:
{
lean_object* v___x_1063_; uint8_t v___x_1064_; 
v___x_1063_ = lean_array_get_size(v_keys_1059_);
v___x_1064_ = lean_nat_dec_lt(v_i_1061_, v___x_1063_);
if (v___x_1064_ == 0)
{
lean_dec(v_i_1061_);
return v_entries_1062_;
}
else
{
lean_object* v_k_1065_; lean_object* v_v_1066_; uint64_t v___y_1068_; 
v_k_1065_ = lean_array_fget_borrowed(v_keys_1059_, v_i_1061_);
v_v_1066_ = lean_array_fget_borrowed(v_vals_1060_, v_i_1061_);
if (lean_obj_tag(v_k_1065_) == 0)
{
uint64_t v___x_1079_; 
v___x_1079_ = 1723ULL;
v___y_1068_ = v___x_1079_;
goto v___jp_1067_;
}
else
{
uint64_t v_hash_1080_; 
v_hash_1080_ = lean_ctor_get_uint64(v_k_1065_, sizeof(void*)*2);
v___y_1068_ = v_hash_1080_;
goto v___jp_1067_;
}
v___jp_1067_:
{
size_t v_h_1069_; size_t v___x_1070_; lean_object* v___x_1071_; size_t v___x_1072_; size_t v___x_1073_; size_t v___x_1074_; size_t v_h_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; 
v_h_1069_ = lean_uint64_to_usize(v___y_1068_);
v___x_1070_ = ((size_t)5ULL);
v___x_1071_ = lean_unsigned_to_nat(1u);
v___x_1072_ = ((size_t)1ULL);
v___x_1073_ = lean_usize_sub(v_depth_1058_, v___x_1072_);
v___x_1074_ = lean_usize_mul(v___x_1070_, v___x_1073_);
v_h_1075_ = lean_usize_shift_right(v_h_1069_, v___x_1074_);
v___x_1076_ = lean_nat_add(v_i_1061_, v___x_1071_);
lean_dec(v_i_1061_);
lean_inc(v_v_1066_);
lean_inc(v_k_1065_);
v___x_1077_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg(v_entries_1062_, v_h_1075_, v_depth_1058_, v_k_1065_, v_v_1066_);
v_i_1061_ = v___x_1076_;
v_entries_1062_ = v___x_1077_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9___redArg___boxed(lean_object* v_depth_1081_, lean_object* v_keys_1082_, lean_object* v_vals_1083_, lean_object* v_i_1084_, lean_object* v_entries_1085_){
_start:
{
size_t v_depth_boxed_1086_; lean_object* v_res_1087_; 
v_depth_boxed_1086_ = lean_unbox_usize(v_depth_1081_);
lean_dec(v_depth_1081_);
v_res_1087_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9___redArg(v_depth_boxed_1086_, v_keys_1082_, v_vals_1083_, v_i_1084_, v_entries_1085_);
lean_dec_ref(v_vals_1083_);
lean_dec_ref(v_keys_1082_);
return v_res_1087_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg___boxed(lean_object* v_x_1088_, lean_object* v_x_1089_, lean_object* v_x_1090_, lean_object* v_x_1091_, lean_object* v_x_1092_){
_start:
{
size_t v_x_38601__boxed_1093_; size_t v_x_38602__boxed_1094_; lean_object* v_res_1095_; 
v_x_38601__boxed_1093_ = lean_unbox_usize(v_x_1089_);
lean_dec(v_x_1089_);
v_x_38602__boxed_1094_ = lean_unbox_usize(v_x_1090_);
lean_dec(v_x_1090_);
v_res_1095_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg(v_x_1088_, v_x_38601__boxed_1093_, v_x_38602__boxed_1094_, v_x_1091_, v_x_1092_);
return v_res_1095_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1___redArg(lean_object* v_x_1096_, lean_object* v_x_1097_, lean_object* v_x_1098_){
_start:
{
uint64_t v___y_1100_; 
if (lean_obj_tag(v_x_1097_) == 0)
{
uint64_t v___x_1104_; 
v___x_1104_ = 1723ULL;
v___y_1100_ = v___x_1104_;
goto v___jp_1099_;
}
else
{
uint64_t v_hash_1105_; 
v_hash_1105_ = lean_ctor_get_uint64(v_x_1097_, sizeof(void*)*2);
v___y_1100_ = v_hash_1105_;
goto v___jp_1099_;
}
v___jp_1099_:
{
size_t v___x_1101_; size_t v___x_1102_; lean_object* v___x_1103_; 
v___x_1101_ = lean_uint64_to_usize(v___y_1100_);
v___x_1102_ = ((size_t)1ULL);
v___x_1103_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg(v_x_1096_, v___x_1101_, v___x_1102_, v_x_1097_, v_x_1098_);
return v___x_1103_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__0___redArg(lean_object* v_a_1106_, lean_object* v_b_1107_){
_start:
{
lean_object* v_array_1108_; lean_object* v_start_1109_; lean_object* v_stop_1110_; lean_object* v___x_1112_; uint8_t v_isShared_1113_; uint8_t v_isSharedCheck_1123_; 
v_array_1108_ = lean_ctor_get(v_a_1106_, 0);
v_start_1109_ = lean_ctor_get(v_a_1106_, 1);
v_stop_1110_ = lean_ctor_get(v_a_1106_, 2);
v_isSharedCheck_1123_ = !lean_is_exclusive(v_a_1106_);
if (v_isSharedCheck_1123_ == 0)
{
v___x_1112_ = v_a_1106_;
v_isShared_1113_ = v_isSharedCheck_1123_;
goto v_resetjp_1111_;
}
else
{
lean_inc(v_stop_1110_);
lean_inc(v_start_1109_);
lean_inc(v_array_1108_);
lean_dec(v_a_1106_);
v___x_1112_ = lean_box(0);
v_isShared_1113_ = v_isSharedCheck_1123_;
goto v_resetjp_1111_;
}
v_resetjp_1111_:
{
uint8_t v___x_1114_; 
v___x_1114_ = lean_nat_dec_lt(v_start_1109_, v_stop_1110_);
if (v___x_1114_ == 0)
{
lean_del_object(v___x_1112_);
lean_dec(v_stop_1110_);
lean_dec(v_start_1109_);
lean_dec_ref(v_array_1108_);
return v_b_1107_;
}
else
{
lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1118_; 
v___x_1115_ = lean_unsigned_to_nat(1u);
v___x_1116_ = lean_nat_add(v_start_1109_, v___x_1115_);
lean_inc_ref(v_array_1108_);
if (v_isShared_1113_ == 0)
{
lean_ctor_set(v___x_1112_, 1, v___x_1116_);
v___x_1118_ = v___x_1112_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1122_; 
v_reuseFailAlloc_1122_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1122_, 0, v_array_1108_);
lean_ctor_set(v_reuseFailAlloc_1122_, 1, v___x_1116_);
lean_ctor_set(v_reuseFailAlloc_1122_, 2, v_stop_1110_);
v___x_1118_ = v_reuseFailAlloc_1122_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
lean_object* v___x_1119_; lean_object* v___x_1120_; 
v___x_1119_ = lean_array_fget(v_array_1108_, v_start_1109_);
lean_dec(v_start_1109_);
lean_dec_ref(v_array_1108_);
v___x_1120_ = lean_array_push(v_b_1107_, v___x_1119_);
v_a_1106_ = v___x_1118_;
v_b_1107_ = v___x_1120_;
goto _start;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15___redArg(lean_object* v_as_1124_, size_t v_sz_1125_, size_t v_i_1126_, lean_object* v_b_1127_, lean_object* v___y_1128_){
_start:
{
uint8_t v___x_1130_; 
v___x_1130_ = lean_usize_dec_lt(v_i_1126_, v_sz_1125_);
if (v___x_1130_ == 0)
{
uint8_t v_tag_1131_; 
v_tag_1131_ = 0;
struct lean_results_1 _res = {v_b_1127_, v_tag_1131_};
return _res;
}
else
{
lean_object* v_array_1132_; lean_object* v_start_1133_; lean_object* v_stop_1134_; uint8_t v___x_1135_; 
v_array_1132_ = lean_ctor_get(v_b_1127_, 0);
v_start_1133_ = lean_ctor_get(v_b_1127_, 1);
v_stop_1134_ = lean_ctor_get(v_b_1127_, 2);
v___x_1135_ = lean_nat_dec_lt(v_start_1133_, v_stop_1134_);
if (v___x_1135_ == 0)
{
uint8_t v_tag_1136_; 
v_tag_1136_ = 0;
struct lean_results_1 _res = {v_b_1127_, v_tag_1136_};
return _res;
}
else
{
lean_object* v___x_1138_; uint8_t v_isShared_1139_; uint8_t v_isSharedCheck_1170_; 
lean_inc(v_stop_1134_);
lean_inc(v_start_1133_);
lean_inc_ref(v_array_1132_);
v_isSharedCheck_1170_ = !lean_is_exclusive(v_b_1127_);
if (v_isSharedCheck_1170_ == 0)
{
lean_object* v_unused_1171_; lean_object* v_unused_1172_; lean_object* v_unused_1173_; 
v_unused_1171_ = lean_ctor_get(v_b_1127_, 2);
lean_dec(v_unused_1171_);
v_unused_1172_ = lean_ctor_get(v_b_1127_, 1);
lean_dec(v_unused_1172_);
v_unused_1173_ = lean_ctor_get(v_b_1127_, 0);
lean_dec(v_unused_1173_);
v___x_1138_ = v_b_1127_;
v_isShared_1139_ = v_isSharedCheck_1170_;
goto v_resetjp_1137_;
}
else
{
lean_dec(v_b_1127_);
v___x_1138_ = lean_box(0);
v_isShared_1139_ = v_isSharedCheck_1170_;
goto v_resetjp_1137_;
}
v_resetjp_1137_:
{
lean_object* v_a_1140_; lean_object* v_fvarId_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1146_; 
v_a_1140_ = lean_array_uget_borrowed(v_as_1124_, v_i_1126_);
v_fvarId_1141_ = lean_ctor_get(v_a_1140_, 0);
v___x_1142_ = lean_array_fget(v_array_1132_, v_start_1133_);
v___x_1143_ = lean_unsigned_to_nat(1u);
v___x_1144_ = lean_nat_add(v_start_1133_, v___x_1143_);
lean_dec(v_start_1133_);
if (v_isShared_1139_ == 0)
{
lean_ctor_set(v___x_1138_, 1, v___x_1144_);
v___x_1146_ = v___x_1138_;
goto v_reusejp_1145_;
}
else
{
lean_object* v_reuseFailAlloc_1169_; 
v_reuseFailAlloc_1169_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1169_, 0, v_array_1132_);
lean_ctor_set(v_reuseFailAlloc_1169_, 1, v___x_1144_);
lean_ctor_set(v_reuseFailAlloc_1169_, 2, v_stop_1134_);
v___x_1146_ = v_reuseFailAlloc_1169_;
goto v_reusejp_1145_;
}
v_reusejp_1145_:
{
lean_object* v___x_1147_; lean_object* v_subst_1148_; lean_object* v_used_1149_; lean_object* v_binderRenaming_1150_; lean_object* v_funDeclInfoMap_1151_; uint8_t v_simplified_1152_; lean_object* v_visited_1153_; lean_object* v_inline_1154_; lean_object* v_inlineLocal_1155_; lean_object* v___x_1157_; uint8_t v_isShared_1158_; uint8_t v_isSharedCheck_1168_; 
v___x_1147_ = lean_st_ref_take(v___y_1128_);
v_subst_1148_ = lean_ctor_get(v___x_1147_, 0);
v_used_1149_ = lean_ctor_get(v___x_1147_, 1);
v_binderRenaming_1150_ = lean_ctor_get(v___x_1147_, 2);
v_funDeclInfoMap_1151_ = lean_ctor_get(v___x_1147_, 3);
v_simplified_1152_ = lean_ctor_get_uint8(v___x_1147_, sizeof(void*)*7);
v_visited_1153_ = lean_ctor_get(v___x_1147_, 4);
v_inline_1154_ = lean_ctor_get(v___x_1147_, 5);
v_inlineLocal_1155_ = lean_ctor_get(v___x_1147_, 6);
v_isSharedCheck_1168_ = !lean_is_exclusive(v___x_1147_);
if (v_isSharedCheck_1168_ == 0)
{
v___x_1157_ = v___x_1147_;
v_isShared_1158_ = v_isSharedCheck_1168_;
goto v_resetjp_1156_;
}
else
{
lean_inc(v_inlineLocal_1155_);
lean_inc(v_inline_1154_);
lean_inc(v_visited_1153_);
lean_inc(v_funDeclInfoMap_1151_);
lean_inc(v_binderRenaming_1150_);
lean_inc(v_used_1149_);
lean_inc(v_subst_1148_);
lean_dec(v___x_1147_);
v___x_1157_ = lean_box(0);
v_isShared_1158_ = v_isSharedCheck_1168_;
goto v_resetjp_1156_;
}
v_resetjp_1156_:
{
lean_object* v___x_1159_; lean_object* v___x_1161_; 
lean_inc(v_fvarId_1141_);
v___x_1159_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0___redArg(v_subst_1148_, v_fvarId_1141_, v___x_1142_);
if (v_isShared_1158_ == 0)
{
lean_ctor_set(v___x_1157_, 0, v___x_1159_);
v___x_1161_ = v___x_1157_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v___x_1159_);
lean_ctor_set(v_reuseFailAlloc_1167_, 1, v_used_1149_);
lean_ctor_set(v_reuseFailAlloc_1167_, 2, v_binderRenaming_1150_);
lean_ctor_set(v_reuseFailAlloc_1167_, 3, v_funDeclInfoMap_1151_);
lean_ctor_set(v_reuseFailAlloc_1167_, 4, v_visited_1153_);
lean_ctor_set(v_reuseFailAlloc_1167_, 5, v_inline_1154_);
lean_ctor_set(v_reuseFailAlloc_1167_, 6, v_inlineLocal_1155_);
lean_ctor_set_uint8(v_reuseFailAlloc_1167_, sizeof(void*)*7, v_simplified_1152_);
v___x_1161_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
lean_object* v___x_1162_; size_t v___x_1163_; size_t v___x_1164_; 
v___x_1162_ = lean_st_ref_put(v___y_1128_, v___x_1161_);
v___x_1163_ = ((size_t)1ULL);
v___x_1164_ = lean_usize_add(v_i_1126_, v___x_1163_);
v_i_1126_ = v___x_1164_;
v_b_1127_ = v___x_1146_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15___redArg___boxed(lean_object* v_as_1174_, lean_object* v_sz_1175_, lean_object* v_i_1176_, lean_object* v_b_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_){
_start:
{
size_t v_sz_boxed_1180_; size_t v_i_boxed_1181_; lean_object* v_res_1182_; 
v_sz_boxed_1180_ = lean_unbox_usize(v_sz_1175_);
lean_dec(v_sz_1175_);
v_i_boxed_1181_ = lean_unbox_usize(v_i_1176_);
lean_dec(v_i_1176_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15___redArg(v_as_1174_, v_sz_boxed_1180_, v_i_boxed_1181_, v_b_1177_, v___y_1178_);
v_res_1182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1182_, 0, _res.v0);
}
lean_dec(v___y_1178_);
lean_dec_ref(v_as_1174_);
return v_res_1182_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12___redArg(lean_object* v_as_1183_, size_t v_i_1184_, size_t v_stop_1185_, lean_object* v_b_1186_, lean_object* v___y_1187_){
_start:
{
uint8_t v___x_1189_; 
v___x_1189_ = lean_usize_dec_eq(v_i_1184_, v_stop_1185_);
if (v___x_1189_ == 0)
{
uint8_t v___x_1190_; lean_object* v___x_1191_; lean_object* v___y_1192_; uint8_t v___y_1193_; 
v___x_1190_ = 0;
v___x_1191_ = lean_array_uget_borrowed(v_as_1183_, v_i_1184_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParam___redArg(v___x_1190_, v___x_1191_, v___y_1187_);
v___y_1192_ = _res.v0;
v___y_1193_ = _res.v1;
}
if (v___y_1193_ == 0)
{
size_t v___x_1194_; size_t v___x_1195_; 
v___x_1194_ = ((size_t)1ULL);
v___x_1195_ = lean_usize_add(v_i_1184_, v___x_1194_);
v_i_1184_ = v___x_1195_;
v_b_1186_ = v___y_1192_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1192_, v___y_1193_};
return _res;
}
}
else
{
uint8_t v_tag_1198_; 
v_tag_1198_ = 0;
struct lean_results_1 _res = {v_b_1186_, v_tag_1198_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12___redArg___boxed(lean_object* v_as_1199_, lean_object* v_i_1200_, lean_object* v_stop_1201_, lean_object* v_b_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_){
_start:
{
size_t v_i_boxed_1205_; size_t v_stop_boxed_1206_; lean_object* v_res_1207_; 
v_i_boxed_1205_ = lean_unbox_usize(v_i_1200_);
lean_dec(v_i_1200_);
v_stop_boxed_1206_ = lean_unbox_usize(v_stop_1201_);
lean_dec(v_stop_1201_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12___redArg(v_as_1199_, v_i_boxed_1205_, v_stop_boxed_1206_, v_b_1202_, v___y_1203_);
v_res_1207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1207_, 0, _res.v0);
}
lean_dec(v___y_1203_);
lean_dec_ref(v_as_1199_);
return v_res_1207_;
}
}
static lean_object* _init_l_panic___at___00Lean_Compiler_LCNF_Simp_simp_spec__3___closed__0(void){
_start:
{
lean_object* v___x_1208_; 
v___x_1208_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_1208_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Simp_simp_spec__3(lean_object* v_msg_1209_){
_start:
{
lean_object* v___x_1210_; lean_object* v___x_1211_; 
v___x_1210_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Simp_simp_spec__3___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Simp_simp_spec__3___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Simp_simp_spec__3___closed__0);
v___x_1211_ = lean_panic_fn_borrowed(v___x_1210_, v_msg_1209_);
return v___x_1211_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7___redArg(lean_object* v_as_1212_, size_t v_i_1213_, size_t v_stop_1214_, lean_object* v___y_1215_){
_start:
{
uint8_t v___x_1217_; 
v___x_1217_ = lean_usize_dec_eq(v_i_1213_, v_stop_1214_);
if (v___x_1217_ == 0)
{
lean_object* v___x_1218_; lean_object* v_type_1219_; uint8_t v___x_1220_; lean_object* v___y_1221_; uint8_t v___y_1222_; 
v___x_1218_ = lean_array_uget_borrowed(v_as_1212_, v_i_1213_);
v_type_1219_ = lean_ctor_get(v___x_1218_, 2);
v___x_1220_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isInductiveWithNoCtors___redArg(v_type_1219_, v___y_1215_);
v___y_1221_ = _res.v0;
v___y_1222_ = _res.v1;
}
if (v___y_1222_ == 0)
{
uint8_t v___x_1223_; 
v___x_1223_ = lean_unbox(v___y_1221_);
lean_dec(v___y_1221_);
if (v___x_1223_ == 0)
{
size_t v___x_1224_; size_t v___x_1225_; 
v___x_1224_ = ((size_t)1ULL);
v___x_1225_ = lean_usize_add(v_i_1213_, v___x_1224_);
v_i_1213_ = v___x_1225_;
goto _start;
}
else
{
uint8_t v_tag_1228_; lean_object* v___x_1229_; 
v_tag_1228_ = 0;
v___x_1229_ = lean_box(v___x_1220_);
struct lean_results_1 _res = {v___x_1229_, v_tag_1228_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1221_, v___y_1222_};
return _res;
}
}
else
{
uint8_t v___x_1230_; uint8_t v_tag_1231_; lean_object* v___x_1232_; 
v___x_1230_ = 0;
v_tag_1231_ = 0;
v___x_1232_ = lean_box(v___x_1230_);
struct lean_results_1 _res = {v___x_1232_, v_tag_1231_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7___redArg___boxed(lean_object* v_as_1233_, lean_object* v_i_1234_, lean_object* v_stop_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_){
_start:
{
size_t v_i_boxed_1238_; size_t v_stop_boxed_1239_; lean_object* v_res_1240_; 
v_i_boxed_1238_ = lean_unbox_usize(v_i_1234_);
lean_dec(v_i_1234_);
v_stop_boxed_1239_ = lean_unbox_usize(v_stop_1235_);
lean_dec(v_stop_1235_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7___redArg(v_as_1233_, v_i_boxed_1238_, v_stop_boxed_1239_, v___y_1236_);
v_res_1240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1240_, 0, _res.v0);
}
lean_dec(v___y_1236_);
lean_dec_ref(v_as_1233_);
return v_res_1240_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9___redArg(lean_object* v_as_1241_, size_t v_i_1242_, size_t v_stop_1243_, lean_object* v_b_1244_, lean_object* v___y_1245_){
_start:
{
uint8_t v___x_1247_; 
v___x_1247_ = lean_usize_dec_eq(v_i_1242_, v_stop_1243_);
if (v___x_1247_ == 0)
{
uint8_t v___x_1248_; lean_object* v___x_1249_; lean_object* v___y_1250_; uint8_t v___y_1251_; 
v___x_1248_ = 0;
v___x_1249_ = lean_array_uget_borrowed(v_as_1241_, v_i_1242_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParam___redArg(v___x_1248_, v___x_1249_, v___y_1245_);
v___y_1250_ = _res.v0;
v___y_1251_ = _res.v1;
}
if (v___y_1251_ == 0)
{
size_t v___x_1252_; size_t v___x_1253_; 
v___x_1252_ = ((size_t)1ULL);
v___x_1253_ = lean_usize_add(v_i_1242_, v___x_1252_);
v_i_1242_ = v___x_1253_;
v_b_1244_ = v___y_1250_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1250_, v___y_1251_};
return _res;
}
}
else
{
uint8_t v_tag_1256_; 
v_tag_1256_ = 0;
struct lean_results_1 _res = {v_b_1244_, v_tag_1256_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9___redArg___boxed(lean_object* v_as_1257_, lean_object* v_i_1258_, lean_object* v_stop_1259_, lean_object* v_b_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_){
_start:
{
size_t v_i_boxed_1263_; size_t v_stop_boxed_1264_; lean_object* v_res_1265_; 
v_i_boxed_1263_ = lean_unbox_usize(v_i_1258_);
lean_dec(v_i_1258_);
v_stop_boxed_1264_ = lean_unbox_usize(v_stop_1259_);
lean_dec(v_stop_1259_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9___redArg(v_as_1257_, v_i_boxed_1263_, v_stop_boxed_1264_, v_b_1260_, v___y_1261_);
v_res_1265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1265_, 0, _res.v0);
}
lean_dec(v___y_1261_);
lean_dec_ref(v_as_1257_);
return v_res_1265_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10___redArg(lean_object* v_as_1266_, size_t v_i_1267_, size_t v_stop_1268_, lean_object* v_b_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_){
_start:
{
lean_object* v_a_1276_; uint8_t v___x_1281_; 
v___x_1281_ = lean_usize_dec_eq(v_i_1267_, v_stop_1268_);
if (v___x_1281_ == 0)
{
lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; uint8_t v___x_1287_; 
v___x_1282_ = lean_unsigned_to_nat(0u);
v___x_1283_ = lean_array_uget_borrowed(v_as_1266_, v_i_1267_);
v___x_1284_ = l_Lean_Compiler_LCNF_Alt_getParams(v___x_1283_);
v___x_1285_ = lean_array_get_size(v___x_1284_);
v___x_1286_ = lean_box(0);
v___x_1287_ = lean_nat_dec_lt(v___x_1282_, v___x_1285_);
if (v___x_1287_ == 0)
{
lean_dec_ref(v___x_1284_);
v_a_1276_ = v___x_1286_;
goto v___jp_1275_;
}
else
{
size_t v___x_1288_; size_t v___x_1289_; lean_object* v___y_1290_; uint8_t v___y_1291_; 
v___x_1288_ = ((size_t)0ULL);
v___x_1289_ = lean_usize_of_nat(v___x_1285_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9___redArg(v___x_1284_, v___x_1288_, v___x_1289_, v___x_1286_, v___y_1271_);
v___y_1290_ = _res.v0;
v___y_1291_ = _res.v1;
}
lean_dec_ref(v___x_1284_);
if (v___y_1291_ == 0)
{
v_a_1276_ = v___y_1290_;
goto v___jp_1275_;
}
else
{
struct lean_results_1 _res = {v___y_1290_, v___y_1291_};
return _res;
}
}
}
else
{
uint8_t v_tag_1292_; 
v_tag_1292_ = 0;
struct lean_results_1 _res = {v_b_1269_, v_tag_1292_};
return _res;
}
v___jp_1275_:
{
size_t v___x_1277_; size_t v___x_1278_; 
v___x_1277_ = ((size_t)1ULL);
v___x_1278_ = lean_usize_add(v_i_1267_, v___x_1277_);
v_i_1267_ = v___x_1278_;
v_b_1269_ = v_a_1276_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10___redArg___boxed(lean_object* v_as_1293_, lean_object* v_i_1294_, lean_object* v_stop_1295_, lean_object* v_b_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_){
_start:
{
size_t v_i_boxed_1302_; size_t v_stop_boxed_1303_; lean_object* v_res_1304_; 
v_i_boxed_1302_ = lean_unbox_usize(v_i_1294_);
lean_dec(v_i_1294_);
v_stop_boxed_1303_ = lean_unbox_usize(v_stop_1295_);
lean_dec(v_stop_1295_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10___redArg(v_as_1293_, v_i_boxed_1302_, v_stop_boxed_1303_, v_b_1296_, v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_);
v_res_1304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1304_, 0, _res.v0);
}
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1299_);
lean_dec(v___y_1298_);
lean_dec_ref(v___y_1297_);
lean_dec_ref(v_as_1293_);
return v_res_1304_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13___redArg(lean_object* v_as_1305_, size_t v_i_1306_, size_t v_stop_1307_, lean_object* v___y_1308_){
_start:
{
uint8_t v___x_1310_; 
v___x_1310_ = lean_usize_dec_eq(v_i_1306_, v_stop_1307_);
if (v___x_1310_ == 0)
{
lean_object* v___x_1311_; lean_object* v_fvarId_1312_; uint8_t v___x_1313_; lean_object* v___y_1314_; uint8_t v___y_1315_; 
v___x_1311_ = lean_array_uget_borrowed(v_as_1305_, v_i_1306_);
v_fvarId_1312_ = lean_ctor_get(v___x_1311_, 0);
v___x_1313_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_isUsed___redArg(v_fvarId_1312_, v___y_1308_);
v___y_1314_ = _res.v0;
v___y_1315_ = _res.v1;
}
if (v___y_1315_ == 0)
{
uint8_t v___x_1316_; 
v___x_1316_ = lean_unbox(v___y_1314_);
lean_dec(v___y_1314_);
if (v___x_1316_ == 0)
{
size_t v___x_1317_; size_t v___x_1318_; 
v___x_1317_ = ((size_t)1ULL);
v___x_1318_ = lean_usize_add(v_i_1306_, v___x_1317_);
v_i_1306_ = v___x_1318_;
goto _start;
}
else
{
uint8_t v_tag_1321_; lean_object* v___x_1322_; 
v_tag_1321_ = 0;
v___x_1322_ = lean_box(v___x_1313_);
struct lean_results_1 _res = {v___x_1322_, v_tag_1321_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1314_, v___y_1315_};
return _res;
}
}
else
{
uint8_t v___x_1323_; uint8_t v_tag_1324_; lean_object* v___x_1325_; 
v___x_1323_ = 0;
v_tag_1324_ = 0;
v___x_1325_ = lean_box(v___x_1323_);
struct lean_results_1 _res = {v___x_1325_, v_tag_1324_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13___redArg___boxed(lean_object* v_as_1326_, lean_object* v_i_1327_, lean_object* v_stop_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_){
_start:
{
size_t v_i_boxed_1331_; size_t v_stop_boxed_1332_; lean_object* v_res_1333_; 
v_i_boxed_1331_ = lean_unbox_usize(v_i_1327_);
lean_dec(v_i_1327_);
v_stop_boxed_1332_ = lean_unbox_usize(v_stop_1328_);
lean_dec(v_stop_1328_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13___redArg(v_as_1326_, v_i_boxed_1331_, v_stop_boxed_1332_, v___y_1329_);
v_res_1333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1333_, 0, _res.v0);
}
lean_dec(v___y_1329_);
lean_dec_ref(v_as_1326_);
return v_res_1333_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_simp___closed__3(void){
_start:
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; 
v___x_1337_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simp___closed__2));
v___x_1338_ = lean_unsigned_to_nat(9u);
v___x_1339_ = lean_unsigned_to_nat(675u);
v___x_1340_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simp___closed__1));
v___x_1341_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simp___closed__0));
v___x_1342_ = l_mkPanicMessageWithDecl(v___x_1341_, v___x_1340_, v___x_1339_, v___x_1338_, v___x_1337_);
return v___x_1342_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__1(lean_object* v___x_1346_, lean_object* v___x_1347_, lean_object* v_fvarId_1348_, lean_object* v_k_1349_, lean_object* v_args_1350_, uint8_t v___x_1351_, lean_object* v___x_1352_, lean_object* v_result_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_){
_start:
{
lean_object* v_lower_1363_; lean_object* v_upper_1364_; uint8_t v___x_1379_; 
v___x_1379_ = lean_nat_dec_lt(v___x_1346_, v___x_1347_);
if (v___x_1379_ == 0)
{
lean_object* v___y_1380_; uint8_t v___y_1381_; 
lean_dec(v___x_1352_);
lean_dec_ref(v_args_1350_);
lean_dec(v___x_1347_);
lean_dec(v___x_1346_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(v_fvarId_1348_, v_result_1353_, v___y_1355_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_);
v___y_1380_ = _res.v0;
v___y_1381_ = _res.v1;
}
if (v___y_1381_ == 0)
{
lean_dec(v___y_1380_);
lean_inc_ref(v___y_1359_);
return l_Lean_Compiler_LCNF_Simp_simp(v_k_1349_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_);
}
else
{
uint8_t v_tag_1384_; 
lean_dec_ref(v_k_1349_);
v_tag_1384_ = 1;
struct lean_results_1 _res = {v___y_1380_, v_tag_1384_};
return _res;
}
}
else
{
uint8_t v___x_1385_; 
v___x_1385_ = lean_nat_dec_le(v___x_1346_, v___x_1352_);
if (v___x_1385_ == 0)
{
lean_dec(v___x_1352_);
v_lower_1363_ = v___x_1346_;
v_upper_1364_ = v___x_1347_;
goto v___jp_1362_;
}
else
{
lean_dec(v___x_1346_);
v_lower_1363_ = v___x_1352_;
v_upper_1364_ = v___x_1347_;
goto v___jp_1362_;
}
}
v___jp_1362_:
{
lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___y_1369_; uint8_t v___y_1370_; 
v___x_1365_ = l_Array_toSubarray___redArg(v_args_1350_, v_lower_1363_, v_upper_1364_);
v___x_1366_ = l_Subarray_copy___redArg(v___x_1365_);
v___x_1367_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1367_, 0, v_result_1353_);
lean_ctor_set(v___x_1367_, 1, v___x_1366_);
v___x_1368_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_1351_, v___x_1367_, v___x_1368_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_);
v___y_1369_ = _res.v0;
v___y_1370_ = _res.v1;
}
if (v___y_1370_ == 0)
{
lean_object* v_fvarId_1371_; lean_object* v___y_1372_; uint8_t v___y_1373_; 
v_fvarId_1371_ = lean_ctor_get(v___y_1369_, 0);
lean_inc(v_fvarId_1371_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(v_fvarId_1348_, v_fvarId_1371_, v___y_1355_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_);
v___y_1372_ = _res.v0;
v___y_1373_ = _res.v1;
}
if (v___y_1373_ == 0)
{
lean_object* v___x_1374_; 
lean_dec(v___y_1372_);
v___x_1374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1374_, 0, v___y_1369_);
lean_ctor_set(v___x_1374_, 1, v_k_1349_);
lean_inc_ref(v___y_1359_);
return l_Lean_Compiler_LCNF_Simp_simp(v___x_1374_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_);
}
else
{
uint8_t v_tag_1377_; 
lean_dec(v___y_1369_);
lean_dec_ref(v_k_1349_);
v_tag_1377_ = 1;
struct lean_results_1 _res = {v___y_1372_, v_tag_1377_};
return _res;
}
}
else
{
uint8_t v_tag_1378_; 
lean_dec_ref(v_k_1349_);
lean_dec(v_fvarId_1348_);
v_tag_1378_ = 1;
struct lean_results_1 _res = {v___y_1369_, v_tag_1378_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__1___boxed(lean_object* v___x_1386_, lean_object* v___x_1387_, lean_object* v_fvarId_1388_, lean_object* v_k_1389_, lean_object* v_args_1390_, lean_object* v___x_1391_, lean_object* v___x_1392_, lean_object* v_result_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_){
_start:
{
uint8_t v___x_39472__boxed_1402_; lean_object* v_res_1403_; 
v___x_39472__boxed_1402_ = lean_unbox(v___x_1391_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__1(v___x_1386_, v___x_1387_, v_fvarId_1388_, v_k_1389_, v_args_1390_, v___x_39472__boxed_1402_, v___x_1392_, v_result_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_);
v_res_1403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1403_, 0, _res.v0);
}
lean_dec(v___y_1400_);
lean_dec_ref(v___y_1399_);
lean_dec(v___y_1398_);
lean_dec_ref(v___y_1397_);
lean_dec_ref(v___y_1396_);
lean_dec(v___y_1395_);
lean_dec_ref(v___y_1394_);
return v_res_1403_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_inlineApp_x3f(lean_object* v_letDecl_1404_, lean_object* v_k_1405_, lean_object* v_a_1406_, lean_object* v_a_1407_, lean_object* v_a_1408_, lean_object* v_a_1409_, lean_object* v_a_1410_, lean_object* v_a_1411_, lean_object* v_a_1412_){
_start:
{
lean_object* v_fvarId_1414_; lean_object* v_value_1415_; lean_object* v___x_1417_; uint8_t v_isShared_1418_; uint8_t v_isSharedCheck_1582_; 
v_fvarId_1414_ = lean_ctor_get(v_letDecl_1404_, 0);
v_value_1415_ = lean_ctor_get(v_letDecl_1404_, 3);
v_isSharedCheck_1582_ = !lean_is_exclusive(v_letDecl_1404_);
if (v_isSharedCheck_1582_ == 0)
{
lean_object* v_unused_1583_; lean_object* v_unused_1584_; 
v_unused_1583_ = lean_ctor_get(v_letDecl_1404_, 2);
lean_dec(v_unused_1583_);
v_unused_1584_ = lean_ctor_get(v_letDecl_1404_, 1);
lean_dec(v_unused_1584_);
v___x_1417_ = v_letDecl_1404_;
v_isShared_1418_ = v_isSharedCheck_1582_;
goto v_resetjp_1416_;
}
else
{
lean_inc(v_value_1415_);
lean_inc(v_fvarId_1414_);
lean_dec(v_letDecl_1404_);
v___x_1417_ = lean_box(0);
v_isShared_1418_ = v_isSharedCheck_1582_;
goto v_resetjp_1416_;
}
v_resetjp_1416_:
{
lean_object* v___y_1419_; uint8_t v___y_1420_; 
lean_inc(v_value_1415_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f(v_value_1415_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_, v_a_1410_, v_a_1411_, v_a_1412_);
v___y_1419_ = _res.v0;
v___y_1420_ = _res.v1;
}
if (v___y_1420_ == 0)
{
if (lean_obj_tag(v___y_1419_) == 1)
{
lean_object* v_val_1421_; lean_object* v___x_1423_; uint8_t v_isShared_1424_; uint8_t v_isSharedCheck_1578_; 
v_val_1421_ = lean_ctor_get(v___y_1419_, 0);
v_isSharedCheck_1578_ = !lean_is_exclusive(v___y_1419_);
if (v_isSharedCheck_1578_ == 0)
{
v___x_1423_ = v___y_1419_;
v_isShared_1424_ = v_isSharedCheck_1578_;
goto v_resetjp_1422_;
}
else
{
lean_inc(v_val_1421_);
lean_dec(v___y_1419_);
v___x_1423_ = lean_box(0);
v_isShared_1424_ = v_isSharedCheck_1578_;
goto v_resetjp_1422_;
}
v_resetjp_1422_:
{
lean_object* v_params_1425_; lean_object* v_value_1426_; lean_object* v_fType_1427_; lean_object* v_args_1428_; uint8_t v_recursive_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; uint8_t v___x_1432_; lean_object* v___y_1434_; lean_object* v___y_1435_; lean_object* v___y_1436_; uint8_t v___y_1437_; lean_object* v___y_1438_; lean_object* v___y_1439_; lean_object* v___y_1440_; lean_object* v___y_1441_; lean_object* v___y_1442_; lean_object* v___y_1443_; lean_object* v___y_1444_; lean_object* v___y_1445_; lean_object* v___y_1446_; lean_object* v___y_1522_; lean_object* v___y_1523_; lean_object* v___y_1524_; lean_object* v___y_1525_; lean_object* v___y_1526_; lean_object* v___y_1527_; lean_object* v___y_1528_; 
v_params_1425_ = lean_ctor_get(v_val_1421_, 0);
v_value_1426_ = lean_ctor_get(v_val_1421_, 1);
v_fType_1427_ = lean_ctor_get(v_val_1421_, 2);
v_args_1428_ = lean_ctor_get(v_val_1421_, 3);
v_recursive_1429_ = lean_ctor_get_uint8(v_val_1421_, sizeof(void*)*4 + 2);
v___x_1430_ = lean_array_get_size(v_args_1428_);
v___x_1431_ = l_Lean_Compiler_LCNF_Simp_InlineCandidateInfo_arity(v_val_1421_);
v___x_1432_ = lean_nat_dec_lt(v___x_1430_, v___x_1431_);
if (lean_obj_tag(v_value_1415_) == 3)
{
lean_object* v_declName_1565_; lean_object* v___y_1566_; uint8_t v___y_1567_; 
v_declName_1565_ = lean_ctor_get(v_value_1415_, 0);
lean_inc_n(v_declName_1565_, 2);
lean_dec_ref_known(v_value_1415_, 3);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check(v_recursive_1429_, v_declName_1565_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_, v_a_1410_, v_a_1411_, v_a_1412_);
v___y_1566_ = _res.v0;
v___y_1567_ = _res.v1;
}
if (v___y_1567_ == 0)
{
lean_object* v_declName_1568_; lean_object* v_config_1569_; lean_object* v_inlineStack_1570_; lean_object* v_inlineStackOccs_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1575_; 
v_declName_1568_ = lean_ctor_get(v_a_1406_, 0);
v_config_1569_ = lean_ctor_get(v_a_1406_, 1);
v_inlineStack_1570_ = lean_ctor_get(v_a_1406_, 2);
v_inlineStackOccs_1571_ = lean_ctor_get(v_a_1406_, 3);
lean_inc(v_inlineStack_1570_);
lean_inc(v_declName_1565_);
v___x_1572_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1572_, 0, v_declName_1565_);
lean_ctor_set(v___x_1572_, 1, v_inlineStack_1570_);
lean_inc_ref(v_inlineStackOccs_1571_);
v___x_1573_ = l_Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1___redArg(v_inlineStackOccs_1571_, v_declName_1565_, v___y_1566_);
lean_inc_ref(v_config_1569_);
lean_inc(v_declName_1568_);
if (v_isShared_1418_ == 0)
{
lean_ctor_set(v___x_1417_, 3, v___x_1573_);
lean_ctor_set(v___x_1417_, 2, v___x_1572_);
lean_ctor_set(v___x_1417_, 1, v_config_1569_);
lean_ctor_set(v___x_1417_, 0, v_declName_1568_);
v___x_1575_ = v___x_1417_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1576_; 
v_reuseFailAlloc_1576_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1576_, 0, v_declName_1568_);
lean_ctor_set(v_reuseFailAlloc_1576_, 1, v_config_1569_);
lean_ctor_set(v_reuseFailAlloc_1576_, 2, v___x_1572_);
lean_ctor_set(v_reuseFailAlloc_1576_, 3, v___x_1573_);
v___x_1575_ = v_reuseFailAlloc_1576_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
v___y_1522_ = v___x_1575_;
v___y_1523_ = v_a_1407_;
v___y_1524_ = v_a_1408_;
v___y_1525_ = v_a_1409_;
v___y_1526_ = v_a_1410_;
v___y_1527_ = v_a_1411_;
v___y_1528_ = v_a_1412_;
goto v___jp_1521_;
}
}
else
{
uint8_t v_tag_1577_; 
lean_dec(v_declName_1565_);
lean_dec(v___x_1431_);
lean_del_object(v___x_1423_);
lean_dec(v_val_1421_);
lean_del_object(v___x_1417_);
lean_dec(v_fvarId_1414_);
lean_dec_ref(v_k_1405_);
v_tag_1577_ = 1;
struct lean_results_1 _res = {v___y_1566_, v_tag_1577_};
return _res;
}
}
else
{
lean_del_object(v___x_1417_);
lean_dec(v_value_1415_);
lean_inc_ref(v_a_1406_);
v___y_1522_ = v_a_1406_;
v___y_1523_ = v_a_1407_;
v___y_1524_ = v_a_1408_;
v___y_1525_ = v_a_1409_;
v___y_1526_ = v_a_1410_;
v___y_1527_ = v_a_1411_;
v___y_1528_ = v_a_1412_;
goto v___jp_1521_;
}
v___jp_1433_:
{
lean_object* v___y_1447_; uint8_t v___y_1448_; 
lean_inc_ref(v___y_1444_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simp(v___y_1443_, v___y_1435_, v___y_1442_, v___y_1439_, v___y_1438_, v___y_1440_, v___y_1444_, v___y_1436_);
v___y_1447_ = _res.v0;
v___y_1448_ = _res.v1;
}
if (v___y_1448_ == 0)
{
lean_object* v___y_1449_; uint8_t v___y_1450_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_1442_);
v___y_1449_ = _res.v0;
v___y_1450_ = _res.v1;
}
if (v___y_1450_ == 0)
{
uint8_t v___x_1451_; 
lean_dec(v___y_1449_);
v___x_1451_ = l___private_Lean_Compiler_LCNF_Simp_Main_0__Lean_Compiler_LCNF_Simp_oneExitPointQuick_go(v___y_1447_);
if (v___x_1451_ == 0)
{
lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___y_1454_; uint8_t v___y_1455_; 
lean_dec_ref(v___y_1445_);
v___x_1452_ = lean_mk_empty_array_with_capacity(v___y_1446_);
lean_dec(v___y_1446_);
lean_inc_ref(v___x_1452_);
v___x_1453_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__0___redArg(v___y_1434_, v___x_1452_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_inferAppType(v___y_1437_, v_fType_1427_, v___x_1453_, v___y_1438_, v___y_1440_, v___y_1444_, v___y_1436_);
v___y_1454_ = _res.v0;
v___y_1455_ = _res.v1;
}
if (v___y_1455_ == 0)
{
lean_object* v___x_1456_; uint8_t v___x_1457_; 
v___x_1456_ = l_Lean_Expr_headBeta(v___y_1454_);
v___x_1457_ = l_Lean_Expr_isForall(v___x_1456_);
lean_dec_ref(v___x_1456_);
if (v___x_1457_ == 0)
{
lean_object* v___y_1458_; uint8_t v___y_1459_; 
lean_dec_ref(v___x_1452_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxParam(v___y_1437_, v___y_1454_, v___x_1432_, v___y_1438_, v___y_1440_, v___y_1444_, v___y_1436_);
v___y_1458_ = _res.v0;
v___y_1459_ = _res.v1;
}
if (v___y_1459_ == 0)
{
lean_object* v_fvarId_1460_; lean_object* v___x_1461_; 
v_fvarId_1460_ = lean_ctor_get(v___y_1458_, 0);
lean_inc(v___y_1436_);
lean_inc_ref(v___y_1444_);
lean_inc(v___y_1440_);
lean_inc_ref(v___y_1438_);
lean_inc_ref(v___y_1439_);
lean_inc(v___y_1442_);
lean_inc(v_fvarId_1460_);
v___x_1461_ = lean_apply_9(v___y_1441_, v_fvarId_1460_, v___y_1435_, v___y_1442_, v___y_1439_, v___y_1438_, v___y_1440_, v___y_1444_, v___y_1436_, lean_box(0));
if (lean_ptr_tag(v___x_1461_) == 0)
{
lean_object* v_a_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___y_1467_; uint8_t v___y_1468_; 
v_a_1462_ = lean_ctor_get(v___x_1461_, 0);
lean_inc(v_a_1462_);
lean_dec_ref_known(v___x_1461_, 1);
v___x_1463_ = lean_unsigned_to_nat(1u);
v___x_1464_ = lean_mk_empty_array_with_capacity(v___x_1463_);
v___x_1465_ = lean_array_push(v___x_1464_, v___y_1458_);
v___x_1466_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxJpDecl(v___y_1437_, v___x_1465_, v_a_1462_, v___x_1466_, v___y_1438_, v___y_1440_, v___y_1444_, v___y_1436_);
v___y_1467_ = _res.v0;
v___y_1468_ = _res.v1;
}
if (v___y_1468_ == 0)
{
lean_object* v___f_1469_; lean_object* v___y_1470_; uint8_t v___y_1471_; 
lean_inc(v___y_1467_);
v___f_1469_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1469_, 0, v___y_1467_);
lean_closure_set(v___f_1469_, 1, v___x_1463_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CompilerM_codeBind(v___y_1437_, v___y_1447_, v___f_1469_, v___y_1438_, v___y_1440_, v___y_1444_, v___y_1436_);
v___y_1470_ = _res.v0;
v___y_1471_ = _res.v1;
}
if (v___y_1471_ == 0)
{
lean_object* v___x_1472_; lean_object* v___x_1474_; 
v___x_1472_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1472_, 0, v___y_1467_);
lean_ctor_set(v___x_1472_, 1, v___y_1470_);
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 0, v___x_1472_);
v___x_1474_ = v___x_1423_;
goto v_reusejp_1473_;
}
else
{
lean_object* v_reuseFailAlloc_1476_; 
v_reuseFailAlloc_1476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1476_, 0, v___x_1472_);
v___x_1474_ = v_reuseFailAlloc_1476_;
goto v_reusejp_1473_;
}
v_reusejp_1473_:
{
uint8_t v_tag_1475_; 
v_tag_1475_ = 0;
struct lean_results_1 _res = {v___x_1474_, v_tag_1475_};
return _res;
}
}
else
{
uint8_t v_tag_1477_; 
lean_dec(v___y_1467_);
lean_del_object(v___x_1423_);
v_tag_1477_ = 1;
struct lean_results_1 _res = {v___y_1470_, v_tag_1477_};
return _res;
}
}
else
{
uint8_t v_tag_1478_; 
lean_dec(v___y_1447_);
lean_del_object(v___x_1423_);
v_tag_1478_ = 1;
struct lean_results_1 _res = {v___y_1467_, v_tag_1478_};
return _res;
}
}
else
{
lean_object* v_a_1479_; uint8_t v_tag_1480_; 
lean_dec(v___y_1458_);
lean_dec(v___y_1447_);
lean_del_object(v___x_1423_);
v_a_1479_ = lean_ctor_get(v___x_1461_, 0);
lean_inc(v_a_1479_);
lean_dec_ref_known(v___x_1461_, 1);
v_tag_1480_ = 1;
struct lean_results_1 _res = {v_a_1479_, v_tag_1480_};
return _res;
}
}
else
{
uint8_t v_tag_1481_; 
lean_dec(v___y_1447_);
lean_dec_ref(v___y_1441_);
lean_dec_ref(v___y_1435_);
lean_del_object(v___x_1423_);
v_tag_1481_ = 1;
struct lean_results_1 _res = {v___y_1458_, v_tag_1481_};
return _res;
}
}
else
{
lean_object* v___x_1482_; lean_object* v___y_1483_; uint8_t v___y_1484_; 
lean_dec(v___y_1454_);
v___x_1482_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_specializePartialApp___closed__4));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxFunDecl(v___x_1452_, v___y_1447_, v___x_1482_, v___y_1438_, v___y_1440_, v___y_1444_, v___y_1436_);
v___y_1483_ = _res.v0;
v___y_1484_ = _res.v1;
}
if (v___y_1484_ == 0)
{
lean_object* v___y_1485_; uint8_t v___y_1486_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FunDecl_etaExpand(v___y_1483_, v___y_1438_, v___y_1440_, v___y_1444_, v___y_1436_);
v___y_1485_ = _res.v0;
v___y_1486_ = _res.v1;
}
if (v___y_1486_ == 0)
{
lean_object* v_fvarId_1487_; lean_object* v___x_1488_; 
v_fvarId_1487_ = lean_ctor_get(v___y_1485_, 0);
lean_inc(v___y_1436_);
lean_inc_ref(v___y_1444_);
lean_inc(v___y_1440_);
lean_inc_ref(v___y_1438_);
lean_inc_ref(v___y_1439_);
lean_inc(v___y_1442_);
lean_inc_ref(v___y_1435_);
lean_inc(v_fvarId_1487_);
v___x_1488_ = lean_apply_9(v___y_1441_, v_fvarId_1487_, v___y_1435_, v___y_1442_, v___y_1439_, v___y_1438_, v___y_1440_, v___y_1444_, v___y_1436_, lean_box(0));
if (lean_ptr_tag(v___x_1488_) == 0)
{
lean_object* v_a_1489_; lean_object* v___x_1491_; uint8_t v_isShared_1492_; uint8_t v_isSharedCheck_1506_; 
v_a_1489_ = lean_ctor_get(v___x_1488_, 0);
v_isSharedCheck_1506_ = !lean_is_exclusive(v___x_1488_);
if (v_isSharedCheck_1506_ == 0)
{
v___x_1491_ = v___x_1488_;
v_isShared_1492_ = v_isSharedCheck_1506_;
goto v_resetjp_1490_;
}
else
{
lean_inc(v_a_1489_);
lean_dec(v___x_1488_);
v___x_1491_ = lean_box(0);
v_isShared_1492_ = v_isSharedCheck_1506_;
goto v_resetjp_1490_;
}
v_resetjp_1490_:
{
lean_object* v___x_1494_; 
if (v_isShared_1492_ == 0)
{
lean_ctor_set_tag(v___x_1491_, 1);
lean_ctor_set(v___x_1491_, 0, v___y_1485_);
v___x_1494_ = v___x_1491_;
goto v_reusejp_1493_;
}
else
{
lean_object* v_reuseFailAlloc_1505_; 
v_reuseFailAlloc_1505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1505_, 0, v___y_1485_);
v___x_1494_ = v_reuseFailAlloc_1505_;
goto v_reusejp_1493_;
}
v_reusejp_1493_:
{
lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___y_1498_; uint8_t v___y_1499_; 
v___x_1495_ = lean_unsigned_to_nat(1u);
v___x_1496_ = lean_mk_empty_array_with_capacity(v___x_1495_);
v___x_1497_ = lean_array_push(v___x_1496_, v___x_1494_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_attachCodeDecls(v___x_1497_, v_a_1489_, v___y_1435_, v___y_1442_, v___y_1439_, v___y_1438_, v___y_1440_, v___y_1444_, v___y_1436_);
v___y_1498_ = _res.v0;
v___y_1499_ = _res.v1;
}
lean_dec_ref(v___y_1435_);
lean_dec_ref(v___x_1497_);
if (v___y_1499_ == 0)
{
lean_object* v___x_1501_; 
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 0, v___y_1498_);
v___x_1501_ = v___x_1423_;
goto v_reusejp_1500_;
}
else
{
lean_object* v_reuseFailAlloc_1503_; 
v_reuseFailAlloc_1503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1503_, 0, v___y_1498_);
v___x_1501_ = v_reuseFailAlloc_1503_;
goto v_reusejp_1500_;
}
v_reusejp_1500_:
{
uint8_t v_tag_1502_; 
v_tag_1502_ = 0;
struct lean_results_1 _res = {v___x_1501_, v_tag_1502_};
return _res;
}
}
else
{
uint8_t v_tag_1504_; 
lean_del_object(v___x_1423_);
v_tag_1504_ = 1;
struct lean_results_1 _res = {v___y_1498_, v_tag_1504_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1507_; uint8_t v_tag_1508_; 
lean_dec(v___y_1485_);
lean_dec_ref(v___y_1435_);
lean_del_object(v___x_1423_);
v_a_1507_ = lean_ctor_get(v___x_1488_, 0);
lean_inc(v_a_1507_);
lean_dec_ref_known(v___x_1488_, 1);
v_tag_1508_ = 1;
struct lean_results_1 _res = {v_a_1507_, v_tag_1508_};
return _res;
}
}
else
{
uint8_t v_tag_1509_; 
lean_dec_ref(v___y_1441_);
lean_dec_ref(v___y_1435_);
lean_del_object(v___x_1423_);
v_tag_1509_ = 1;
struct lean_results_1 _res = {v___y_1485_, v_tag_1509_};
return _res;
}
}
else
{
uint8_t v_tag_1510_; 
lean_dec_ref(v___y_1441_);
lean_dec_ref(v___y_1435_);
lean_del_object(v___x_1423_);
v_tag_1510_ = 1;
struct lean_results_1 _res = {v___y_1483_, v_tag_1510_};
return _res;
}
}
}
else
{
uint8_t v_tag_1511_; 
lean_dec_ref(v___x_1452_);
lean_dec(v___y_1447_);
lean_dec_ref(v___y_1441_);
lean_dec_ref(v___y_1435_);
lean_del_object(v___x_1423_);
v_tag_1511_ = 1;
struct lean_results_1 _res = {v___y_1454_, v_tag_1511_};
return _res;
}
}
else
{
lean_object* v___y_1512_; uint8_t v___y_1513_; 
lean_dec(v___y_1446_);
lean_dec_ref(v___y_1441_);
lean_dec_ref(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec_ref(v_fType_1427_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CompilerM_codeBind(v___y_1437_, v___y_1447_, v___y_1445_, v___y_1438_, v___y_1440_, v___y_1444_, v___y_1436_);
v___y_1512_ = _res.v0;
v___y_1513_ = _res.v1;
}
if (v___y_1513_ == 0)
{
lean_object* v___x_1515_; 
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 0, v___y_1512_);
v___x_1515_ = v___x_1423_;
goto v_reusejp_1514_;
}
else
{
lean_object* v_reuseFailAlloc_1517_; 
v_reuseFailAlloc_1517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1517_, 0, v___y_1512_);
v___x_1515_ = v_reuseFailAlloc_1517_;
goto v_reusejp_1514_;
}
v_reusejp_1514_:
{
uint8_t v_tag_1516_; 
v_tag_1516_ = 0;
struct lean_results_1 _res = {v___x_1515_, v_tag_1516_};
return _res;
}
}
else
{
uint8_t v_tag_1518_; 
lean_del_object(v___x_1423_);
v_tag_1518_ = 1;
struct lean_results_1 _res = {v___y_1512_, v_tag_1518_};
return _res;
}
}
}
else
{
uint8_t v_tag_1519_; 
lean_dec(v___y_1447_);
lean_dec(v___y_1446_);
lean_dec_ref(v___y_1445_);
lean_dec_ref(v___y_1441_);
lean_dec_ref(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec_ref(v_fType_1427_);
lean_del_object(v___x_1423_);
v_tag_1519_ = 1;
struct lean_results_1 _res = {v___y_1449_, v_tag_1519_};
return _res;
}
}
else
{
uint8_t v_tag_1520_; 
lean_dec(v___y_1446_);
lean_dec_ref(v___y_1445_);
lean_dec_ref(v___y_1441_);
lean_dec_ref(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec_ref(v_fType_1427_);
lean_del_object(v___x_1423_);
v_tag_1520_ = 1;
struct lean_results_1 _res = {v___y_1447_, v_tag_1520_};
return _res;
}
}
v___jp_1521_:
{
if (v___x_1432_ == 0)
{
lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___y_1532_; uint8_t v___y_1533_; 
lean_inc_ref_n(v_args_1428_, 2);
lean_inc_ref(v_fType_1427_);
lean_inc_ref(v_value_1426_);
lean_inc_ref(v_params_1425_);
lean_dec(v_val_1421_);
v___x_1529_ = lean_unsigned_to_nat(0u);
lean_inc(v___x_1431_);
v___x_1530_ = l_Array_toSubarray___redArg(v_args_1428_, v___x_1529_, v___x_1431_);
lean_inc_ref(v___x_1530_);
v___x_1531_ = l_Subarray_copy___redArg(v___x_1530_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_betaReduce(v_params_1425_, v_value_1426_, v___x_1531_, v___x_1432_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_);
v___y_1532_ = _res.v0;
v___y_1533_ = _res.v1;
}
lean_dec_ref(v_params_1425_);
if (v___y_1533_ == 0)
{
uint8_t v___x_1534_; lean_object* v___x_1535_; lean_object* v___f_1536_; lean_object* v___f_1537_; uint8_t v___x_1538_; 
v___x_1534_ = 0;
v___x_1535_ = lean_box(v___x_1534_);
lean_inc_ref(v_k_1405_);
lean_inc(v_fvarId_1414_);
lean_inc(v___x_1431_);
v___f_1536_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__1___boxed), 16, 7);
lean_closure_set(v___f_1536_, 0, v___x_1431_);
lean_closure_set(v___f_1536_, 1, v___x_1430_);
lean_closure_set(v___f_1536_, 2, v_fvarId_1414_);
lean_closure_set(v___f_1536_, 3, v_k_1405_);
lean_closure_set(v___f_1536_, 4, v_args_1428_);
lean_closure_set(v___f_1536_, 5, v___x_1535_);
lean_closure_set(v___f_1536_, 6, v___x_1529_);
lean_inc_ref(v___y_1524_);
lean_inc_ref(v___y_1522_);
lean_inc_ref(v___f_1536_);
lean_inc(v___y_1523_);
v___f_1537_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___lam__2___boxed), 10, 4);
lean_closure_set(v___f_1537_, 0, v___y_1523_);
lean_closure_set(v___f_1537_, 1, v___f_1536_);
lean_closure_set(v___f_1537_, 2, v___y_1522_);
lean_closure_set(v___f_1537_, 3, v___y_1524_);
v___x_1538_ = l_Lean_Compiler_LCNF_Code_isReturnOf___redArg(v_k_1405_, v_fvarId_1414_);
lean_dec(v_fvarId_1414_);
lean_dec_ref(v_k_1405_);
if (v___x_1538_ == 0)
{
lean_dec(v___x_1431_);
v___y_1434_ = v___x_1530_;
v___y_1435_ = v___y_1522_;
v___y_1436_ = v___y_1528_;
v___y_1437_ = v___x_1534_;
v___y_1438_ = v___y_1525_;
v___y_1439_ = v___y_1524_;
v___y_1440_ = v___y_1526_;
v___y_1441_ = v___f_1536_;
v___y_1442_ = v___y_1523_;
v___y_1443_ = v___y_1532_;
v___y_1444_ = v___y_1527_;
v___y_1445_ = v___f_1537_;
v___y_1446_ = v___x_1529_;
goto v___jp_1433_;
}
else
{
uint8_t v___x_1539_; 
v___x_1539_ = lean_nat_dec_eq(v___x_1430_, v___x_1431_);
lean_dec(v___x_1431_);
if (v___x_1539_ == 0)
{
v___y_1434_ = v___x_1530_;
v___y_1435_ = v___y_1522_;
v___y_1436_ = v___y_1528_;
v___y_1437_ = v___x_1534_;
v___y_1438_ = v___y_1525_;
v___y_1439_ = v___y_1524_;
v___y_1440_ = v___y_1526_;
v___y_1441_ = v___f_1536_;
v___y_1442_ = v___y_1523_;
v___y_1443_ = v___y_1532_;
v___y_1444_ = v___y_1527_;
v___y_1445_ = v___f_1537_;
v___y_1446_ = v___x_1529_;
goto v___jp_1433_;
}
else
{
lean_object* v___y_1540_; uint8_t v___y_1541_; 
lean_dec_ref(v___f_1537_);
lean_dec_ref(v___f_1536_);
lean_dec_ref(v___x_1530_);
lean_dec_ref(v_fType_1427_);
lean_del_object(v___x_1423_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_1523_);
v___y_1540_ = _res.v0;
v___y_1541_ = _res.v1;
}
if (v___y_1541_ == 0)
{
lean_object* v___y_1542_; uint8_t v___y_1543_; 
lean_dec(v___y_1540_);
lean_inc_ref(v___y_1527_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simp(v___y_1532_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_);
v___y_1542_ = _res.v0;
v___y_1543_ = _res.v1;
}
lean_dec_ref(v___y_1522_);
if (v___y_1543_ == 0)
{
lean_object* v___x_1544_; uint8_t v_tag_1545_; 
v___x_1544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1544_, 0, v___y_1542_);
v_tag_1545_ = 0;
struct lean_results_1 _res = {v___x_1544_, v_tag_1545_};
return _res;
}
else
{
uint8_t v_tag_1546_; 
v_tag_1546_ = 1;
struct lean_results_1 _res = {v___y_1542_, v_tag_1546_};
return _res;
}
}
else
{
uint8_t v_tag_1547_; 
lean_dec(v___y_1532_);
lean_dec_ref(v___y_1522_);
v_tag_1547_ = 1;
struct lean_results_1 _res = {v___y_1540_, v_tag_1547_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1548_; 
lean_dec_ref(v___x_1530_);
lean_dec_ref(v___y_1522_);
lean_dec(v___x_1431_);
lean_dec_ref(v_args_1428_);
lean_dec_ref(v_fType_1427_);
lean_del_object(v___x_1423_);
lean_dec(v_fvarId_1414_);
lean_dec_ref(v_k_1405_);
v_tag_1548_ = 1;
struct lean_results_1 _res = {v___y_1532_, v_tag_1548_};
return _res;
}
}
else
{
lean_object* v___y_1549_; uint8_t v___y_1550_; 
lean_dec(v___x_1431_);
lean_del_object(v___x_1423_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_specializePartialApp(v_val_1421_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_);
v___y_1549_ = _res.v0;
v___y_1550_ = _res.v1;
}
if (v___y_1550_ == 0)
{
lean_object* v_fvarId_1551_; lean_object* v___y_1552_; uint8_t v___y_1553_; 
v_fvarId_1551_ = lean_ctor_get(v___y_1549_, 0);
lean_inc(v_fvarId_1551_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(v_fvarId_1414_, v_fvarId_1551_, v___y_1523_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_);
v___y_1552_ = _res.v0;
v___y_1553_ = _res.v1;
}
if (v___y_1553_ == 0)
{
lean_object* v___y_1554_; uint8_t v___y_1555_; 
lean_dec(v___y_1552_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_1523_);
v___y_1554_ = _res.v0;
v___y_1555_ = _res.v1;
}
if (v___y_1555_ == 0)
{
lean_object* v___x_1556_; lean_object* v___y_1557_; uint8_t v___y_1558_; 
lean_dec(v___y_1554_);
v___x_1556_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1556_, 0, v___y_1549_);
lean_ctor_set(v___x_1556_, 1, v_k_1405_);
lean_inc_ref(v___y_1527_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simp(v___x_1556_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_);
v___y_1557_ = _res.v0;
v___y_1558_ = _res.v1;
}
lean_dec_ref(v___y_1522_);
if (v___y_1558_ == 0)
{
lean_object* v___x_1559_; uint8_t v_tag_1560_; 
v___x_1559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1559_, 0, v___y_1557_);
v_tag_1560_ = 0;
struct lean_results_1 _res = {v___x_1559_, v_tag_1560_};
return _res;
}
else
{
uint8_t v_tag_1561_; 
v_tag_1561_ = 1;
struct lean_results_1 _res = {v___y_1557_, v_tag_1561_};
return _res;
}
}
else
{
uint8_t v_tag_1562_; 
lean_dec(v___y_1549_);
lean_dec_ref(v___y_1522_);
lean_dec_ref(v_k_1405_);
v_tag_1562_ = 1;
struct lean_results_1 _res = {v___y_1554_, v_tag_1562_};
return _res;
}
}
else
{
uint8_t v_tag_1563_; 
lean_dec(v___y_1549_);
lean_dec_ref(v___y_1522_);
lean_dec_ref(v_k_1405_);
v_tag_1563_ = 1;
struct lean_results_1 _res = {v___y_1552_, v_tag_1563_};
return _res;
}
}
else
{
uint8_t v_tag_1564_; 
lean_dec_ref(v___y_1522_);
lean_dec(v_fvarId_1414_);
lean_dec_ref(v_k_1405_);
v_tag_1564_ = 1;
struct lean_results_1 _res = {v___y_1549_, v_tag_1564_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_1579_; uint8_t v_tag_1580_; 
lean_dec(v___y_1419_);
lean_del_object(v___x_1417_);
lean_dec(v_value_1415_);
lean_dec(v_fvarId_1414_);
lean_dec_ref(v_k_1405_);
v___x_1579_ = lean_box(0);
v_tag_1580_ = 0;
struct lean_results_1 _res = {v___x_1579_, v_tag_1580_};
return _res;
}
}
else
{
uint8_t v_tag_1581_; 
lean_del_object(v___x_1417_);
lean_dec(v_value_1415_);
lean_dec(v_fvarId_1414_);
lean_dec_ref(v_k_1405_);
v_tag_1581_ = 1;
struct lean_results_1 _res = {v___y_1419_, v_tag_1581_};
return _res;
}
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f___closed__0(void){
_start:
{
lean_object* v___x_1585_; 
v___x_1585_ = l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
return v___x_1585_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f(lean_object* v_cases_1586_, lean_object* v_a_1587_, lean_object* v_a_1588_, lean_object* v_a_1589_, lean_object* v_a_1590_, lean_object* v_a_1591_, lean_object* v_a_1592_, lean_object* v_a_1593_){
_start:
{
lean_object* v_typeName_1598_; lean_object* v_discr_1599_; uint8_t v___x_1600_; uint8_t v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v_subst_1604_; lean_object* v___x_1605_; 
v_typeName_1598_ = lean_ctor_get(v_cases_1586_, 0);
v_discr_1599_ = lean_ctor_get(v_cases_1586_, 2);
v___x_1600_ = 0;
v___x_1601_ = 0;
v___x_1602_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f___closed__0, &l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f___closed__0_once, _init_l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f___closed__0);
v___x_1603_ = lean_st_ref_get(v_a_1588_);
v_subst_1604_ = lean_ctor_get(v___x_1603_, 0);
lean_inc_ref(v_subst_1604_);
lean_dec(v___x_1603_);
lean_inc(v_discr_1599_);
v___x_1605_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_1604_, v_discr_1599_, v___x_1601_);
lean_dec_ref(v_subst_1604_);
if (!lean_is_scalar(v___x_1605_))
{
lean_object* v_fvarId_1606_; lean_object* v___y_1607_; uint8_t v___y_1608_; 
v_fvarId_1606_ = lean_ctor_get(v___x_1605_, 0);
lean_inc(v_fvarId_1606_);
lean_dec_ref_known(v___x_1605_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_findCtor_x3f___redArg(v_fvarId_1606_, v_a_1589_, v_a_1591_, v_a_1593_);
v___y_1607_ = _res.v0;
v___y_1608_ = _res.v1;
}
lean_dec(v_fvarId_1606_);
if (v___y_1608_ == 0)
{
if (lean_obj_tag(v___y_1607_) == 1)
{
lean_object* v_val_1609_; lean_object* v___x_1611_; uint8_t v_isShared_1612_; uint8_t v_isSharedCheck_1729_; 
v_val_1609_ = lean_ctor_get(v___y_1607_, 0);
v_isSharedCheck_1729_ = !lean_is_exclusive(v___y_1607_);
if (v_isSharedCheck_1729_ == 0)
{
v___x_1611_ = v___y_1607_;
v_isShared_1612_ = v_isSharedCheck_1729_;
goto v_resetjp_1610_;
}
else
{
lean_inc(v_val_1609_);
lean_dec(v___y_1607_);
v___x_1611_ = lean_box(0);
v_isShared_1612_ = v_isSharedCheck_1729_;
goto v_resetjp_1610_;
}
v_resetjp_1610_:
{
lean_object* v___x_1613_; lean_object* v_env_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; 
v___x_1613_ = lean_st_ref_get(v_a_1593_);
v_env_1614_ = lean_ctor_get(v___x_1613_, 0);
lean_inc_ref(v_env_1614_);
lean_dec(v___x_1613_);
v___x_1615_ = l_Lean_Compiler_LCNF_Simp_CtorInfo_getName(v_val_1609_);
v___x_1616_ = l_Lean_Environment_find_x3f(v_env_1614_, v___x_1615_, v___x_1601_);
lean_dec_ref(v_env_1614_);
if (lean_obj_tag(v___x_1616_) == 1)
{
lean_object* v_val_1617_; lean_object* v___x_1619_; uint8_t v_isShared_1620_; uint8_t v_isSharedCheck_1728_; 
v_val_1617_ = lean_ctor_get(v___x_1616_, 0);
v_isSharedCheck_1728_ = !lean_is_exclusive(v___x_1616_);
if (v_isSharedCheck_1728_ == 0)
{
v___x_1619_ = v___x_1616_;
v_isShared_1620_ = v_isSharedCheck_1728_;
goto v_resetjp_1618_;
}
else
{
lean_inc(v_val_1617_);
lean_dec(v___x_1616_);
v___x_1619_ = lean_box(0);
v_isShared_1620_ = v_isSharedCheck_1728_;
goto v_resetjp_1618_;
}
v_resetjp_1618_:
{
if (lean_obj_tag(v_val_1617_) == 6)
{
lean_object* v_val_1621_; lean_object* v___x_1623_; uint8_t v_isShared_1624_; uint8_t v_isSharedCheck_1727_; 
v_val_1621_ = lean_ctor_get(v_val_1617_, 0);
v_isSharedCheck_1727_ = !lean_is_exclusive(v_val_1617_);
if (v_isSharedCheck_1727_ == 0)
{
v___x_1623_ = v_val_1617_;
v_isShared_1624_ = v_isSharedCheck_1727_;
goto v_resetjp_1622_;
}
else
{
lean_inc(v_val_1621_);
lean_dec(v_val_1617_);
v___x_1623_ = lean_box(0);
v_isShared_1624_ = v_isSharedCheck_1727_;
goto v_resetjp_1622_;
}
v_resetjp_1622_:
{
lean_object* v_induct_1625_; uint8_t v___x_1626_; 
v_induct_1625_ = lean_ctor_get(v_val_1621_, 1);
lean_inc(v_induct_1625_);
lean_dec_ref(v_val_1621_);
v___x_1626_ = lean_name_eq(v_typeName_1598_, v_induct_1625_);
lean_dec(v_induct_1625_);
if (v___x_1626_ == 0)
{
lean_object* v___x_1627_; uint8_t v_tag_1628_; 
lean_del_object(v___x_1623_);
lean_del_object(v___x_1619_);
lean_dec(v___x_1615_);
lean_del_object(v___x_1611_);
lean_dec(v_val_1609_);
lean_dec_ref(v_cases_1586_);
v___x_1627_ = lean_box(0);
v_tag_1628_ = 0;
struct lean_results_1 _res = {v___x_1627_, v_tag_1628_};
return _res;
}
else
{
lean_object* v___x_1629_; lean_object* v_fst_1630_; lean_object* v_snd_1631_; lean_object* v___x_1633_; uint8_t v_isShared_1634_; uint8_t v_isSharedCheck_1726_; 
v___x_1629_ = l_Lean_Compiler_LCNF_Cases_extractAlt_x21(v___x_1600_, v_cases_1586_, v___x_1615_);
v_fst_1630_ = lean_ctor_get(v___x_1629_, 0);
v_snd_1631_ = lean_ctor_get(v___x_1629_, 1);
v_isSharedCheck_1726_ = !lean_is_exclusive(v___x_1629_);
if (v_isSharedCheck_1726_ == 0)
{
v___x_1633_ = v___x_1629_;
v_isShared_1634_ = v_isSharedCheck_1726_;
goto v_resetjp_1632_;
}
else
{
lean_inc(v_snd_1631_);
lean_inc(v_fst_1630_);
lean_dec(v___x_1629_);
v___x_1633_ = lean_box(0);
v_isShared_1634_ = v_isSharedCheck_1726_;
goto v_resetjp_1632_;
}
v_resetjp_1632_:
{
lean_object* v___x_1636_; 
if (v_isShared_1624_ == 0)
{
lean_ctor_set_tag(v___x_1623_, 4);
lean_ctor_set(v___x_1623_, 0, v_snd_1631_);
v___x_1636_ = v___x_1623_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1725_; 
v_reuseFailAlloc_1725_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1725_, 0, v_snd_1631_);
v___x_1636_ = v_reuseFailAlloc_1725_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
lean_object* v___y_1637_; uint8_t v___y_1638_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCode___redArg(v___x_1600_, v___x_1636_, v_a_1591_);
v___y_1637_ = _res.v0;
v___y_1638_ = _res.v1;
}
lean_dec_ref(v___x_1636_);
if (v___y_1638_ == 0)
{
lean_object* v___y_1639_; uint8_t v___y_1640_; 
lean_dec(v___y_1637_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v_a_1588_);
v___y_1639_ = _res.v0;
v___y_1640_ = _res.v1;
}
if (v___y_1640_ == 0)
{
lean_dec(v___y_1639_);
if (lean_obj_tag(v_fst_1630_) == 0)
{
if (lean_obj_tag(v_val_1609_) == 0)
{
lean_object* v_params_1641_; lean_object* v_code_1642_; lean_object* v_val_1643_; lean_object* v_args_1644_; lean_object* v_lower_1646_; lean_object* v_upper_1647_; lean_object* v_numParams_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; uint8_t v___x_1667_; 
lean_del_object(v___x_1633_);
lean_del_object(v___x_1611_);
v_params_1641_ = lean_ctor_get(v_fst_1630_, 1);
lean_inc_ref(v_params_1641_);
v_code_1642_ = lean_ctor_get(v_fst_1630_, 2);
lean_inc_ref(v_code_1642_);
lean_dec_ref_known(v_fst_1630_, 3);
v_val_1643_ = lean_ctor_get(v_val_1609_, 0);
lean_inc_ref(v_val_1643_);
v_args_1644_ = lean_ctor_get(v_val_1609_, 1);
lean_inc_ref(v_args_1644_);
lean_dec_ref_known(v_val_1609_, 2);
v_numParams_1664_ = lean_ctor_get(v_val_1643_, 3);
lean_inc(v_numParams_1664_);
lean_dec_ref(v_val_1643_);
v___x_1665_ = lean_unsigned_to_nat(0u);
v___x_1666_ = lean_array_get_size(v_args_1644_);
v___x_1667_ = lean_nat_dec_le(v_numParams_1664_, v___x_1665_);
if (v___x_1667_ == 0)
{
v_lower_1646_ = v_numParams_1664_;
v_upper_1647_ = v___x_1666_;
goto v___jp_1645_;
}
else
{
lean_dec(v_numParams_1664_);
v_lower_1646_ = v___x_1665_;
v_upper_1647_ = v___x_1666_;
goto v___jp_1645_;
}
v___jp_1645_:
{
lean_object* v___x_1648_; size_t v_sz_1649_; size_t v___x_1650_; lean_object* v___y_1651_; uint8_t v___y_1652_; 
v___x_1648_ = l_Array_toSubarray___redArg(v_args_1644_, v_lower_1646_, v_upper_1647_);
v_sz_1649_ = lean_array_size(v_params_1641_);
v___x_1650_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15___redArg(v_params_1641_, v_sz_1649_, v___x_1650_, v___x_1648_, v_a_1588_);
v___y_1651_ = _res.v0;
v___y_1652_ = _res.v1;
}
if (v___y_1652_ == 0)
{
lean_object* v___y_1653_; uint8_t v___y_1654_; 
lean_dec(v___y_1651_);
lean_inc_ref(v_a_1592_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simp(v_code_1642_, v_a_1587_, v_a_1588_, v_a_1589_, v_a_1590_, v_a_1591_, v_a_1592_, v_a_1593_);
v___y_1653_ = _res.v0;
v___y_1654_ = _res.v1;
}
if (v___y_1654_ == 0)
{
lean_object* v___y_1655_; uint8_t v___y_1656_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v___x_1600_, v_params_1641_, v_a_1591_);
v___y_1655_ = _res.v0;
v___y_1656_ = _res.v1;
}
lean_dec_ref(v_params_1641_);
if (v___y_1656_ == 0)
{
lean_object* v___x_1658_; 
lean_dec(v___y_1655_);
if (v_isShared_1620_ == 0)
{
lean_ctor_set(v___x_1619_, 0, v___y_1653_);
v___x_1658_ = v___x_1619_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1660_; 
v_reuseFailAlloc_1660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1660_, 0, v___y_1653_);
v___x_1658_ = v_reuseFailAlloc_1660_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
uint8_t v_tag_1659_; 
v_tag_1659_ = 0;
struct lean_results_1 _res = {v___x_1658_, v_tag_1659_};
return _res;
}
}
else
{
uint8_t v_tag_1661_; 
lean_dec(v___y_1653_);
lean_del_object(v___x_1619_);
v_tag_1661_ = 1;
struct lean_results_1 _res = {v___y_1655_, v_tag_1661_};
return _res;
}
}
else
{
uint8_t v_tag_1662_; 
lean_dec_ref(v_params_1641_);
lean_del_object(v___x_1619_);
v_tag_1662_ = 1;
struct lean_results_1 _res = {v___y_1653_, v_tag_1662_};
return _res;
}
}
else
{
uint8_t v_tag_1663_; 
lean_dec_ref(v_code_1642_);
lean_dec_ref(v_params_1641_);
lean_del_object(v___x_1619_);
v_tag_1663_ = 1;
struct lean_results_1 _res = {v___y_1651_, v_tag_1663_};
return _res;
}
}
}
else
{
lean_object* v_params_1668_; lean_object* v_code_1669_; lean_object* v_n_1670_; lean_object* v___x_1672_; uint8_t v_isShared_1673_; uint8_t v_isSharedCheck_1714_; 
v_params_1668_ = lean_ctor_get(v_fst_1630_, 1);
lean_inc_ref(v_params_1668_);
v_code_1669_ = lean_ctor_get(v_fst_1630_, 2);
lean_inc_ref(v_code_1669_);
lean_dec_ref_known(v_fst_1630_, 3);
v_n_1670_ = lean_ctor_get(v_val_1609_, 0);
v_isSharedCheck_1714_ = !lean_is_exclusive(v_val_1609_);
if (v_isSharedCheck_1714_ == 0)
{
v___x_1672_ = v_val_1609_;
v_isShared_1673_ = v_isSharedCheck_1714_;
goto v_resetjp_1671_;
}
else
{
lean_inc(v_n_1670_);
lean_dec(v_val_1609_);
v___x_1672_ = lean_box(0);
v_isShared_1673_ = v_isSharedCheck_1714_;
goto v_resetjp_1671_;
}
v_resetjp_1671_:
{
lean_object* v_zero_1674_; uint8_t v_isZero_1675_; 
v_zero_1674_ = lean_unsigned_to_nat(0u);
v_isZero_1675_ = lean_nat_dec_eq(v_n_1670_, v_zero_1674_);
if (v_isZero_1675_ == 1)
{
lean_object* v___y_1676_; uint8_t v___y_1677_; 
lean_del_object(v___x_1672_);
lean_dec(v_n_1670_);
lean_dec_ref(v_params_1668_);
lean_del_object(v___x_1633_);
lean_del_object(v___x_1611_);
lean_inc_ref(v_a_1592_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simp(v_code_1669_, v_a_1587_, v_a_1588_, v_a_1589_, v_a_1590_, v_a_1591_, v_a_1592_, v_a_1593_);
v___y_1676_ = _res.v0;
v___y_1677_ = _res.v1;
}
if (v___y_1677_ == 0)
{
lean_object* v___x_1679_; 
if (v_isShared_1620_ == 0)
{
lean_ctor_set(v___x_1619_, 0, v___y_1676_);
v___x_1679_ = v___x_1619_;
goto v_reusejp_1678_;
}
else
{
lean_object* v_reuseFailAlloc_1681_; 
v_reuseFailAlloc_1681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1681_, 0, v___y_1676_);
v___x_1679_ = v_reuseFailAlloc_1681_;
goto v_reusejp_1678_;
}
v_reusejp_1678_:
{
uint8_t v_tag_1680_; 
v_tag_1680_ = 0;
struct lean_results_1 _res = {v___x_1679_, v_tag_1680_};
return _res;
}
}
else
{
uint8_t v_tag_1682_; 
lean_del_object(v___x_1619_);
v_tag_1682_ = 1;
struct lean_results_1 _res = {v___y_1676_, v_tag_1682_};
return _res;
}
}
else
{
lean_object* v_one_1683_; lean_object* v_n_1684_; lean_object* v___x_1686_; 
v_one_1683_ = lean_unsigned_to_nat(1u);
v_n_1684_ = lean_nat_sub(v_n_1670_, v_one_1683_);
lean_dec(v_n_1670_);
if (v_isShared_1673_ == 0)
{
lean_ctor_set_tag(v___x_1672_, 0);
lean_ctor_set(v___x_1672_, 0, v_n_1684_);
v___x_1686_ = v___x_1672_;
goto v_reusejp_1685_;
}
else
{
lean_object* v_reuseFailAlloc_1713_; 
v_reuseFailAlloc_1713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1713_, 0, v_n_1684_);
v___x_1686_ = v_reuseFailAlloc_1713_;
goto v_reusejp_1685_;
}
v_reusejp_1685_:
{
lean_object* v___x_1688_; 
if (v_isShared_1612_ == 0)
{
lean_ctor_set_tag(v___x_1611_, 0);
lean_ctor_set(v___x_1611_, 0, v___x_1686_);
v___x_1688_ = v___x_1611_;
goto v_reusejp_1687_;
}
else
{
lean_object* v_reuseFailAlloc_1712_; 
v_reuseFailAlloc_1712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1712_, 0, v___x_1686_);
v___x_1688_ = v_reuseFailAlloc_1712_;
goto v_reusejp_1687_;
}
v_reusejp_1687_:
{
lean_object* v___x_1689_; lean_object* v___y_1690_; uint8_t v___y_1691_; 
v___x_1689_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_1600_, v___x_1688_, v___x_1689_, v_a_1590_, v_a_1591_, v_a_1592_, v_a_1593_);
v___y_1690_ = _res.v0;
v___y_1691_ = _res.v1;
}
if (v___y_1691_ == 0)
{
lean_object* v___x_1692_; lean_object* v_fvarId_1693_; lean_object* v_fvarId_1694_; lean_object* v___y_1695_; uint8_t v___y_1696_; 
v___x_1692_ = lean_array_get_borrowed(v___x_1602_, v_params_1668_, v_zero_1674_);
v_fvarId_1693_ = lean_ctor_get(v___x_1692_, 0);
v_fvarId_1694_ = lean_ctor_get(v___y_1690_, 0);
lean_inc(v_fvarId_1694_);
lean_inc(v_fvarId_1693_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(v_fvarId_1693_, v_fvarId_1694_, v_a_1588_, v_a_1590_, v_a_1591_, v_a_1592_, v_a_1593_);
v___y_1695_ = _res.v0;
v___y_1696_ = _res.v1;
}
if (v___y_1696_ == 0)
{
lean_object* v___y_1697_; uint8_t v___y_1698_; 
lean_dec(v___y_1695_);
lean_inc_ref(v_a_1592_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simp(v_code_1669_, v_a_1587_, v_a_1588_, v_a_1589_, v_a_1590_, v_a_1591_, v_a_1592_, v_a_1593_);
v___y_1697_ = _res.v0;
v___y_1698_ = _res.v1;
}
if (v___y_1698_ == 0)
{
lean_object* v___y_1699_; uint8_t v___y_1700_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v___x_1600_, v_params_1668_, v_a_1591_);
v___y_1699_ = _res.v0;
v___y_1700_ = _res.v1;
}
lean_dec_ref(v_params_1668_);
if (v___y_1700_ == 0)
{
lean_object* v___x_1702_; 
lean_dec(v___y_1699_);
if (v_isShared_1634_ == 0)
{
lean_ctor_set(v___x_1633_, 1, v___y_1697_);
lean_ctor_set(v___x_1633_, 0, v___y_1690_);
v___x_1702_ = v___x_1633_;
goto v_reusejp_1701_;
}
else
{
lean_object* v_reuseFailAlloc_1707_; 
v_reuseFailAlloc_1707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1707_, 0, v___y_1690_);
lean_ctor_set(v_reuseFailAlloc_1707_, 1, v___y_1697_);
v___x_1702_ = v_reuseFailAlloc_1707_;
goto v_reusejp_1701_;
}
v_reusejp_1701_:
{
lean_object* v___x_1704_; 
if (v_isShared_1620_ == 0)
{
lean_ctor_set(v___x_1619_, 0, v___x_1702_);
v___x_1704_ = v___x_1619_;
goto v_reusejp_1703_;
}
else
{
lean_object* v_reuseFailAlloc_1706_; 
v_reuseFailAlloc_1706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1706_, 0, v___x_1702_);
v___x_1704_ = v_reuseFailAlloc_1706_;
goto v_reusejp_1703_;
}
v_reusejp_1703_:
{
uint8_t v_tag_1705_; 
v_tag_1705_ = 0;
struct lean_results_1 _res = {v___x_1704_, v_tag_1705_};
return _res;
}
}
}
else
{
uint8_t v_tag_1708_; 
lean_dec(v___y_1697_);
lean_dec(v___y_1690_);
lean_del_object(v___x_1633_);
lean_del_object(v___x_1619_);
v_tag_1708_ = 1;
struct lean_results_1 _res = {v___y_1699_, v_tag_1708_};
return _res;
}
}
else
{
uint8_t v_tag_1709_; 
lean_dec(v___y_1690_);
lean_dec_ref(v_params_1668_);
lean_del_object(v___x_1633_);
lean_del_object(v___x_1619_);
v_tag_1709_ = 1;
struct lean_results_1 _res = {v___y_1697_, v_tag_1709_};
return _res;
}
}
else
{
uint8_t v_tag_1710_; 
lean_dec(v___y_1690_);
lean_dec_ref(v_code_1669_);
lean_dec_ref(v_params_1668_);
lean_del_object(v___x_1633_);
lean_del_object(v___x_1619_);
v_tag_1710_ = 1;
struct lean_results_1 _res = {v___y_1695_, v_tag_1710_};
return _res;
}
}
else
{
uint8_t v_tag_1711_; 
lean_dec_ref(v_code_1669_);
lean_dec_ref(v_params_1668_);
lean_del_object(v___x_1633_);
lean_del_object(v___x_1619_);
v_tag_1711_ = 1;
struct lean_results_1 _res = {v___y_1690_, v_tag_1711_};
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
lean_object* v_code_1715_; lean_object* v___y_1716_; uint8_t v___y_1717_; 
lean_del_object(v___x_1633_);
lean_del_object(v___x_1611_);
lean_dec(v_val_1609_);
v_code_1715_ = lean_ctor_get(v_fst_1630_, 0);
lean_inc_ref(v_code_1715_);
lean_dec_ref_known(v_fst_1630_, 1);
lean_inc_ref(v_a_1592_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simp(v_code_1715_, v_a_1587_, v_a_1588_, v_a_1589_, v_a_1590_, v_a_1591_, v_a_1592_, v_a_1593_);
v___y_1716_ = _res.v0;
v___y_1717_ = _res.v1;
}
if (v___y_1717_ == 0)
{
lean_object* v___x_1719_; 
if (v_isShared_1620_ == 0)
{
lean_ctor_set(v___x_1619_, 0, v___y_1716_);
v___x_1719_ = v___x_1619_;
goto v_reusejp_1718_;
}
else
{
lean_object* v_reuseFailAlloc_1721_; 
v_reuseFailAlloc_1721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1721_, 0, v___y_1716_);
v___x_1719_ = v_reuseFailAlloc_1721_;
goto v_reusejp_1718_;
}
v_reusejp_1718_:
{
uint8_t v_tag_1720_; 
v_tag_1720_ = 0;
struct lean_results_1 _res = {v___x_1719_, v_tag_1720_};
return _res;
}
}
else
{
uint8_t v_tag_1722_; 
lean_del_object(v___x_1619_);
v_tag_1722_ = 1;
struct lean_results_1 _res = {v___y_1716_, v_tag_1722_};
return _res;
}
}
}
else
{
uint8_t v_tag_1723_; 
lean_del_object(v___x_1633_);
lean_dec(v_fst_1630_);
lean_del_object(v___x_1619_);
lean_del_object(v___x_1611_);
lean_dec(v_val_1609_);
v_tag_1723_ = 1;
struct lean_results_1 _res = {v___y_1639_, v_tag_1723_};
return _res;
}
}
else
{
uint8_t v_tag_1724_; 
lean_del_object(v___x_1633_);
lean_dec(v_fst_1630_);
lean_del_object(v___x_1619_);
lean_del_object(v___x_1611_);
lean_dec(v_val_1609_);
v_tag_1724_ = 1;
struct lean_results_1 _res = {v___y_1637_, v_tag_1724_};
return _res;
}
}
}
}
}
}
else
{
lean_del_object(v___x_1619_);
lean_dec(v_val_1617_);
lean_dec(v___x_1615_);
lean_del_object(v___x_1611_);
lean_dec(v_val_1609_);
lean_dec_ref(v_cases_1586_);
goto v___jp_1595_;
}
}
}
else
{
lean_dec(v___x_1616_);
lean_dec(v___x_1615_);
lean_del_object(v___x_1611_);
lean_dec(v_val_1609_);
lean_dec_ref(v_cases_1586_);
goto v___jp_1595_;
}
}
}
else
{
lean_object* v___x_1730_; uint8_t v_tag_1731_; 
lean_dec(v___y_1607_);
lean_dec_ref(v_cases_1586_);
v___x_1730_ = lean_box(0);
v_tag_1731_ = 0;
struct lean_results_1 _res = {v___x_1730_, v_tag_1731_};
return _res;
}
}
else
{
uint8_t v_tag_1732_; 
lean_dec_ref(v_cases_1586_);
v_tag_1732_ = 1;
struct lean_results_1 _res = {v___y_1607_, v_tag_1732_};
return _res;
}
}
else
{
lean_object* v___y_1733_; uint8_t v___y_1734_; 
lean_dec_ref(v_cases_1586_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkReturnErased(v___x_1600_, v_a_1590_, v_a_1591_, v_a_1592_, v_a_1593_);
v___y_1733_ = _res.v0;
v___y_1734_ = _res.v1;
}
if (v___y_1734_ == 0)
{
lean_object* v___x_1735_; uint8_t v_tag_1736_; 
v___x_1735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1735_, 0, v___y_1733_);
v_tag_1736_ = 0;
struct lean_results_1 _res = {v___x_1735_, v_tag_1736_};
return _res;
}
else
{
uint8_t v_tag_1737_; 
v_tag_1737_ = 1;
struct lean_results_1 _res = {v___y_1733_, v_tag_1737_};
return _res;
}
}
v___jp_1595_:
{
lean_object* v___x_1596_; uint8_t v_tag_1597_; 
v___x_1596_ = lean_box(0);
v_tag_1597_ = 0;
struct lean_results_1 _res = {v___x_1596_, v_tag_1597_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Simp_simp_spec__8(lean_object* v_fvarId_1738_, lean_object* v_i_1739_, lean_object* v_as_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_){
_start:
{
lean_object* v___x_1749_; uint8_t v___x_1750_; 
v___x_1749_ = lean_array_get_size(v_as_1740_);
v___x_1750_ = lean_nat_dec_lt(v_i_1739_, v___x_1749_);
if (v___x_1750_ == 0)
{
uint8_t v_tag_1751_; 
lean_dec(v_i_1739_);
lean_dec(v_fvarId_1738_);
v_tag_1751_ = 0;
struct lean_results_1 _res = {v_as_1740_, v_tag_1751_};
return _res;
}
else
{
lean_object* v_a_1752_; lean_object* v_a_1754_; 
v_a_1752_ = lean_array_fget_borrowed(v_as_1740_, v_i_1739_);
if (lean_obj_tag(v_a_1752_) == 0)
{
lean_object* v_ctorName_1767_; lean_object* v_params_1768_; lean_object* v_code_1769_; uint8_t v___x_1778_; uint8_t v_a_1780_; lean_object* v___x_1792_; lean_object* v___x_1793_; uint8_t v___x_1794_; 
v_ctorName_1767_ = lean_ctor_get(v_a_1752_, 0);
v_params_1768_ = lean_ctor_get(v_a_1752_, 1);
v_code_1769_ = lean_ctor_get(v_a_1752_, 2);
v___x_1778_ = 0;
v___x_1792_ = lean_unsigned_to_nat(0u);
v___x_1793_ = lean_array_get_size(v_params_1768_);
v___x_1794_ = lean_nat_dec_lt(v___x_1792_, v___x_1793_);
if (v___x_1794_ == 0)
{
v_a_1780_ = v___x_1794_;
goto v___jp_1779_;
}
else
{
if (v___x_1794_ == 0)
{
v_a_1780_ = v___x_1794_;
goto v___jp_1779_;
}
else
{
size_t v___x_1795_; size_t v___x_1796_; lean_object* v___y_1797_; uint8_t v___y_1798_; 
v___x_1795_ = ((size_t)0ULL);
v___x_1796_ = lean_usize_of_nat(v___x_1793_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7___redArg(v_params_1768_, v___x_1795_, v___x_1796_, v___y_1747_);
v___y_1797_ = _res.v0;
v___y_1798_ = _res.v1;
}
if (v___y_1798_ == 0)
{
uint8_t v___x_1799_; 
v___x_1799_ = lean_unbox(v___y_1797_);
lean_dec(v___y_1797_);
v_a_1780_ = v___x_1799_;
goto v___jp_1779_;
}
else
{
uint8_t v_tag_1800_; 
lean_dec_ref(v_as_1740_);
lean_dec(v_i_1739_);
lean_dec(v_fvarId_1738_);
v_tag_1800_ = 1;
struct lean_results_1 _res = {v___y_1797_, v_tag_1800_};
return _res;
}
}
}
v___jp_1770_:
{
lean_object* v___y_1771_; uint8_t v___y_1772_; 
lean_inc_ref(v_params_1768_);
lean_inc(v_ctorName_1767_);
lean_inc(v_fvarId_1738_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_DiscrM_0__Lean_Compiler_LCNF_Simp_withDiscrCtorImp_updateCtx(v_fvarId_1738_, v_ctorName_1767_, v_params_1768_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_);
v___y_1771_ = _res.v0;
v___y_1772_ = _res.v1;
}
if (v___y_1772_ == 0)
{
lean_object* v___y_1773_; uint8_t v___y_1774_; 
lean_inc_ref(v___y_1746_);
lean_inc_ref(v_code_1769_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simp(v_code_1769_, v___y_1741_, v___y_1742_, v___y_1771_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_);
v___y_1773_ = _res.v0;
v___y_1774_ = _res.v1;
}
lean_dec(v___y_1771_);
if (v___y_1774_ == 0)
{
lean_object* v___x_1775_; 
lean_inc_ref(v_a_1752_);
v___x_1775_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_1752_, v___y_1773_);
v_a_1754_ = v___x_1775_;
goto v___jp_1753_;
}
else
{
uint8_t v_tag_1776_; 
lean_dec_ref(v_as_1740_);
lean_dec(v_i_1739_);
lean_dec(v_fvarId_1738_);
v_tag_1776_ = 1;
struct lean_results_1 _res = {v___y_1773_, v_tag_1776_};
return _res;
}
}
else
{
uint8_t v_tag_1777_; 
lean_dec_ref(v_as_1740_);
lean_dec(v_i_1739_);
lean_dec(v_fvarId_1738_);
v_tag_1777_ = 1;
struct lean_results_1 _res = {v___y_1771_, v_tag_1777_};
return _res;
}
}
v___jp_1779_:
{
if (lean_ptr_tag(v_code_1769_) == 6)
{
goto v___jp_1770_;
}
else
{
if (v_a_1780_ == 0)
{
goto v___jp_1770_;
}
else
{
lean_object* v___y_1781_; uint8_t v___y_1782_; 
lean_inc_ref(v_code_1769_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_inferType(v___x_1778_, v_code_1769_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_);
v___y_1781_ = _res.v0;
v___y_1782_ = _res.v1;
}
if (v___y_1782_ == 0)
{
lean_object* v___y_1783_; uint8_t v___y_1784_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCode___redArg(v___x_1778_, v_code_1769_, v___y_1745_);
v___y_1783_ = _res.v0;
v___y_1784_ = _res.v1;
}
if (v___y_1784_ == 0)
{
lean_object* v___y_1785_; uint8_t v___y_1786_; 
lean_dec(v___y_1783_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_1742_);
v___y_1785_ = _res.v0;
v___y_1786_ = _res.v1;
}
if (v___y_1786_ == 0)
{
lean_object* v___x_1787_; lean_object* v___x_1788_; 
lean_dec(v___y_1785_);
v___x_1787_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_1787_, 0, v___y_1781_);
lean_inc_ref(v_a_1752_);
v___x_1788_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_1752_, v___x_1787_);
v_a_1754_ = v___x_1788_;
goto v___jp_1753_;
}
else
{
uint8_t v_tag_1789_; 
lean_dec(v___y_1781_);
lean_dec_ref(v_as_1740_);
lean_dec(v_i_1739_);
lean_dec(v_fvarId_1738_);
v_tag_1789_ = 1;
struct lean_results_1 _res = {v___y_1785_, v_tag_1789_};
return _res;
}
}
else
{
uint8_t v_tag_1790_; 
lean_dec(v___y_1781_);
lean_dec_ref(v_as_1740_);
lean_dec(v_i_1739_);
lean_dec(v_fvarId_1738_);
v_tag_1790_ = 1;
struct lean_results_1 _res = {v___y_1783_, v_tag_1790_};
return _res;
}
}
else
{
uint8_t v_tag_1791_; 
lean_dec_ref(v_as_1740_);
lean_dec(v_i_1739_);
lean_dec(v_fvarId_1738_);
v_tag_1791_ = 1;
struct lean_results_1 _res = {v___y_1781_, v_tag_1791_};
return _res;
}
}
}
}
}
else
{
lean_object* v_code_1801_; lean_object* v___y_1802_; uint8_t v___y_1803_; 
v_code_1801_ = lean_ctor_get(v_a_1752_, 0);
lean_inc_ref(v___y_1746_);
lean_inc_ref(v_code_1801_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simp(v_code_1801_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_);
v___y_1802_ = _res.v0;
v___y_1803_ = _res.v1;
}
if (v___y_1803_ == 0)
{
lean_object* v___x_1804_; 
lean_inc_ref(v_a_1752_);
v___x_1804_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_1752_, v___y_1802_);
v_a_1754_ = v___x_1804_;
goto v___jp_1753_;
}
else
{
uint8_t v_tag_1805_; 
lean_dec_ref(v_as_1740_);
lean_dec(v_i_1739_);
lean_dec(v_fvarId_1738_);
v_tag_1805_ = 1;
struct lean_results_1 _res = {v___y_1802_, v_tag_1805_};
return _res;
}
}
v___jp_1753_:
{
size_t v___x_1755_; size_t v___x_1756_; uint8_t v___x_1757_; 
v___x_1755_ = lean_ptr_addr(v_a_1752_);
v___x_1756_ = lean_ptr_addr(v_a_1754_);
v___x_1757_ = lean_usize_dec_eq(v___x_1755_, v___x_1756_);
if (v___x_1757_ == 0)
{
lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; 
v___x_1758_ = lean_unsigned_to_nat(1u);
v___x_1759_ = lean_nat_add(v_i_1739_, v___x_1758_);
v___x_1760_ = lean_array_fset(v_as_1740_, v_i_1739_, v_a_1754_);
lean_dec(v_i_1739_);
v_i_1739_ = v___x_1759_;
v_as_1740_ = v___x_1760_;
goto _start;
}
else
{
lean_object* v___x_1763_; lean_object* v___x_1764_; 
lean_dec_ref(v_a_1754_);
v___x_1763_ = lean_unsigned_to_nat(1u);
v___x_1764_ = lean_nat_add(v_i_1739_, v___x_1763_);
lean_dec(v_i_1739_);
v_i_1739_ = v___x_1764_;
goto _start;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simp(lean_object* v_code_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_, lean_object* v_a_1810_, lean_object* v_a_1811_, lean_object* v_a_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_){
_start:
{
lean_object* v___y_1817_; lean_object* v___y_1818_; lean_object* v___y_1881_; uint8_t v___y_1882_; lean_object* v_decl_1883_; lean_object* v___y_1884_; lean_object* v___y_1885_; lean_object* v___y_1886_; lean_object* v___y_1887_; lean_object* v___y_1888_; lean_object* v___y_1889_; lean_object* v___y_1890_; lean_object* v___y_1906_; uint8_t v___y_1907_; lean_object* v_decl_1908_; lean_object* v___y_1909_; lean_object* v___y_1910_; lean_object* v___y_1911_; lean_object* v___y_1912_; lean_object* v___y_1913_; lean_object* v___y_1914_; lean_object* v___y_1915_; lean_object* v_decl_1920_; lean_object* v_k_1921_; lean_object* v___y_1922_; lean_object* v___y_1923_; lean_object* v___y_1924_; lean_object* v___y_1925_; lean_object* v___y_1926_; lean_object* v___y_1927_; lean_object* v___y_1928_; lean_object* v___y_1962_; lean_object* v___y_1963_; lean_object* v___y_1964_; lean_object* v___y_1965_; lean_object* v___y_1966_; lean_object* v___y_1967_; lean_object* v___y_1968_; lean_object* v___y_1969_; lean_object* v___y_1970_; lean_object* v___y_1971_; lean_object* v___y_2053_; uint8_t v___y_2054_; lean_object* v___y_2055_; lean_object* v_decl_2056_; lean_object* v_fvarId_2057_; lean_object* v_type_2058_; lean_object* v_value_2059_; lean_object* v___y_2060_; lean_object* v___y_2061_; lean_object* v___y_2062_; lean_object* v___y_2063_; lean_object* v___y_2064_; lean_object* v___y_2065_; lean_object* v___y_2066_; lean_object* v___y_2095_; lean_object* v___y_2096_; uint8_t v___y_2097_; lean_object* v___y_2098_; lean_object* v___y_2099_; lean_object* v___y_2100_; lean_object* v___y_2101_; lean_object* v___y_2102_; lean_object* v___y_2103_; lean_object* v___y_2104_; lean_object* v___y_2105_; lean_object* v___y_2123_; lean_object* v___y_2124_; lean_object* v___y_2125_; lean_object* v___y_2126_; lean_object* v___y_2137_; lean_object* v___y_2138_; lean_object* v___y_2145_; lean_object* v___y_2146_; lean_object* v___y_2147_; lean_object* v___y_2148_; lean_object* v___y_2149_; lean_object* v___y_2150_; lean_object* v___y_2151_; lean_object* v___y_2152_; lean_object* v___y_2153_; lean_object* v___y_2162_; lean_object* v___y_2163_; lean_object* v___y_2164_; lean_object* v___y_2165_; lean_object* v___y_2170_; lean_object* v___y_2171_; lean_object* v___y_2172_; lean_object* v___y_2173_; lean_object* v___y_2174_; lean_object* v___y_2175_; lean_object* v___y_2176_; lean_object* v___y_2177_; lean_object* v___y_2178_; lean_object* v___y_2179_; lean_object* v___y_2180_; lean_object* v___y_2181_; lean_object* v___y_2182_; lean_object* v___y_2200_; lean_object* v___y_2201_; lean_object* v___y_2207_; lean_object* v___y_2208_; lean_object* v___y_2209_; lean_object* v___y_2210_; lean_object* v___y_2211_; lean_object* v___y_2212_; lean_object* v___y_2221_; lean_object* v___y_2222_; lean_object* v___y_2223_; lean_object* v___y_2224_; lean_object* v___y_2225_; lean_object* v___y_2226_; lean_object* v___y_2227_; lean_object* v_toCold_2358_; lean_object* v_currRecDepth_2359_; lean_object* v_ref_2360_; uint16_t v_optionFlags_2361_; uint8_t v_suppressElabErrors_2362_; uint8_t v_checkDeprecated_2363_; uint8_t v_isRecordingDeps_2364_; lean_object* v_maxRecDepth_2382_; lean_object* v___x_2383_; uint8_t v___x_2384_; 
v_toCold_2358_ = lean_ctor_get(v_a_1813_, 0);
v_currRecDepth_2359_ = lean_ctor_get(v_a_1813_, 1);
v_ref_2360_ = lean_ctor_get(v_a_1813_, 2);
v_optionFlags_2361_ = lean_ctor_get_uint16(v_a_1813_, sizeof(void*)*3);
v_suppressElabErrors_2362_ = lean_ctor_get_uint8(v_a_1813_, sizeof(void*)*3 + 2);
v_checkDeprecated_2363_ = lean_ctor_get_uint8(v_a_1813_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2364_ = lean_ctor_get_uint8(v_a_1813_, sizeof(void*)*3 + 4);
v_maxRecDepth_2382_ = lean_ctor_get(v_toCold_2358_, 3);
v___x_2383_ = lean_unsigned_to_nat(0u);
v___x_2384_ = lean_nat_dec_eq(v_maxRecDepth_2382_, v___x_2383_);
if (v___x_2384_ == 0)
{
uint8_t v___x_2385_; 
v___x_2385_ = lean_nat_dec_eq(v_currRecDepth_2359_, v_maxRecDepth_2382_);
if (v___x_2385_ == 0)
{
lean_inc(v_ref_2360_);
lean_inc(v_currRecDepth_2359_);
lean_inc_ref(v_toCold_2358_);
lean_dec_ref(v_a_1813_);
goto v___jp_2365_;
}
else
{
lean_object* v___y_2386_; uint8_t v___y_2387_; 
lean_dec_ref(v_code_1807_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth(lean_box(0), v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_, v_a_1812_, v_a_1813_, v_a_1814_);
v___y_2386_ = _res.v0;
v___y_2387_ = _res.v1;
}
lean_dec_ref(v_a_1813_);
struct lean_results_1 _res = {v___y_2386_, v___y_2387_};
return _res;
}
}
else
{
lean_inc(v_ref_2360_);
lean_inc(v_currRecDepth_2359_);
lean_inc_ref(v_toCold_2358_);
lean_dec_ref(v_a_1813_);
goto v___jp_2365_;
}
v___jp_1816_:
{
switch(lean_ptr_tag(v_code_1807_))
{
case 1:
{
lean_object* v_decl_1819_; lean_object* v_k_1820_; size_t v___x_1821_; size_t v___x_1822_; uint8_t v___x_1823_; 
v_decl_1819_ = lean_ctor_get(v_code_1807_, 0);
v_k_1820_ = lean_ctor_get(v_code_1807_, 1);
v___x_1821_ = lean_ptr_addr(v_k_1820_);
v___x_1822_ = lean_ptr_addr(v___y_1818_);
v___x_1823_ = lean_usize_dec_eq(v___x_1821_, v___x_1822_);
if (v___x_1823_ == 0)
{
lean_object* v___x_1825_; uint8_t v_isShared_1826_; uint8_t v_isSharedCheck_1831_; 
v_isSharedCheck_1831_ = !lean_is_exclusive(v_code_1807_);
if (v_isSharedCheck_1831_ == 0)
{
lean_object* v_unused_1832_; lean_object* v_unused_1833_; 
v_unused_1832_ = lean_ctor_get(v_code_1807_, 1);
lean_dec(v_unused_1832_);
v_unused_1833_ = lean_ctor_get(v_code_1807_, 0);
lean_dec(v_unused_1833_);
v___x_1825_ = v_code_1807_;
v_isShared_1826_ = v_isSharedCheck_1831_;
goto v_resetjp_1824_;
}
else
{
lean_dec(v_code_1807_);
v___x_1825_ = lean_box(0);
v_isShared_1826_ = v_isSharedCheck_1831_;
goto v_resetjp_1824_;
}
v_resetjp_1824_:
{
lean_object* v___x_1828_; 
if (v_isShared_1826_ == 0)
{
lean_ctor_set(v___x_1825_, 1, v___y_1818_);
lean_ctor_set(v___x_1825_, 0, v___y_1817_);
v___x_1828_ = v___x_1825_;
goto v_reusejp_1827_;
}
else
{
lean_object* v_reuseFailAlloc_1830_; 
v_reuseFailAlloc_1830_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1830_, 0, v___y_1817_);
lean_ctor_set(v_reuseFailAlloc_1830_, 1, v___y_1818_);
v___x_1828_ = v_reuseFailAlloc_1830_;
goto v_reusejp_1827_;
}
v_reusejp_1827_:
{
uint8_t v_tag_1829_; 
v_tag_1829_ = 0;
struct lean_results_1 _res = {v___x_1828_, v_tag_1829_};
return _res;
}
}
}
else
{
size_t v___x_1834_; size_t v___x_1835_; uint8_t v___x_1836_; 
v___x_1834_ = lean_ptr_addr(v_decl_1819_);
v___x_1835_ = lean_ptr_addr(v___y_1817_);
v___x_1836_ = lean_usize_dec_eq(v___x_1834_, v___x_1835_);
if (v___x_1836_ == 0)
{
lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1844_; 
v_isSharedCheck_1844_ = !lean_is_exclusive(v_code_1807_);
if (v_isSharedCheck_1844_ == 0)
{
lean_object* v_unused_1845_; lean_object* v_unused_1846_; 
v_unused_1845_ = lean_ctor_get(v_code_1807_, 1);
lean_dec(v_unused_1845_);
v_unused_1846_ = lean_ctor_get(v_code_1807_, 0);
lean_dec(v_unused_1846_);
v___x_1838_ = v_code_1807_;
v_isShared_1839_ = v_isSharedCheck_1844_;
goto v_resetjp_1837_;
}
else
{
lean_dec(v_code_1807_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1844_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
lean_object* v___x_1841_; 
if (v_isShared_1839_ == 0)
{
lean_ctor_set(v___x_1838_, 1, v___y_1818_);
lean_ctor_set(v___x_1838_, 0, v___y_1817_);
v___x_1841_ = v___x_1838_;
goto v_reusejp_1840_;
}
else
{
lean_object* v_reuseFailAlloc_1843_; 
v_reuseFailAlloc_1843_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1843_, 0, v___y_1817_);
lean_ctor_set(v_reuseFailAlloc_1843_, 1, v___y_1818_);
v___x_1841_ = v_reuseFailAlloc_1843_;
goto v_reusejp_1840_;
}
v_reusejp_1840_:
{
uint8_t v_tag_1842_; 
v_tag_1842_ = 0;
struct lean_results_1 _res = {v___x_1841_, v_tag_1842_};
return _res;
}
}
}
else
{
uint8_t v_tag_1847_; 
lean_dec_ref(v___y_1818_);
lean_dec_ref(v___y_1817_);
v_tag_1847_ = 0;
struct lean_results_1 _res = {v_code_1807_, v_tag_1847_};
return _res;
}
}
}
case 2:
{
lean_object* v_decl_1848_; lean_object* v_k_1849_; size_t v___x_1850_; size_t v___x_1851_; uint8_t v___x_1852_; 
v_decl_1848_ = lean_ctor_get(v_code_1807_, 0);
v_k_1849_ = lean_ctor_get(v_code_1807_, 1);
v___x_1850_ = lean_ptr_addr(v_k_1849_);
v___x_1851_ = lean_ptr_addr(v___y_1818_);
v___x_1852_ = lean_usize_dec_eq(v___x_1850_, v___x_1851_);
if (v___x_1852_ == 0)
{
lean_object* v___x_1854_; uint8_t v_isShared_1855_; uint8_t v_isSharedCheck_1860_; 
v_isSharedCheck_1860_ = !lean_is_exclusive(v_code_1807_);
if (v_isSharedCheck_1860_ == 0)
{
lean_object* v_unused_1861_; lean_object* v_unused_1862_; 
v_unused_1861_ = lean_ctor_get(v_code_1807_, 1);
lean_dec(v_unused_1861_);
v_unused_1862_ = lean_ctor_get(v_code_1807_, 0);
lean_dec(v_unused_1862_);
v___x_1854_ = v_code_1807_;
v_isShared_1855_ = v_isSharedCheck_1860_;
goto v_resetjp_1853_;
}
else
{
lean_dec(v_code_1807_);
v___x_1854_ = lean_box(0);
v_isShared_1855_ = v_isSharedCheck_1860_;
goto v_resetjp_1853_;
}
v_resetjp_1853_:
{
lean_object* v___x_1857_; 
if (v_isShared_1855_ == 0)
{
lean_ctor_set(v___x_1854_, 1, v___y_1818_);
lean_ctor_set(v___x_1854_, 0, v___y_1817_);
v___x_1857_ = v___x_1854_;
goto v_reusejp_1856_;
}
else
{
lean_object* v_reuseFailAlloc_1859_; 
v_reuseFailAlloc_1859_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1859_, 0, v___y_1817_);
lean_ctor_set(v_reuseFailAlloc_1859_, 1, v___y_1818_);
v___x_1857_ = v_reuseFailAlloc_1859_;
goto v_reusejp_1856_;
}
v_reusejp_1856_:
{
uint8_t v_tag_1858_; 
v_tag_1858_ = 0;
struct lean_results_1 _res = {v___x_1857_, v_tag_1858_};
return _res;
}
}
}
else
{
size_t v___x_1863_; size_t v___x_1864_; uint8_t v___x_1865_; 
v___x_1863_ = lean_ptr_addr(v_decl_1848_);
v___x_1864_ = lean_ptr_addr(v___y_1817_);
v___x_1865_ = lean_usize_dec_eq(v___x_1863_, v___x_1864_);
if (v___x_1865_ == 0)
{
lean_object* v___x_1867_; uint8_t v_isShared_1868_; uint8_t v_isSharedCheck_1873_; 
v_isSharedCheck_1873_ = !lean_is_exclusive(v_code_1807_);
if (v_isSharedCheck_1873_ == 0)
{
lean_object* v_unused_1874_; lean_object* v_unused_1875_; 
v_unused_1874_ = lean_ctor_get(v_code_1807_, 1);
lean_dec(v_unused_1874_);
v_unused_1875_ = lean_ctor_get(v_code_1807_, 0);
lean_dec(v_unused_1875_);
v___x_1867_ = v_code_1807_;
v_isShared_1868_ = v_isSharedCheck_1873_;
goto v_resetjp_1866_;
}
else
{
lean_dec(v_code_1807_);
v___x_1867_ = lean_box(0);
v_isShared_1868_ = v_isSharedCheck_1873_;
goto v_resetjp_1866_;
}
v_resetjp_1866_:
{
lean_object* v___x_1870_; 
if (v_isShared_1868_ == 0)
{
lean_ctor_set(v___x_1867_, 1, v___y_1818_);
lean_ctor_set(v___x_1867_, 0, v___y_1817_);
v___x_1870_ = v___x_1867_;
goto v_reusejp_1869_;
}
else
{
lean_object* v_reuseFailAlloc_1872_; 
v_reuseFailAlloc_1872_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1872_, 0, v___y_1817_);
lean_ctor_set(v_reuseFailAlloc_1872_, 1, v___y_1818_);
v___x_1870_ = v_reuseFailAlloc_1872_;
goto v_reusejp_1869_;
}
v_reusejp_1869_:
{
uint8_t v_tag_1871_; 
v_tag_1871_ = 0;
struct lean_results_1 _res = {v___x_1870_, v_tag_1871_};
return _res;
}
}
}
else
{
uint8_t v_tag_1876_; 
lean_dec_ref(v___y_1818_);
lean_dec_ref(v___y_1817_);
v_tag_1876_ = 0;
struct lean_results_1 _res = {v_code_1807_, v_tag_1876_};
return _res;
}
}
}
default: 
{
lean_object* v___x_1877_; lean_object* v___x_1878_; uint8_t v_tag_1879_; 
lean_dec_ref(v___y_1818_);
lean_dec_ref(v___y_1817_);
lean_dec_ref(v_code_1807_);
v___x_1877_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_simp___closed__3, &l_Lean_Compiler_LCNF_Simp_simp___closed__3_once, _init_l_Lean_Compiler_LCNF_Simp_simp___closed__3);
v___x_1878_ = l_panic___at___00Lean_Compiler_LCNF_Simp_simp_spec__3(v___x_1877_);
v_tag_1879_ = 0;
struct lean_results_1 _res = {v___x_1878_, v_tag_1879_};
return _res;
}
}
}
v___jp_1880_:
{
lean_object* v___y_1891_; uint8_t v___y_1892_; 
lean_inc_ref(v___y_1889_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simp(v___y_1881_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_);
v___y_1891_ = _res.v0;
v___y_1892_ = _res.v1;
}
if (v___y_1892_ == 0)
{
lean_object* v_fvarId_1893_; lean_object* v___y_1894_; uint8_t v___y_1895_; 
v_fvarId_1893_ = lean_ctor_get(v_decl_1883_, 0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_isUsed___redArg(v_fvarId_1893_, v___y_1885_);
v___y_1894_ = _res.v0;
v___y_1895_ = _res.v1;
}
if (v___y_1895_ == 0)
{
uint8_t v___x_1896_; 
v___x_1896_ = lean_unbox(v___y_1894_);
lean_dec(v___y_1894_);
if (v___x_1896_ == 0)
{
lean_object* v___y_1897_; uint8_t v___y_1898_; 
lean_dec_ref(v___y_1889_);
lean_dec_ref(v_code_1807_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_eraseFunDecl___redArg(v_decl_1883_, v___y_1885_, v___y_1888_);
v___y_1897_ = _res.v0;
v___y_1898_ = _res.v1;
}
lean_dec_ref(v_decl_1883_);
if (v___y_1898_ == 0)
{
uint8_t v_tag_1899_; 
lean_dec(v___y_1897_);
v_tag_1899_ = 0;
struct lean_results_1 _res = {v___y_1891_, v_tag_1899_};
return _res;
}
else
{
uint8_t v_tag_1900_; 
lean_dec(v___y_1891_);
v_tag_1900_ = 1;
struct lean_results_1 _res = {v___y_1897_, v_tag_1900_};
return _res;
}
}
else
{
if (v___y_1882_ == 0)
{
lean_dec_ref(v___y_1889_);
v___y_1817_ = v_decl_1883_;
v___y_1818_ = v___y_1891_;
goto v___jp_1816_;
}
else
{
lean_object* v___y_1901_; uint8_t v___y_1902_; 
lean_inc_ref(v_decl_1883_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedFunDecl(v_decl_1883_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_);
v___y_1901_ = _res.v0;
v___y_1902_ = _res.v1;
}
lean_dec_ref(v___y_1889_);
if (v___y_1902_ == 0)
{
lean_dec(v___y_1901_);
v___y_1817_ = v_decl_1883_;
v___y_1818_ = v___y_1891_;
goto v___jp_1816_;
}
else
{
uint8_t v_tag_1903_; 
lean_dec(v___y_1891_);
lean_dec_ref(v_decl_1883_);
lean_dec_ref(v_code_1807_);
v_tag_1903_ = 1;
struct lean_results_1 _res = {v___y_1901_, v_tag_1903_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1904_; 
lean_dec(v___y_1891_);
lean_dec_ref(v___y_1889_);
lean_dec_ref(v_decl_1883_);
lean_dec_ref(v_code_1807_);
v_tag_1904_ = 1;
struct lean_results_1 _res = {v___y_1894_, v_tag_1904_};
return _res;
}
}
else
{
lean_dec_ref(v___y_1889_);
lean_dec_ref(v_decl_1883_);
lean_dec_ref(v_code_1807_);
struct lean_results_1 _res = {v___y_1891_, v___y_1892_};
return _res;
}
}
v___jp_1905_:
{
lean_object* v___y_1916_; uint8_t v___y_1917_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpFunDecl(v_decl_1908_, v___y_1909_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_);
v___y_1916_ = _res.v0;
v___y_1917_ = _res.v1;
}
if (v___y_1917_ == 0)
{
v___y_1881_ = v___y_1906_;
v___y_1882_ = v___y_1907_;
v_decl_1883_ = v___y_1916_;
v___y_1884_ = v___y_1909_;
v___y_1885_ = v___y_1910_;
v___y_1886_ = v___y_1911_;
v___y_1887_ = v___y_1912_;
v___y_1888_ = v___y_1913_;
v___y_1889_ = v___y_1914_;
v___y_1890_ = v___y_1915_;
goto v___jp_1880_;
}
else
{
uint8_t v_tag_1918_; 
lean_dec_ref(v___y_1914_);
lean_dec_ref(v___y_1906_);
lean_dec_ref(v_code_1807_);
v_tag_1918_ = 1;
struct lean_results_1 _res = {v___y_1916_, v_tag_1918_};
return _res;
}
}
v___jp_1919_:
{
lean_object* v_fvarId_1929_; lean_object* v_params_1930_; lean_object* v_type_1931_; uint8_t v___x_1932_; lean_object* v___y_1933_; uint8_t v___y_1934_; 
v_fvarId_1929_ = lean_ctor_get(v_decl_1920_, 0);
v_params_1930_ = lean_ctor_get(v_decl_1920_, 2);
v_type_1931_ = lean_ctor_get(v_decl_1920_, 3);
v___x_1932_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_isOnceOrMustInline___redArg(v_fvarId_1929_, v___y_1923_);
v___y_1933_ = _res.v0;
v___y_1934_ = _res.v1;
}
if (v___y_1934_ == 0)
{
uint8_t v___x_1935_; 
v___x_1935_ = lean_unbox(v___y_1933_);
if (v___x_1935_ == 0)
{
uint8_t v___x_1936_; 
v___x_1936_ = l_Lean_Compiler_LCNF_Code_isFun___redArg(v_code_1807_);
if (v___x_1936_ == 0)
{
uint8_t v___x_1937_; 
v___x_1937_ = lean_unbox(v___y_1933_);
lean_dec(v___y_1933_);
v___y_1906_ = v_k_1921_;
v___y_1907_ = v___x_1937_;
v_decl_1908_ = v_decl_1920_;
v___y_1909_ = v___y_1922_;
v___y_1910_ = v___y_1923_;
v___y_1911_ = v___y_1924_;
v___y_1912_ = v___y_1925_;
v___y_1913_ = v___y_1926_;
v___y_1914_ = v___y_1927_;
v___y_1915_ = v___y_1928_;
goto v___jp_1905_;
}
else
{
uint8_t v___x_1938_; 
v___x_1938_ = l_Lean_Compiler_LCNF_isEtaExpandCandidateCore(v_type_1931_, v_params_1930_);
if (v___x_1938_ == 0)
{
uint8_t v___x_1939_; 
v___x_1939_ = lean_unbox(v___y_1933_);
lean_dec(v___y_1933_);
v___y_1906_ = v_k_1921_;
v___y_1907_ = v___x_1939_;
v_decl_1908_ = v_decl_1920_;
v___y_1909_ = v___y_1922_;
v___y_1910_ = v___y_1923_;
v___y_1911_ = v___y_1924_;
v___y_1912_ = v___y_1925_;
v___y_1913_ = v___y_1926_;
v___y_1914_ = v___y_1927_;
v___y_1915_ = v___y_1928_;
goto v___jp_1905_;
}
else
{
lean_object* v___x_1940_; lean_object* v_subst_1941_; uint8_t v___x_1942_; lean_object* v___y_1943_; uint8_t v___y_1944_; 
v___x_1940_ = lean_st_ref_get(v___y_1923_);
v_subst_1941_ = lean_ctor_get(v___x_1940_, 0);
lean_inc_ref(v_subst_1941_);
lean_dec(v___x_1940_);
v___x_1942_ = lean_unbox(v___y_1933_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normFunDeclImp(v___x_1932_, v___x_1942_, v_decl_1920_, v_subst_1941_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_);
v___y_1943_ = _res.v0;
v___y_1944_ = _res.v1;
}
lean_dec_ref(v_subst_1941_);
if (v___y_1944_ == 0)
{
lean_object* v___y_1945_; uint8_t v___y_1946_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FunDecl_etaExpand(v___y_1943_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_);
v___y_1945_ = _res.v0;
v___y_1946_ = _res.v1;
}
if (v___y_1946_ == 0)
{
lean_object* v___y_1947_; uint8_t v___y_1948_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_1923_);
v___y_1947_ = _res.v0;
v___y_1948_ = _res.v1;
}
if (v___y_1948_ == 0)
{
uint8_t v___x_1949_; 
lean_dec(v___y_1947_);
v___x_1949_ = lean_unbox(v___y_1933_);
lean_dec(v___y_1933_);
v___y_1906_ = v_k_1921_;
v___y_1907_ = v___x_1949_;
v_decl_1908_ = v___y_1945_;
v___y_1909_ = v___y_1922_;
v___y_1910_ = v___y_1923_;
v___y_1911_ = v___y_1924_;
v___y_1912_ = v___y_1925_;
v___y_1913_ = v___y_1926_;
v___y_1914_ = v___y_1927_;
v___y_1915_ = v___y_1928_;
goto v___jp_1905_;
}
else
{
uint8_t v_tag_1950_; 
lean_dec(v___y_1945_);
lean_dec(v___y_1933_);
lean_dec_ref(v___y_1927_);
lean_dec_ref(v_k_1921_);
lean_dec_ref(v_code_1807_);
v_tag_1950_ = 1;
struct lean_results_1 _res = {v___y_1947_, v_tag_1950_};
return _res;
}
}
else
{
uint8_t v_tag_1951_; 
lean_dec(v___y_1933_);
lean_dec_ref(v___y_1927_);
lean_dec_ref(v_k_1921_);
lean_dec_ref(v_code_1807_);
v_tag_1951_ = 1;
struct lean_results_1 _res = {v___y_1945_, v_tag_1951_};
return _res;
}
}
else
{
uint8_t v_tag_1952_; 
lean_dec(v___y_1933_);
lean_dec_ref(v___y_1927_);
lean_dec_ref(v_k_1921_);
lean_dec_ref(v_code_1807_);
v_tag_1952_ = 1;
struct lean_results_1 _res = {v___y_1943_, v_tag_1952_};
return _res;
}
}
}
}
else
{
uint8_t v___x_1953_; lean_object* v___x_1954_; lean_object* v_subst_1955_; lean_object* v___y_1956_; uint8_t v___y_1957_; 
v___x_1953_ = 0;
v___x_1954_ = lean_st_ref_get(v___y_1923_);
v_subst_1955_ = lean_ctor_get(v___x_1954_, 0);
lean_inc_ref(v_subst_1955_);
lean_dec(v___x_1954_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normFunDeclImp(v___x_1932_, v___x_1953_, v_decl_1920_, v_subst_1955_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_);
v___y_1956_ = _res.v0;
v___y_1957_ = _res.v1;
}
lean_dec_ref(v_subst_1955_);
if (v___y_1957_ == 0)
{
uint8_t v___x_1958_; 
v___x_1958_ = lean_unbox(v___y_1933_);
lean_dec(v___y_1933_);
v___y_1881_ = v_k_1921_;
v___y_1882_ = v___x_1958_;
v_decl_1883_ = v___y_1956_;
v___y_1884_ = v___y_1922_;
v___y_1885_ = v___y_1923_;
v___y_1886_ = v___y_1924_;
v___y_1887_ = v___y_1925_;
v___y_1888_ = v___y_1926_;
v___y_1889_ = v___y_1927_;
v___y_1890_ = v___y_1928_;
goto v___jp_1880_;
}
else
{
uint8_t v_tag_1959_; 
lean_dec(v___y_1933_);
lean_dec_ref(v___y_1927_);
lean_dec_ref(v_k_1921_);
lean_dec_ref(v_code_1807_);
v_tag_1959_ = 1;
struct lean_results_1 _res = {v___y_1956_, v_tag_1959_};
return _res;
}
}
}
else
{
uint8_t v_tag_1960_; 
lean_dec_ref(v___y_1927_);
lean_dec_ref(v_k_1921_);
lean_dec_ref(v_decl_1920_);
lean_dec_ref(v_code_1807_);
v_tag_1960_ = 1;
struct lean_results_1 _res = {v___y_1933_, v_tag_1960_};
return _res;
}
}
v___jp_1961_:
{
lean_object* v___y_1972_; uint8_t v___y_1973_; 
lean_inc_ref(v___y_1963_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_ConstantFold_foldConstants(v___y_1963_, v___y_1966_, v___y_1970_, v___y_1969_, v___y_1965_);
v___y_1972_ = _res.v0;
v___y_1973_ = _res.v1;
}
if (v___y_1973_ == 0)
{
if (lean_obj_tag(v___y_1972_) == 1)
{
lean_object* v_val_1974_; lean_object* v___y_1975_; uint8_t v___y_1976_; 
lean_dec_ref(v___y_1963_);
lean_dec_ref(v___y_1962_);
lean_dec_ref(v_code_1807_);
v_val_1974_ = lean_ctor_get(v___y_1972_, 0);
lean_inc(v_val_1974_);
lean_dec_ref_known(v___y_1972_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_1968_);
v___y_1975_ = _res.v0;
v___y_1976_ = _res.v1;
}
if (v___y_1976_ == 0)
{
lean_object* v___y_1977_; uint8_t v___y_1978_; 
lean_dec(v___y_1975_);
lean_inc_ref(v___y_1969_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simp(v___y_1967_, v___y_1964_, v___y_1968_, v___y_1971_, v___y_1966_, v___y_1970_, v___y_1969_, v___y_1965_);
v___y_1977_ = _res.v0;
v___y_1978_ = _res.v1;
}
if (v___y_1978_ == 0)
{
lean_object* v___y_1979_; uint8_t v___y_1980_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_attachCodeDecls(v_val_1974_, v___y_1977_, v___y_1964_, v___y_1968_, v___y_1971_, v___y_1966_, v___y_1970_, v___y_1969_, v___y_1965_);
v___y_1979_ = _res.v0;
v___y_1980_ = _res.v1;
}
lean_dec_ref(v___y_1969_);
lean_dec(v_val_1974_);
struct lean_results_1 _res = {v___y_1979_, v___y_1980_};
return _res;
}
else
{
lean_dec(v_val_1974_);
lean_dec_ref(v___y_1969_);
struct lean_results_1 _res = {v___y_1977_, v___y_1978_};
return _res;
}
}
else
{
uint8_t v_tag_1981_; 
lean_dec(v_val_1974_);
lean_dec_ref(v___y_1969_);
lean_dec_ref(v___y_1967_);
v_tag_1981_ = 1;
struct lean_results_1 _res = {v___y_1975_, v_tag_1981_};
return _res;
}
}
else
{
lean_object* v___y_1982_; uint8_t v___y_1983_; 
lean_dec(v___y_1972_);
lean_inc_ref(v___y_1963_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_etaPolyApp_x3f(v___y_1963_, v___y_1964_, v___y_1968_, v___y_1971_, v___y_1966_, v___y_1970_, v___y_1969_, v___y_1965_);
v___y_1982_ = _res.v0;
v___y_1983_ = _res.v1;
}
if (v___y_1983_ == 0)
{
if (lean_obj_tag(v___y_1982_) == 1)
{
lean_object* v_val_1984_; lean_object* v___x_1985_; 
lean_dec_ref(v___y_1963_);
lean_dec_ref(v___y_1962_);
lean_dec_ref(v_code_1807_);
v_val_1984_ = lean_ctor_get(v___y_1982_, 0);
lean_inc(v_val_1984_);
lean_dec_ref_known(v___y_1982_, 1);
v___x_1985_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1985_, 0, v_val_1984_);
lean_ctor_set(v___x_1985_, 1, v___y_1967_);
v_code_1807_ = v___x_1985_;
v_a_1808_ = v___y_1964_;
v_a_1809_ = v___y_1968_;
v_a_1810_ = v___y_1971_;
v_a_1811_ = v___y_1966_;
v_a_1812_ = v___y_1970_;
v_a_1813_ = v___y_1969_;
v_a_1814_ = v___y_1965_;
goto _start;
}
else
{
lean_object* v_fvarId_1988_; lean_object* v_value_1989_; lean_object* v___y_1990_; uint8_t v___y_1991_; 
lean_dec(v___y_1982_);
v_fvarId_1988_ = lean_ctor_get(v___y_1963_, 0);
v_value_1989_ = lean_ctor_get(v___y_1963_, 3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_elimVar_x3f___redArg(v_value_1989_);
v___y_1990_ = _res.v0;
v___y_1991_ = _res.v1;
}
if (v___y_1991_ == 0)
{
if (lean_obj_tag(v___y_1990_) == 1)
{
lean_object* v_val_1992_; lean_object* v___y_1993_; uint8_t v___y_1994_; 
lean_dec_ref(v___y_1962_);
lean_dec_ref(v_code_1807_);
v_val_1992_ = lean_ctor_get(v___y_1990_, 0);
lean_inc(v_val_1992_);
lean_dec_ref_known(v___y_1990_, 1);
lean_inc(v_fvarId_1988_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(v_fvarId_1988_, v_val_1992_, v___y_1968_, v___y_1966_, v___y_1970_, v___y_1969_, v___y_1965_);
v___y_1993_ = _res.v0;
v___y_1994_ = _res.v1;
}
if (v___y_1994_ == 0)
{
lean_object* v___y_1995_; uint8_t v___y_1996_; 
lean_dec(v___y_1993_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg(v___y_1963_, v___y_1968_, v___y_1970_);
v___y_1995_ = _res.v0;
v___y_1996_ = _res.v1;
}
lean_dec_ref(v___y_1963_);
if (v___y_1996_ == 0)
{
lean_dec(v___y_1995_);
v_code_1807_ = v___y_1967_;
v_a_1808_ = v___y_1964_;
v_a_1809_ = v___y_1968_;
v_a_1810_ = v___y_1971_;
v_a_1811_ = v___y_1966_;
v_a_1812_ = v___y_1970_;
v_a_1813_ = v___y_1969_;
v_a_1814_ = v___y_1965_;
goto _start;
}
else
{
uint8_t v_tag_1999_; 
lean_dec_ref(v___y_1969_);
lean_dec_ref(v___y_1967_);
v_tag_1999_ = 1;
struct lean_results_1 _res = {v___y_1995_, v_tag_1999_};
return _res;
}
}
else
{
uint8_t v_tag_2000_; 
lean_dec_ref(v___y_1969_);
lean_dec_ref(v___y_1967_);
lean_dec_ref(v___y_1963_);
v_tag_2000_ = 1;
struct lean_results_1 _res = {v___y_1993_, v_tag_2000_};
return _res;
}
}
else
{
lean_object* v___y_2001_; uint8_t v___y_2002_; 
lean_dec(v___y_1990_);
lean_inc_ref(v___y_1967_);
lean_inc_ref(v___y_1963_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_inlineApp_x3f(v___y_1963_, v___y_1967_, v___y_1964_, v___y_1968_, v___y_1971_, v___y_1966_, v___y_1970_, v___y_1969_, v___y_1965_);
v___y_2001_ = _res.v0;
v___y_2002_ = _res.v1;
}
if (v___y_2002_ == 0)
{
if (lean_obj_tag(v___y_2001_) == 1)
{
lean_object* v_val_2003_; lean_object* v___y_2004_; uint8_t v___y_2005_; 
lean_dec_ref(v___y_1969_);
lean_dec_ref(v___y_1967_);
lean_dec_ref(v___y_1962_);
lean_dec_ref(v_code_1807_);
v_val_2003_ = lean_ctor_get(v___y_2001_, 0);
lean_inc(v_val_2003_);
lean_dec_ref_known(v___y_2001_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg(v___y_1963_, v___y_1968_, v___y_1970_);
v___y_2004_ = _res.v0;
v___y_2005_ = _res.v1;
}
lean_dec_ref(v___y_1963_);
if (v___y_2005_ == 0)
{
uint8_t v_tag_2006_; 
lean_dec(v___y_2004_);
v_tag_2006_ = 0;
struct lean_results_1 _res = {v_val_2003_, v_tag_2006_};
return _res;
}
else
{
uint8_t v_tag_2007_; 
lean_dec(v_val_2003_);
v_tag_2007_ = 1;
struct lean_results_1 _res = {v___y_2004_, v_tag_2007_};
return _res;
}
}
else
{
lean_object* v___y_2008_; uint8_t v___y_2009_; 
lean_dec(v___y_2001_);
lean_inc(v_value_1989_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_inlineProjInst_x3f(v_value_1989_, v___y_1964_, v___y_1968_, v___y_1971_, v___y_1966_, v___y_1970_, v___y_1969_, v___y_1965_);
v___y_2008_ = _res.v0;
v___y_2009_ = _res.v1;
}
if (v___y_2009_ == 0)
{
if (lean_obj_tag(v___y_2008_) == 1)
{
lean_object* v_val_2010_; lean_object* v_fst_2011_; lean_object* v_snd_2012_; lean_object* v___y_2013_; uint8_t v___y_2014_; 
lean_dec_ref(v___y_1962_);
lean_dec_ref(v_code_1807_);
v_val_2010_ = lean_ctor_get(v___y_2008_, 0);
lean_inc(v_val_2010_);
lean_dec_ref_known(v___y_2008_, 1);
v_fst_2011_ = lean_ctor_get(v_val_2010_, 0);
lean_inc(v_fst_2011_);
v_snd_2012_ = lean_ctor_get(v_val_2010_, 1);
lean_inc(v_snd_2012_);
lean_dec(v_val_2010_);
lean_inc(v_fvarId_1988_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(v_fvarId_1988_, v_snd_2012_, v___y_1968_, v___y_1966_, v___y_1970_, v___y_1969_, v___y_1965_);
v___y_2013_ = _res.v0;
v___y_2014_ = _res.v1;
}
if (v___y_2014_ == 0)
{
lean_object* v___y_2015_; uint8_t v___y_2016_; 
lean_dec(v___y_2013_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg(v___y_1963_, v___y_1968_, v___y_1970_);
v___y_2015_ = _res.v0;
v___y_2016_ = _res.v1;
}
lean_dec_ref(v___y_1963_);
if (v___y_2016_ == 0)
{
lean_object* v___y_2017_; uint8_t v___y_2018_; 
lean_dec(v___y_2015_);
lean_inc_ref(v___y_1969_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simp(v___y_1967_, v___y_1964_, v___y_1968_, v___y_1971_, v___y_1966_, v___y_1970_, v___y_1969_, v___y_1965_);
v___y_2017_ = _res.v0;
v___y_2018_ = _res.v1;
}
if (v___y_2018_ == 0)
{
lean_object* v___y_2019_; uint8_t v___y_2020_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_attachCodeDecls(v_fst_2011_, v___y_2017_, v___y_1964_, v___y_1968_, v___y_1971_, v___y_1966_, v___y_1970_, v___y_1969_, v___y_1965_);
v___y_2019_ = _res.v0;
v___y_2020_ = _res.v1;
}
lean_dec_ref(v___y_1969_);
lean_dec(v_fst_2011_);
struct lean_results_1 _res = {v___y_2019_, v___y_2020_};
return _res;
}
else
{
lean_dec(v_fst_2011_);
lean_dec_ref(v___y_1969_);
struct lean_results_1 _res = {v___y_2017_, v___y_2018_};
return _res;
}
}
else
{
uint8_t v_tag_2021_; 
lean_dec(v_fst_2011_);
lean_dec_ref(v___y_1969_);
lean_dec_ref(v___y_1967_);
v_tag_2021_ = 1;
struct lean_results_1 _res = {v___y_2015_, v_tag_2021_};
return _res;
}
}
else
{
uint8_t v_tag_2022_; 
lean_dec(v_fst_2011_);
lean_dec_ref(v___y_1969_);
lean_dec_ref(v___y_1967_);
lean_dec_ref(v___y_1963_);
v_tag_2022_ = 1;
struct lean_results_1 _res = {v___y_2013_, v_tag_2022_};
return _res;
}
}
else
{
lean_object* v___y_2023_; uint8_t v___y_2024_; 
lean_dec(v___y_2008_);
lean_inc_ref(v___y_1969_);
lean_inc_ref(v___y_1967_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simp(v___y_1967_, v___y_1964_, v___y_1968_, v___y_1971_, v___y_1966_, v___y_1970_, v___y_1969_, v___y_1965_);
v___y_2023_ = _res.v0;
v___y_2024_ = _res.v1;
}
if (v___y_2024_ == 0)
{
lean_object* v___y_2025_; uint8_t v___y_2026_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_isUsed___redArg(v_fvarId_1988_, v___y_1968_);
v___y_2025_ = _res.v0;
v___y_2026_ = _res.v1;
}
if (v___y_2026_ == 0)
{
uint8_t v___x_2027_; 
v___x_2027_ = lean_unbox(v___y_2025_);
lean_dec(v___y_2025_);
if (v___x_2027_ == 0)
{
lean_object* v___y_2028_; uint8_t v___y_2029_; 
lean_dec_ref(v___y_1969_);
lean_dec_ref(v___y_1967_);
lean_dec_ref(v___y_1962_);
lean_dec_ref(v_code_1807_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg(v___y_1963_, v___y_1968_, v___y_1970_);
v___y_2028_ = _res.v0;
v___y_2029_ = _res.v1;
}
lean_dec_ref(v___y_1963_);
if (v___y_2029_ == 0)
{
uint8_t v_tag_2030_; 
lean_dec(v___y_2028_);
v_tag_2030_ = 0;
struct lean_results_1 _res = {v___y_2023_, v_tag_2030_};
return _res;
}
else
{
uint8_t v_tag_2031_; 
lean_dec(v___y_2023_);
v_tag_2031_ = 1;
struct lean_results_1 _res = {v___y_2028_, v_tag_2031_};
return _res;
}
}
else
{
lean_object* v___y_2032_; uint8_t v___y_2033_; 
lean_inc_ref(v___y_1963_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedLetDecl(v___y_1963_, v___y_1964_, v___y_1968_, v___y_1971_, v___y_1966_, v___y_1970_, v___y_1969_, v___y_1965_);
v___y_2032_ = _res.v0;
v___y_2033_ = _res.v1;
}
lean_dec_ref(v___y_1969_);
if (v___y_2033_ == 0)
{
size_t v___x_2034_; size_t v___x_2035_; uint8_t v___x_2036_; 
lean_dec(v___y_2032_);
v___x_2034_ = lean_ptr_addr(v___y_1967_);
lean_dec_ref(v___y_1967_);
v___x_2035_ = lean_ptr_addr(v___y_2023_);
v___x_2036_ = lean_usize_dec_eq(v___x_2034_, v___x_2035_);
if (v___x_2036_ == 0)
{
lean_object* v___x_2037_; uint8_t v_tag_2038_; 
lean_dec_ref(v___y_1962_);
lean_dec_ref(v_code_1807_);
v___x_2037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2037_, 0, v___y_1963_);
lean_ctor_set(v___x_2037_, 1, v___y_2023_);
v_tag_2038_ = 0;
struct lean_results_1 _res = {v___x_2037_, v_tag_2038_};
return _res;
}
else
{
size_t v___x_2039_; size_t v___x_2040_; uint8_t v___x_2041_; 
v___x_2039_ = lean_ptr_addr(v___y_1962_);
lean_dec_ref(v___y_1962_);
v___x_2040_ = lean_ptr_addr(v___y_1963_);
v___x_2041_ = lean_usize_dec_eq(v___x_2039_, v___x_2040_);
if (v___x_2041_ == 0)
{
lean_object* v___x_2042_; uint8_t v_tag_2043_; 
lean_dec_ref(v_code_1807_);
v___x_2042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2042_, 0, v___y_1963_);
lean_ctor_set(v___x_2042_, 1, v___y_2023_);
v_tag_2043_ = 0;
struct lean_results_1 _res = {v___x_2042_, v_tag_2043_};
return _res;
}
else
{
uint8_t v_tag_2044_; 
lean_dec(v___y_2023_);
lean_dec_ref(v___y_1963_);
v_tag_2044_ = 0;
struct lean_results_1 _res = {v_code_1807_, v_tag_2044_};
return _res;
}
}
}
else
{
uint8_t v_tag_2045_; 
lean_dec(v___y_2023_);
lean_dec_ref(v___y_1967_);
lean_dec_ref(v___y_1963_);
lean_dec_ref(v___y_1962_);
lean_dec_ref(v_code_1807_);
v_tag_2045_ = 1;
struct lean_results_1 _res = {v___y_2032_, v_tag_2045_};
return _res;
}
}
}
else
{
uint8_t v_tag_2046_; 
lean_dec(v___y_2023_);
lean_dec_ref(v___y_1969_);
lean_dec_ref(v___y_1967_);
lean_dec_ref(v___y_1963_);
lean_dec_ref(v___y_1962_);
lean_dec_ref(v_code_1807_);
v_tag_2046_ = 1;
struct lean_results_1 _res = {v___y_2025_, v_tag_2046_};
return _res;
}
}
else
{
lean_dec_ref(v___y_1969_);
lean_dec_ref(v___y_1967_);
lean_dec_ref(v___y_1963_);
lean_dec_ref(v___y_1962_);
lean_dec_ref(v_code_1807_);
struct lean_results_1 _res = {v___y_2023_, v___y_2024_};
return _res;
}
}
}
else
{
uint8_t v_tag_2047_; 
lean_dec_ref(v___y_1969_);
lean_dec_ref(v___y_1967_);
lean_dec_ref(v___y_1963_);
lean_dec_ref(v___y_1962_);
lean_dec_ref(v_code_1807_);
v_tag_2047_ = 1;
struct lean_results_1 _res = {v___y_2008_, v_tag_2047_};
return _res;
}
}
}
else
{
uint8_t v_tag_2048_; 
lean_dec_ref(v___y_1969_);
lean_dec_ref(v___y_1967_);
lean_dec_ref(v___y_1963_);
lean_dec_ref(v___y_1962_);
lean_dec_ref(v_code_1807_);
v_tag_2048_ = 1;
struct lean_results_1 _res = {v___y_2001_, v_tag_2048_};
return _res;
}
}
}
else
{
uint8_t v_tag_2049_; 
lean_dec_ref(v___y_1969_);
lean_dec_ref(v___y_1967_);
lean_dec_ref(v___y_1963_);
lean_dec_ref(v___y_1962_);
lean_dec_ref(v_code_1807_);
v_tag_2049_ = 1;
struct lean_results_1 _res = {v___y_1990_, v_tag_2049_};
return _res;
}
}
}
else
{
uint8_t v_tag_2050_; 
lean_dec_ref(v___y_1969_);
lean_dec_ref(v___y_1967_);
lean_dec_ref(v___y_1963_);
lean_dec_ref(v___y_1962_);
lean_dec_ref(v_code_1807_);
v_tag_2050_ = 1;
struct lean_results_1 _res = {v___y_1982_, v_tag_2050_};
return _res;
}
}
}
else
{
uint8_t v_tag_2051_; 
lean_dec_ref(v___y_1969_);
lean_dec_ref(v___y_1967_);
lean_dec_ref(v___y_1963_);
lean_dec_ref(v___y_1962_);
lean_dec_ref(v_code_1807_);
v_tag_2051_ = 1;
struct lean_results_1 _res = {v___y_1972_, v_tag_2051_};
return _res;
}
}
v___jp_2052_:
{
uint8_t v___x_2067_; 
v___x_2067_ = l_Lean_Expr_isErased(v_type_2058_);
lean_dec_ref(v_type_2058_);
if (v___x_2067_ == 0)
{
lean_dec(v_value_2059_);
lean_dec(v_fvarId_2057_);
v___y_1962_ = v___y_2053_;
v___y_1963_ = v_decl_2056_;
v___y_1964_ = v___y_2060_;
v___y_1965_ = v___y_2066_;
v___y_1966_ = v___y_2063_;
v___y_1967_ = v___y_2055_;
v___y_1968_ = v___y_2061_;
v___y_1969_ = v___y_2065_;
v___y_1970_ = v___y_2064_;
v___y_1971_ = v___y_2062_;
goto v___jp_1961_;
}
else
{
lean_object* v___x_2068_; uint8_t v___x_2069_; 
v___x_2068_ = lean_box(1);
v___x_2069_ = l_Lean_Compiler_LCNF_instBEqLetValue_beq(v___y_2054_, v_value_2059_, v___x_2068_);
lean_dec(v_value_2059_);
if (v___x_2069_ == 0)
{
lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v_subst_2072_; lean_object* v_used_2073_; lean_object* v_binderRenaming_2074_; lean_object* v_funDeclInfoMap_2075_; uint8_t v_simplified_2076_; lean_object* v_visited_2077_; lean_object* v_inline_2078_; lean_object* v_inlineLocal_2079_; lean_object* v___x_2081_; uint8_t v_isShared_2082_; uint8_t v_isSharedCheck_2093_; 
lean_dec_ref(v___y_2053_);
lean_dec_ref(v_code_1807_);
v___x_2070_ = lean_box(0);
v___x_2071_ = lean_st_ref_take(v___y_2061_);
v_subst_2072_ = lean_ctor_get(v___x_2071_, 0);
v_used_2073_ = lean_ctor_get(v___x_2071_, 1);
v_binderRenaming_2074_ = lean_ctor_get(v___x_2071_, 2);
v_funDeclInfoMap_2075_ = lean_ctor_get(v___x_2071_, 3);
v_simplified_2076_ = lean_ctor_get_uint8(v___x_2071_, sizeof(void*)*7);
v_visited_2077_ = lean_ctor_get(v___x_2071_, 4);
v_inline_2078_ = lean_ctor_get(v___x_2071_, 5);
v_inlineLocal_2079_ = lean_ctor_get(v___x_2071_, 6);
v_isSharedCheck_2093_ = !lean_is_exclusive(v___x_2071_);
if (v_isSharedCheck_2093_ == 0)
{
v___x_2081_ = v___x_2071_;
v_isShared_2082_ = v_isSharedCheck_2093_;
goto v_resetjp_2080_;
}
else
{
lean_inc(v_inlineLocal_2079_);
lean_inc(v_inline_2078_);
lean_inc(v_visited_2077_);
lean_inc(v_funDeclInfoMap_2075_);
lean_inc(v_binderRenaming_2074_);
lean_inc(v_used_2073_);
lean_inc(v_subst_2072_);
lean_dec(v___x_2071_);
v___x_2081_ = lean_box(0);
v_isShared_2082_ = v_isSharedCheck_2093_;
goto v_resetjp_2080_;
}
v_resetjp_2080_:
{
lean_object* v___x_2083_; lean_object* v___x_2085_; 
v___x_2083_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_specializePartialApp_spec__0___redArg(v_subst_2072_, v_fvarId_2057_, v___x_2070_);
if (v_isShared_2082_ == 0)
{
lean_ctor_set(v___x_2081_, 0, v___x_2083_);
v___x_2085_ = v___x_2081_;
goto v_reusejp_2084_;
}
else
{
lean_object* v_reuseFailAlloc_2092_; 
v_reuseFailAlloc_2092_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2092_, 0, v___x_2083_);
lean_ctor_set(v_reuseFailAlloc_2092_, 1, v_used_2073_);
lean_ctor_set(v_reuseFailAlloc_2092_, 2, v_binderRenaming_2074_);
lean_ctor_set(v_reuseFailAlloc_2092_, 3, v_funDeclInfoMap_2075_);
lean_ctor_set(v_reuseFailAlloc_2092_, 4, v_visited_2077_);
lean_ctor_set(v_reuseFailAlloc_2092_, 5, v_inline_2078_);
lean_ctor_set(v_reuseFailAlloc_2092_, 6, v_inlineLocal_2079_);
lean_ctor_set_uint8(v_reuseFailAlloc_2092_, sizeof(void*)*7, v_simplified_2076_);
v___x_2085_ = v_reuseFailAlloc_2092_;
goto v_reusejp_2084_;
}
v_reusejp_2084_:
{
lean_object* v___x_2086_; lean_object* v___y_2087_; uint8_t v___y_2088_; 
v___x_2086_ = lean_st_ref_put(v___y_2061_, v___x_2085_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg(v_decl_2056_, v___y_2061_, v___y_2064_);
v___y_2087_ = _res.v0;
v___y_2088_ = _res.v1;
}
lean_dec_ref(v_decl_2056_);
if (v___y_2088_ == 0)
{
lean_dec(v___y_2087_);
v_code_1807_ = v___y_2055_;
v_a_1808_ = v___y_2060_;
v_a_1809_ = v___y_2061_;
v_a_1810_ = v___y_2062_;
v_a_1811_ = v___y_2063_;
v_a_1812_ = v___y_2064_;
v_a_1813_ = v___y_2065_;
v_a_1814_ = v___y_2066_;
goto _start;
}
else
{
uint8_t v_tag_2091_; 
lean_dec_ref(v___y_2065_);
lean_dec_ref(v___y_2055_);
v_tag_2091_ = 1;
struct lean_results_1 _res = {v___y_2087_, v_tag_2091_};
return _res;
}
}
}
}
else
{
lean_dec(v_fvarId_2057_);
v___y_1962_ = v___y_2053_;
v___y_1963_ = v_decl_2056_;
v___y_1964_ = v___y_2060_;
v___y_1965_ = v___y_2066_;
v___y_1966_ = v___y_2063_;
v___y_1967_ = v___y_2055_;
v___y_1968_ = v___y_2061_;
v___y_1969_ = v___y_2065_;
v___y_1970_ = v___y_2064_;
v___y_1971_ = v___y_2062_;
goto v___jp_1961_;
}
}
}
v___jp_2094_:
{
lean_object* v_fvarId_2106_; lean_object* v_type_2107_; lean_object* v_value_2108_; lean_object* v___y_2109_; uint8_t v___y_2110_; 
v_fvarId_2106_ = lean_ctor_get(v___y_2096_, 0);
v_type_2107_ = lean_ctor_get(v___y_2096_, 2);
v_value_2108_ = lean_ctor_get(v___y_2096_, 3);
lean_inc(v_value_2108_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpValue_x3f___redArg(v_value_2108_, v___y_2099_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_, v___y_2105_);
v___y_2109_ = _res.v0;
v___y_2110_ = _res.v1;
}
if (v___y_2110_ == 0)
{
if (lean_obj_tag(v___y_2109_) == 1)
{
lean_object* v_val_2111_; lean_object* v___y_2112_; uint8_t v___y_2113_; 
v_val_2111_ = lean_ctor_get(v___y_2109_, 0);
lean_inc(v_val_2111_);
lean_dec_ref_known(v___y_2109_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_2100_);
v___y_2112_ = _res.v0;
v___y_2113_ = _res.v1;
}
if (v___y_2113_ == 0)
{
lean_object* v___y_2114_; uint8_t v___y_2115_; 
lean_dec(v___y_2112_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___y_2097_, v___y_2096_, v_val_2111_, v___y_2103_);
v___y_2114_ = _res.v0;
v___y_2115_ = _res.v1;
}
if (v___y_2115_ == 0)
{
lean_object* v_fvarId_2116_; lean_object* v_type_2117_; lean_object* v_value_2118_; 
v_fvarId_2116_ = lean_ctor_get(v___y_2114_, 0);
lean_inc(v_fvarId_2116_);
v_type_2117_ = lean_ctor_get(v___y_2114_, 2);
lean_inc_ref(v_type_2117_);
v_value_2118_ = lean_ctor_get(v___y_2114_, 3);
lean_inc(v_value_2118_);
v___y_2053_ = v___y_2095_;
v___y_2054_ = v___y_2097_;
v___y_2055_ = v___y_2098_;
v_decl_2056_ = v___y_2114_;
v_fvarId_2057_ = v_fvarId_2116_;
v_type_2058_ = v_type_2117_;
v_value_2059_ = v_value_2118_;
v___y_2060_ = v___y_2099_;
v___y_2061_ = v___y_2100_;
v___y_2062_ = v___y_2101_;
v___y_2063_ = v___y_2102_;
v___y_2064_ = v___y_2103_;
v___y_2065_ = v___y_2104_;
v___y_2066_ = v___y_2105_;
goto v___jp_2052_;
}
else
{
uint8_t v_tag_2119_; 
lean_dec_ref(v___y_2104_);
lean_dec_ref(v___y_2098_);
lean_dec_ref(v___y_2095_);
lean_dec_ref(v_code_1807_);
v_tag_2119_ = 1;
struct lean_results_1 _res = {v___y_2114_, v_tag_2119_};
return _res;
}
}
else
{
uint8_t v_tag_2120_; 
lean_dec(v_val_2111_);
lean_dec_ref(v___y_2104_);
lean_dec_ref(v___y_2098_);
lean_dec_ref(v___y_2096_);
lean_dec_ref(v___y_2095_);
lean_dec_ref(v_code_1807_);
v_tag_2120_ = 1;
struct lean_results_1 _res = {v___y_2112_, v_tag_2120_};
return _res;
}
}
else
{
lean_inc(v_value_2108_);
lean_inc_ref(v_type_2107_);
lean_inc(v_fvarId_2106_);
lean_dec(v___y_2109_);
v___y_2053_ = v___y_2095_;
v___y_2054_ = v___y_2097_;
v___y_2055_ = v___y_2098_;
v_decl_2056_ = v___y_2096_;
v_fvarId_2057_ = v_fvarId_2106_;
v_type_2058_ = v_type_2107_;
v_value_2059_ = v_value_2108_;
v___y_2060_ = v___y_2099_;
v___y_2061_ = v___y_2100_;
v___y_2062_ = v___y_2101_;
v___y_2063_ = v___y_2102_;
v___y_2064_ = v___y_2103_;
v___y_2065_ = v___y_2104_;
v___y_2066_ = v___y_2105_;
goto v___jp_2052_;
}
}
else
{
uint8_t v_tag_2121_; 
lean_dec_ref(v___y_2104_);
lean_dec_ref(v___y_2098_);
lean_dec_ref(v___y_2096_);
lean_dec_ref(v___y_2095_);
lean_dec_ref(v_code_1807_);
v_tag_2121_ = 1;
struct lean_results_1 _res = {v___y_2109_, v_tag_2121_};
return _res;
}
}
v___jp_2122_:
{
uint8_t v___x_2127_; 
v___x_2127_ = l_Lean_instBEqFVarId_beq(v___y_2123_, v___y_2124_);
lean_dec(v___y_2123_);
if (v___x_2127_ == 0)
{
lean_object* v___x_2128_; uint8_t v_tag_2129_; 
lean_dec_ref(v___y_2125_);
lean_dec_ref(v_code_1807_);
v___x_2128_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2128_, 0, v___y_2124_);
lean_ctor_set(v___x_2128_, 1, v___y_2126_);
v_tag_2129_ = 0;
struct lean_results_1 _res = {v___x_2128_, v_tag_2129_};
return _res;
}
else
{
size_t v___x_2130_; size_t v___x_2131_; uint8_t v___x_2132_; 
v___x_2130_ = lean_ptr_addr(v___y_2125_);
lean_dec_ref(v___y_2125_);
v___x_2131_ = lean_ptr_addr(v___y_2126_);
v___x_2132_ = lean_usize_dec_eq(v___x_2130_, v___x_2131_);
if (v___x_2132_ == 0)
{
lean_object* v___x_2133_; uint8_t v_tag_2134_; 
lean_dec_ref(v_code_1807_);
v___x_2133_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2133_, 0, v___y_2124_);
lean_ctor_set(v___x_2133_, 1, v___y_2126_);
v_tag_2134_ = 0;
struct lean_results_1 _res = {v___x_2133_, v_tag_2134_};
return _res;
}
else
{
uint8_t v_tag_2135_; 
lean_dec_ref(v___y_2126_);
lean_dec(v___y_2124_);
v_tag_2135_ = 0;
struct lean_results_1 _res = {v_code_1807_, v_tag_2135_};
return _res;
}
}
}
v___jp_2136_:
{
lean_object* v___y_2139_; uint8_t v___y_2140_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_2137_);
v___y_2139_ = _res.v0;
v___y_2140_ = _res.v1;
}
if (v___y_2140_ == 0)
{
lean_object* v___x_2141_; uint8_t v_tag_2142_; 
lean_dec(v___y_2139_);
v___x_2141_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_2141_, 0, v___y_2138_);
v_tag_2142_ = 0;
struct lean_results_1 _res = {v___x_2141_, v_tag_2142_};
return _res;
}
else
{
uint8_t v_tag_2143_; 
lean_dec_ref(v___y_2138_);
v_tag_2143_ = 1;
struct lean_results_1 _res = {v___y_2139_, v_tag_2143_};
return _res;
}
}
v___jp_2144_:
{
uint8_t v___x_2154_; 
v___x_2154_ = lean_nat_dec_lt(v___y_2147_, v___y_2146_);
lean_dec(v___y_2147_);
if (v___x_2154_ == 0)
{
lean_dec_ref(v___y_2152_);
lean_dec_ref(v___y_2150_);
lean_dec(v___y_2146_);
v___y_2137_ = v___y_2148_;
v___y_2138_ = v___y_2153_;
goto v___jp_2136_;
}
else
{
lean_object* v___x_2155_; size_t v___x_2156_; size_t v___x_2157_; lean_object* v___y_2158_; uint8_t v___y_2159_; 
v___x_2155_ = lean_box(0);
v___x_2156_ = ((size_t)0ULL);
v___x_2157_ = lean_usize_of_nat(v___y_2146_);
lean_dec(v___y_2146_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10___redArg(v___y_2152_, v___x_2156_, v___x_2157_, v___x_2155_, v___y_2149_, v___y_2151_, v___y_2150_, v___y_2145_);
v___y_2158_ = _res.v0;
v___y_2159_ = _res.v1;
}
lean_dec_ref(v___y_2150_);
lean_dec_ref(v___y_2152_);
if (v___y_2159_ == 0)
{
lean_dec(v___y_2158_);
v___y_2137_ = v___y_2148_;
v___y_2138_ = v___y_2153_;
goto v___jp_2136_;
}
else
{
uint8_t v_tag_2160_; 
lean_dec_ref(v___y_2153_);
v_tag_2160_ = 1;
struct lean_results_1 _res = {v___y_2158_, v_tag_2160_};
return _res;
}
}
}
v___jp_2161_:
{
lean_object* v___x_2166_; lean_object* v___x_2167_; uint8_t v_tag_2168_; 
v___x_2166_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2166_, 0, v___y_2162_);
lean_ctor_set(v___x_2166_, 1, v___y_2165_);
lean_ctor_set(v___x_2166_, 2, v___y_2163_);
lean_ctor_set(v___x_2166_, 3, v___y_2164_);
v___x_2167_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2167_, 0, v___x_2166_);
v_tag_2168_ = 0;
struct lean_results_1 _res = {v___x_2167_, v_tag_2168_};
return _res;
}
v___jp_2169_:
{
lean_object* v___x_2183_; uint8_t v___x_2184_; 
v___x_2183_ = lean_array_get_size(v___y_2176_);
v___x_2184_ = lean_nat_dec_lt(v___y_2172_, v___x_2183_);
if (v___x_2184_ == 0)
{
lean_dec(v___y_2175_);
lean_dec(v___y_2174_);
lean_dec_ref(v___y_2173_);
lean_dec_ref(v___y_2171_);
lean_dec(v___y_2170_);
lean_dec_ref(v_code_1807_);
v___y_2145_ = v___y_2182_;
v___y_2146_ = v___x_2183_;
v___y_2147_ = v___y_2172_;
v___y_2148_ = v___y_2178_;
v___y_2149_ = v___y_2179_;
v___y_2150_ = v___y_2181_;
v___y_2151_ = v___y_2180_;
v___y_2152_ = v___y_2176_;
v___y_2153_ = v___y_2177_;
goto v___jp_2144_;
}
else
{
if (v___x_2184_ == 0)
{
lean_dec(v___y_2175_);
lean_dec(v___y_2174_);
lean_dec_ref(v___y_2173_);
lean_dec_ref(v___y_2171_);
lean_dec(v___y_2170_);
lean_dec_ref(v_code_1807_);
v___y_2145_ = v___y_2182_;
v___y_2146_ = v___x_2183_;
v___y_2147_ = v___y_2172_;
v___y_2148_ = v___y_2178_;
v___y_2149_ = v___y_2179_;
v___y_2150_ = v___y_2181_;
v___y_2151_ = v___y_2180_;
v___y_2152_ = v___y_2176_;
v___y_2153_ = v___y_2177_;
goto v___jp_2144_;
}
else
{
size_t v___x_2185_; size_t v___x_2186_; uint8_t v___x_2187_; 
v___x_2185_ = ((size_t)0ULL);
v___x_2186_ = lean_usize_of_nat(v___x_2183_);
v___x_2187_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__11(v___y_2176_, v___x_2185_, v___x_2186_);
if (v___x_2187_ == 0)
{
lean_dec(v___y_2175_);
lean_dec(v___y_2174_);
lean_dec_ref(v___y_2173_);
lean_dec_ref(v___y_2171_);
lean_dec(v___y_2170_);
lean_dec_ref(v_code_1807_);
v___y_2145_ = v___y_2182_;
v___y_2146_ = v___x_2183_;
v___y_2147_ = v___y_2172_;
v___y_2148_ = v___y_2178_;
v___y_2149_ = v___y_2179_;
v___y_2150_ = v___y_2181_;
v___y_2151_ = v___y_2180_;
v___y_2152_ = v___y_2176_;
v___y_2153_ = v___y_2177_;
goto v___jp_2144_;
}
else
{
lean_object* v___y_2188_; uint8_t v___y_2189_; 
lean_dec_ref(v___y_2181_);
lean_dec(v___y_2172_);
lean_inc(v___y_2175_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(v___y_2175_, v___y_2178_);
v___y_2188_ = _res.v0;
v___y_2189_ = _res.v1;
}
if (v___y_2189_ == 0)
{
size_t v___x_2190_; size_t v___x_2191_; uint8_t v___x_2192_; 
lean_dec(v___y_2188_);
v___x_2190_ = lean_ptr_addr(v___y_2171_);
lean_dec_ref(v___y_2171_);
v___x_2191_ = lean_ptr_addr(v___y_2176_);
v___x_2192_ = lean_usize_dec_eq(v___x_2190_, v___x_2191_);
if (v___x_2192_ == 0)
{
lean_dec_ref(v___y_2173_);
lean_dec(v___y_2170_);
lean_dec_ref(v_code_1807_);
v___y_2162_ = v___y_2174_;
v___y_2163_ = v___y_2175_;
v___y_2164_ = v___y_2176_;
v___y_2165_ = v___y_2177_;
goto v___jp_2161_;
}
else
{
size_t v___x_2193_; size_t v___x_2194_; uint8_t v___x_2195_; 
v___x_2193_ = lean_ptr_addr(v___y_2173_);
lean_dec_ref(v___y_2173_);
v___x_2194_ = lean_ptr_addr(v___y_2177_);
v___x_2195_ = lean_usize_dec_eq(v___x_2193_, v___x_2194_);
if (v___x_2195_ == 0)
{
lean_dec(v___y_2170_);
lean_dec_ref(v_code_1807_);
v___y_2162_ = v___y_2174_;
v___y_2163_ = v___y_2175_;
v___y_2164_ = v___y_2176_;
v___y_2165_ = v___y_2177_;
goto v___jp_2161_;
}
else
{
uint8_t v___x_2196_; 
v___x_2196_ = l_Lean_instBEqFVarId_beq(v___y_2170_, v___y_2175_);
lean_dec(v___y_2170_);
if (v___x_2196_ == 0)
{
lean_dec_ref(v_code_1807_);
v___y_2162_ = v___y_2174_;
v___y_2163_ = v___y_2175_;
v___y_2164_ = v___y_2176_;
v___y_2165_ = v___y_2177_;
goto v___jp_2161_;
}
else
{
uint8_t v_tag_2197_; 
lean_dec_ref(v___y_2177_);
lean_dec_ref(v___y_2176_);
lean_dec(v___y_2175_);
lean_dec(v___y_2174_);
v_tag_2197_ = 0;
struct lean_results_1 _res = {v_code_1807_, v_tag_2197_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2198_; 
lean_dec_ref(v___y_2177_);
lean_dec_ref(v___y_2176_);
lean_dec(v___y_2175_);
lean_dec(v___y_2174_);
lean_dec_ref(v___y_2173_);
lean_dec_ref(v___y_2171_);
lean_dec(v___y_2170_);
lean_dec_ref(v_code_1807_);
v_tag_2198_ = 1;
struct lean_results_1 _res = {v___y_2188_, v_tag_2198_};
return _res;
}
}
}
}
}
v___jp_2199_:
{
lean_object* v___y_2202_; uint8_t v___y_2203_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_2200_);
v___y_2202_ = _res.v0;
v___y_2203_ = _res.v1;
}
if (v___y_2203_ == 0)
{
uint8_t v_tag_2204_; 
lean_dec(v___y_2202_);
v_tag_2204_ = 0;
struct lean_results_1 _res = {v___y_2201_, v_tag_2204_};
return _res;
}
else
{
uint8_t v_tag_2205_; 
lean_dec_ref(v___y_2201_);
v_tag_2205_ = 1;
struct lean_results_1 _res = {v___y_2202_, v_tag_2205_};
return _res;
}
}
v___jp_2206_:
{
uint8_t v___x_2213_; 
v___x_2213_ = lean_nat_dec_lt(v___y_2209_, v___y_2212_);
lean_dec(v___y_2209_);
if (v___x_2213_ == 0)
{
lean_dec(v___y_2212_);
lean_dec_ref(v___y_2211_);
v___y_2200_ = v___y_2207_;
v___y_2201_ = v___y_2208_;
goto v___jp_2199_;
}
else
{
lean_object* v___x_2214_; size_t v___x_2215_; size_t v___x_2216_; lean_object* v___y_2217_; uint8_t v___y_2218_; 
v___x_2214_ = lean_box(0);
v___x_2215_ = ((size_t)0ULL);
v___x_2216_ = lean_usize_of_nat(v___y_2212_);
lean_dec(v___y_2212_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12___redArg(v___y_2211_, v___x_2215_, v___x_2216_, v___x_2214_, v___y_2210_);
v___y_2217_ = _res.v0;
v___y_2218_ = _res.v1;
}
lean_dec_ref(v___y_2211_);
if (v___y_2218_ == 0)
{
lean_dec(v___y_2217_);
v___y_2200_ = v___y_2207_;
v___y_2201_ = v___y_2208_;
goto v___jp_2199_;
}
else
{
uint8_t v_tag_2219_; 
lean_dec_ref(v___y_2208_);
v_tag_2219_ = 1;
struct lean_results_1 _res = {v___y_2217_, v_tag_2219_};
return _res;
}
}
}
v___jp_2220_:
{
switch(lean_ptr_tag(v_code_1807_))
{
case 0:
{
lean_object* v_decl_2228_; lean_object* v_k_2229_; uint8_t v___x_2230_; uint8_t v___x_2231_; lean_object* v___y_2232_; uint8_t v___y_2233_; 
v_decl_2228_ = lean_ctor_get(v_code_1807_, 0);
v_k_2229_ = lean_ctor_get(v_code_1807_, 1);
v___x_2230_ = 0;
v___x_2231_ = 0;
lean_inc_ref(v_decl_2228_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4___redArg(v___x_2230_, v___x_2231_, v_decl_2228_, v___y_2222_, v___y_2225_);
v___y_2232_ = _res.v0;
v___y_2233_ = _res.v1;
}
if (v___y_2233_ == 0)
{
uint8_t v___x_2234_; 
v___x_2234_ = l_Lean_Compiler_LCNF_instBEqLetDecl_beq(v___x_2230_, v_decl_2228_, v___y_2232_);
if (v___x_2234_ == 0)
{
lean_object* v___y_2235_; uint8_t v___y_2236_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v___y_2222_);
v___y_2235_ = _res.v0;
v___y_2236_ = _res.v1;
}
if (v___y_2236_ == 0)
{
lean_dec(v___y_2235_);
lean_inc_ref(v_k_2229_);
lean_inc_ref(v_decl_2228_);
v___y_2095_ = v_decl_2228_;
v___y_2096_ = v___y_2232_;
v___y_2097_ = v___x_2230_;
v___y_2098_ = v_k_2229_;
v___y_2099_ = v___y_2221_;
v___y_2100_ = v___y_2222_;
v___y_2101_ = v___y_2223_;
v___y_2102_ = v___y_2224_;
v___y_2103_ = v___y_2225_;
v___y_2104_ = v___y_2226_;
v___y_2105_ = v___y_2227_;
goto v___jp_2094_;
}
else
{
uint8_t v_tag_2237_; 
lean_dec(v___y_2232_);
lean_dec_ref_known(v_code_1807_, 2);
lean_dec_ref(v___y_2226_);
v_tag_2237_ = 1;
struct lean_results_1 _res = {v___y_2235_, v_tag_2237_};
return _res;
}
}
else
{
lean_inc_ref(v_k_2229_);
lean_inc_ref(v_decl_2228_);
v___y_2095_ = v_decl_2228_;
v___y_2096_ = v___y_2232_;
v___y_2097_ = v___x_2230_;
v___y_2098_ = v_k_2229_;
v___y_2099_ = v___y_2221_;
v___y_2100_ = v___y_2222_;
v___y_2101_ = v___y_2223_;
v___y_2102_ = v___y_2224_;
v___y_2103_ = v___y_2225_;
v___y_2104_ = v___y_2226_;
v___y_2105_ = v___y_2227_;
goto v___jp_2094_;
}
}
else
{
uint8_t v_tag_2238_; 
lean_dec_ref_known(v_code_1807_, 2);
lean_dec_ref(v___y_2226_);
v_tag_2238_ = 1;
struct lean_results_1 _res = {v___y_2232_, v_tag_2238_};
return _res;
}
}
case 3:
{
lean_object* v_fvarId_2239_; lean_object* v_args_2240_; uint8_t v___x_2241_; uint8_t v___x_2242_; lean_object* v___x_2243_; lean_object* v_subst_2244_; lean_object* v___x_2245_; 
v_fvarId_2239_ = lean_ctor_get(v_code_1807_, 0);
v_args_2240_ = lean_ctor_get(v_code_1807_, 1);
v___x_2241_ = 0;
v___x_2242_ = 0;
v___x_2243_ = lean_st_ref_get(v___y_2222_);
v_subst_2244_ = lean_ctor_get(v___x_2243_, 0);
lean_inc_ref(v_subst_2244_);
lean_dec(v___x_2243_);
lean_inc(v_fvarId_2239_);
v___x_2245_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_2244_, v_fvarId_2239_, v___x_2242_);
lean_dec_ref(v_subst_2244_);
if (!lean_is_scalar(v___x_2245_))
{
lean_object* v_fvarId_2246_; lean_object* v___y_2247_; uint8_t v___y_2248_; 
v_fvarId_2246_ = lean_ctor_get(v___x_2245_, 0);
lean_inc(v_fvarId_2246_);
lean_dec_ref_known(v___x_2245_, 1);
lean_inc_ref(v_args_2240_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5___redArg(v___x_2241_, v___x_2242_, v_args_2240_, v___y_2222_);
v___y_2247_ = _res.v0;
v___y_2248_ = _res.v1;
}
if (v___y_2248_ == 0)
{
lean_object* v___y_2249_; uint8_t v___y_2250_; 
lean_inc(v___y_2247_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_inlineJp_x3f(v_fvarId_2246_, v___y_2247_, v___y_2221_, v___y_2222_, v___y_2223_, v___y_2224_, v___y_2225_, v___y_2226_, v___y_2227_);
v___y_2249_ = _res.v0;
v___y_2250_ = _res.v1;
}
if (v___y_2250_ == 0)
{
if (lean_obj_tag(v___y_2249_) == 1)
{
lean_object* v_val_2251_; 
lean_dec(v___y_2247_);
lean_dec(v_fvarId_2246_);
lean_dec_ref_known(v_code_1807_, 2);
v_val_2251_ = lean_ctor_get(v___y_2249_, 0);
lean_inc(v_val_2251_);
lean_dec_ref_known(v___y_2249_, 1);
v_code_1807_ = v_val_2251_;
v_a_1808_ = v___y_2221_;
v_a_1809_ = v___y_2222_;
v_a_1810_ = v___y_2223_;
v_a_1811_ = v___y_2224_;
v_a_1812_ = v___y_2225_;
v_a_1813_ = v___y_2226_;
v_a_1814_ = v___y_2227_;
goto _start;
}
else
{
lean_object* v___y_2254_; uint8_t v___y_2255_; 
lean_dec(v___y_2249_);
lean_dec_ref(v___y_2226_);
lean_inc(v_fvarId_2246_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(v_fvarId_2246_, v___y_2222_);
v___y_2254_ = _res.v0;
v___y_2255_ = _res.v1;
}
if (v___y_2255_ == 0)
{
lean_object* v___x_2256_; lean_object* v___x_2257_; uint8_t v___x_2258_; 
lean_dec(v___y_2254_);
v___x_2256_ = lean_unsigned_to_nat(0u);
v___x_2257_ = lean_array_get_size(v___y_2247_);
v___x_2258_ = lean_nat_dec_lt(v___x_2256_, v___x_2257_);
if (v___x_2258_ == 0)
{
lean_inc_ref(v_args_2240_);
lean_inc(v_fvarId_2239_);
v___y_2123_ = v_fvarId_2239_;
v___y_2124_ = v_fvarId_2246_;
v___y_2125_ = v_args_2240_;
v___y_2126_ = v___y_2247_;
goto v___jp_2122_;
}
else
{
lean_object* v___x_2259_; size_t v___x_2260_; size_t v___x_2261_; lean_object* v___y_2262_; uint8_t v___y_2263_; 
v___x_2259_ = lean_box(0);
v___x_2260_ = ((size_t)0ULL);
v___x_2261_ = lean_usize_of_nat(v___x_2257_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6___redArg(v___y_2247_, v___x_2260_, v___x_2261_, v___x_2259_, v___y_2222_);
v___y_2262_ = _res.v0;
v___y_2263_ = _res.v1;
}
if (v___y_2263_ == 0)
{
lean_dec(v___y_2262_);
lean_inc_ref(v_args_2240_);
lean_inc(v_fvarId_2239_);
v___y_2123_ = v_fvarId_2239_;
v___y_2124_ = v_fvarId_2246_;
v___y_2125_ = v_args_2240_;
v___y_2126_ = v___y_2247_;
goto v___jp_2122_;
}
else
{
uint8_t v_tag_2264_; 
lean_dec(v___y_2247_);
lean_dec(v_fvarId_2246_);
lean_dec_ref_known(v_code_1807_, 2);
v_tag_2264_ = 1;
struct lean_results_1 _res = {v___y_2262_, v_tag_2264_};
return _res;
}
}
}
else
{
uint8_t v_tag_2265_; 
lean_dec(v___y_2247_);
lean_dec(v_fvarId_2246_);
lean_dec_ref_known(v_code_1807_, 2);
v_tag_2265_ = 1;
struct lean_results_1 _res = {v___y_2254_, v_tag_2265_};
return _res;
}
}
}
else
{
uint8_t v_tag_2266_; 
lean_dec(v___y_2247_);
lean_dec(v_fvarId_2246_);
lean_dec_ref_known(v_code_1807_, 2);
lean_dec_ref(v___y_2226_);
v_tag_2266_ = 1;
struct lean_results_1 _res = {v___y_2249_, v_tag_2266_};
return _res;
}
}
else
{
uint8_t v_tag_2267_; 
lean_dec(v_fvarId_2246_);
lean_dec_ref_known(v_code_1807_, 2);
lean_dec_ref(v___y_2226_);
v_tag_2267_ = 1;
struct lean_results_1 _res = {v___y_2247_, v_tag_2267_};
return _res;
}
}
else
{
lean_object* v___y_2268_; uint8_t v___y_2269_; 
lean_dec_ref_known(v_code_1807_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkReturnErased(v___x_2241_, v___y_2224_, v___y_2225_, v___y_2226_, v___y_2227_);
v___y_2268_ = _res.v0;
v___y_2269_ = _res.v1;
}
lean_dec_ref(v___y_2226_);
struct lean_results_1 _res = {v___y_2268_, v___y_2269_};
return _res;
}
}
case 4:
{
lean_object* v_cases_2270_; lean_object* v___y_2271_; uint8_t v___y_2272_; 
v_cases_2270_ = lean_ctor_get(v_code_1807_, 0);
lean_inc_ref(v_cases_2270_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f(v_cases_2270_, v___y_2221_, v___y_2222_, v___y_2223_, v___y_2224_, v___y_2225_, v___y_2226_, v___y_2227_);
v___y_2271_ = _res.v0;
v___y_2272_ = _res.v1;
}
if (v___y_2272_ == 0)
{
if (lean_obj_tag(v___y_2271_) == 1)
{
lean_object* v_val_2273_; uint8_t v_tag_2274_; 
lean_dec_ref_known(v_code_1807_, 1);
lean_dec_ref(v___y_2226_);
v_val_2273_ = lean_ctor_get(v___y_2271_, 0);
lean_inc(v_val_2273_);
lean_dec_ref_known(v___y_2271_, 1);
v_tag_2274_ = 0;
struct lean_results_1 _res = {v_val_2273_, v_tag_2274_};
return _res;
}
else
{
lean_object* v_typeName_2275_; lean_object* v_resultType_2276_; lean_object* v_discr_2277_; lean_object* v_alts_2278_; uint8_t v___x_2279_; uint8_t v___x_2280_; lean_object* v___x_2281_; lean_object* v_subst_2282_; lean_object* v___x_2283_; 
lean_dec(v___y_2271_);
v_typeName_2275_ = lean_ctor_get(v_cases_2270_, 0);
v_resultType_2276_ = lean_ctor_get(v_cases_2270_, 1);
v_discr_2277_ = lean_ctor_get(v_cases_2270_, 2);
v_alts_2278_ = lean_ctor_get(v_cases_2270_, 3);
v___x_2279_ = 0;
v___x_2280_ = 0;
v___x_2281_ = lean_st_ref_get(v___y_2222_);
v_subst_2282_ = lean_ctor_get(v___x_2281_, 0);
lean_inc_ref(v_subst_2282_);
lean_dec(v___x_2281_);
lean_inc(v_discr_2277_);
v___x_2283_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_2282_, v_discr_2277_, v___x_2280_);
lean_dec_ref(v_subst_2282_);
if (!lean_is_scalar(v___x_2283_))
{
lean_object* v_fvarId_2284_; lean_object* v___x_2285_; lean_object* v_subst_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___y_2289_; uint8_t v___y_2290_; 
v_fvarId_2284_ = lean_ctor_get(v___x_2283_, 0);
lean_inc_n(v_fvarId_2284_, 2);
lean_dec_ref_known(v___x_2283_, 1);
v___x_2285_ = lean_st_ref_get(v___y_2222_);
v_subst_2286_ = lean_ctor_get(v___x_2285_, 0);
lean_inc_ref(v_subst_2286_);
lean_dec(v___x_2285_);
lean_inc_ref(v_resultType_2276_);
v___x_2287_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v___x_2279_, v_subst_2286_, v___x_2280_, v_resultType_2276_);
lean_dec_ref(v_subst_2286_);
v___x_2288_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_2278_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Simp_simp_spec__8(v_fvarId_2284_, v___x_2288_, v_alts_2278_, v___y_2221_, v___y_2222_, v___y_2223_, v___y_2224_, v___y_2225_, v___y_2226_, v___y_2227_);
v___y_2289_ = _res.v0;
v___y_2290_ = _res.v1;
}
if (v___y_2290_ == 0)
{
lean_object* v___y_2291_; uint8_t v___y_2292_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_addDefaultAlt(v___y_2289_, v___y_2221_, v___y_2222_, v___y_2223_, v___y_2224_, v___y_2225_, v___y_2226_, v___y_2227_);
v___y_2291_ = _res.v0;
v___y_2292_ = _res.v1;
}
if (v___y_2292_ == 0)
{
lean_object* v___x_2293_; lean_object* v___x_2294_; uint8_t v___x_2295_; 
v___x_2293_ = lean_array_get_size(v___y_2291_);
v___x_2294_ = lean_unsigned_to_nat(1u);
v___x_2295_ = lean_nat_dec_eq(v___x_2293_, v___x_2294_);
if (v___x_2295_ == 0)
{
lean_inc(v_typeName_2275_);
lean_inc_ref(v_resultType_2276_);
lean_inc_ref(v_alts_2278_);
lean_inc(v_discr_2277_);
v___y_2170_ = v_discr_2277_;
v___y_2171_ = v_alts_2278_;
v___y_2172_ = v___x_2288_;
v___y_2173_ = v_resultType_2276_;
v___y_2174_ = v_typeName_2275_;
v___y_2175_ = v_fvarId_2284_;
v___y_2176_ = v___y_2291_;
v___y_2177_ = v___x_2287_;
v___y_2178_ = v___y_2222_;
v___y_2179_ = v___y_2224_;
v___y_2180_ = v___y_2225_;
v___y_2181_ = v___y_2226_;
v___y_2182_ = v___y_2227_;
goto v___jp_2169_;
}
else
{
lean_object* v___x_2296_; 
v___x_2296_ = lean_array_fget_borrowed(v___y_2291_, v___x_2288_);
if (lean_obj_tag(v___x_2296_) == 0)
{
lean_object* v_params_2297_; lean_object* v_code_2298_; lean_object* v___x_2299_; uint8_t v___x_2300_; 
v_params_2297_ = lean_ctor_get(v___x_2296_, 1);
v_code_2298_ = lean_ctor_get(v___x_2296_, 2);
v___x_2299_ = lean_array_get_size(v_params_2297_);
v___x_2300_ = lean_nat_dec_lt(v___x_2288_, v___x_2299_);
if (v___x_2300_ == 0)
{
lean_inc_ref(v_code_2298_);
lean_inc_ref(v_params_2297_);
lean_dec(v___y_2291_);
lean_dec_ref(v___x_2287_);
lean_dec(v_fvarId_2284_);
lean_dec_ref_known(v_code_1807_, 1);
lean_dec_ref(v___y_2226_);
v___y_2207_ = v___y_2222_;
v___y_2208_ = v_code_2298_;
v___y_2209_ = v___x_2288_;
v___y_2210_ = v___y_2225_;
v___y_2211_ = v_params_2297_;
v___y_2212_ = v___x_2299_;
goto v___jp_2206_;
}
else
{
if (v___x_2300_ == 0)
{
lean_inc_ref(v_code_2298_);
lean_inc_ref(v_params_2297_);
lean_dec(v___y_2291_);
lean_dec_ref(v___x_2287_);
lean_dec(v_fvarId_2284_);
lean_dec_ref_known(v_code_1807_, 1);
lean_dec_ref(v___y_2226_);
v___y_2207_ = v___y_2222_;
v___y_2208_ = v_code_2298_;
v___y_2209_ = v___x_2288_;
v___y_2210_ = v___y_2225_;
v___y_2211_ = v_params_2297_;
v___y_2212_ = v___x_2299_;
goto v___jp_2206_;
}
else
{
size_t v___x_2301_; size_t v___x_2302_; lean_object* v___y_2303_; uint8_t v___y_2304_; 
v___x_2301_ = ((size_t)0ULL);
v___x_2302_ = lean_usize_of_nat(v___x_2299_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13___redArg(v_params_2297_, v___x_2301_, v___x_2302_, v___y_2222_);
v___y_2303_ = _res.v0;
v___y_2304_ = _res.v1;
}
if (v___y_2304_ == 0)
{
uint8_t v___x_2305_; 
v___x_2305_ = lean_unbox(v___y_2303_);
lean_dec(v___y_2303_);
if (v___x_2305_ == 0)
{
lean_inc_ref(v_code_2298_);
lean_inc_ref(v_params_2297_);
lean_dec(v___y_2291_);
lean_dec_ref(v___x_2287_);
lean_dec(v_fvarId_2284_);
lean_dec_ref_known(v_code_1807_, 1);
lean_dec_ref(v___y_2226_);
v___y_2207_ = v___y_2222_;
v___y_2208_ = v_code_2298_;
v___y_2209_ = v___x_2288_;
v___y_2210_ = v___y_2225_;
v___y_2211_ = v_params_2297_;
v___y_2212_ = v___x_2299_;
goto v___jp_2206_;
}
else
{
lean_inc(v_typeName_2275_);
lean_inc_ref(v_resultType_2276_);
lean_inc_ref(v_alts_2278_);
lean_inc(v_discr_2277_);
v___y_2170_ = v_discr_2277_;
v___y_2171_ = v_alts_2278_;
v___y_2172_ = v___x_2288_;
v___y_2173_ = v_resultType_2276_;
v___y_2174_ = v_typeName_2275_;
v___y_2175_ = v_fvarId_2284_;
v___y_2176_ = v___y_2291_;
v___y_2177_ = v___x_2287_;
v___y_2178_ = v___y_2222_;
v___y_2179_ = v___y_2224_;
v___y_2180_ = v___y_2225_;
v___y_2181_ = v___y_2226_;
v___y_2182_ = v___y_2227_;
goto v___jp_2169_;
}
}
else
{
uint8_t v_tag_2306_; 
lean_dec(v___y_2291_);
lean_dec_ref(v___x_2287_);
lean_dec(v_fvarId_2284_);
lean_dec_ref_known(v_code_1807_, 1);
lean_dec_ref(v___y_2226_);
v_tag_2306_ = 1;
struct lean_results_1 _res = {v___y_2303_, v_tag_2306_};
return _res;
}
}
}
}
else
{
lean_object* v_code_2307_; uint8_t v_tag_2308_; 
lean_inc_ref(v___x_2296_);
lean_dec(v___y_2291_);
lean_dec_ref(v___x_2287_);
lean_dec(v_fvarId_2284_);
lean_dec_ref_known(v_code_1807_, 1);
lean_dec_ref(v___y_2226_);
v_code_2307_ = lean_ctor_get(v___x_2296_, 0);
lean_inc_ref(v_code_2307_);
lean_dec_ref_known(v___x_2296_, 1);
v_tag_2308_ = 0;
struct lean_results_1 _res = {v_code_2307_, v_tag_2308_};
return _res;
}
}
}
else
{
uint8_t v_tag_2309_; 
lean_dec_ref(v___x_2287_);
lean_dec(v_fvarId_2284_);
lean_dec_ref_known(v_code_1807_, 1);
lean_dec_ref(v___y_2226_);
v_tag_2309_ = 1;
struct lean_results_1 _res = {v___y_2291_, v_tag_2309_};
return _res;
}
}
else
{
uint8_t v_tag_2310_; 
lean_dec_ref(v___x_2287_);
lean_dec(v_fvarId_2284_);
lean_dec_ref_known(v_code_1807_, 1);
lean_dec_ref(v___y_2226_);
v_tag_2310_ = 1;
struct lean_results_1 _res = {v___y_2289_, v_tag_2310_};
return _res;
}
}
else
{
lean_object* v___y_2311_; uint8_t v___y_2312_; 
lean_dec_ref_known(v_code_1807_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkReturnErased(v___x_2279_, v___y_2224_, v___y_2225_, v___y_2226_, v___y_2227_);
v___y_2311_ = _res.v0;
v___y_2312_ = _res.v1;
}
lean_dec_ref(v___y_2226_);
struct lean_results_1 _res = {v___y_2311_, v___y_2312_};
return _res;
}
}
}
else
{
uint8_t v_tag_2313_; 
lean_dec_ref_known(v_code_1807_, 1);
lean_dec_ref(v___y_2226_);
v_tag_2313_ = 1;
struct lean_results_1 _res = {v___y_2271_, v_tag_2313_};
return _res;
}
}
case 5:
{
lean_object* v_fvarId_2314_; uint8_t v___x_2315_; uint8_t v___x_2316_; lean_object* v___x_2317_; lean_object* v_subst_2318_; lean_object* v___x_2319_; 
v_fvarId_2314_ = lean_ctor_get(v_code_1807_, 0);
v___x_2315_ = 0;
v___x_2316_ = 0;
v___x_2317_ = lean_st_ref_get(v___y_2222_);
v_subst_2318_ = lean_ctor_get(v___x_2317_, 0);
lean_inc_ref(v_subst_2318_);
lean_dec(v___x_2317_);
lean_inc(v_fvarId_2314_);
v___x_2319_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_2318_, v_fvarId_2314_, v___x_2316_);
lean_dec_ref(v_subst_2318_);
if (!lean_is_scalar(v___x_2319_))
{
lean_object* v_fvarId_2320_; lean_object* v___y_2321_; uint8_t v___y_2322_; 
lean_dec_ref(v___y_2226_);
v_fvarId_2320_ = lean_ctor_get(v___x_2319_, 0);
lean_inc_n(v_fvarId_2320_, 2);
lean_dec_ref_known(v___x_2319_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(v_fvarId_2320_, v___y_2222_);
v___y_2321_ = _res.v0;
v___y_2322_ = _res.v1;
}
if (v___y_2322_ == 0)
{
uint8_t v___x_2323_; 
lean_dec(v___y_2321_);
v___x_2323_ = l_Lean_instBEqFVarId_beq(v_fvarId_2314_, v_fvarId_2320_);
if (v___x_2323_ == 0)
{
lean_object* v___x_2325_; uint8_t v_isShared_2326_; uint8_t v_isSharedCheck_2331_; 
v_isSharedCheck_2331_ = !lean_is_exclusive(v_code_1807_);
if (v_isSharedCheck_2331_ == 0)
{
lean_object* v_unused_2332_; 
v_unused_2332_ = lean_ctor_get(v_code_1807_, 0);
lean_dec(v_unused_2332_);
v___x_2325_ = v_code_1807_;
v_isShared_2326_ = v_isSharedCheck_2331_;
goto v_resetjp_2324_;
}
else
{
lean_dec(v_code_1807_);
v___x_2325_ = lean_box(0);
v_isShared_2326_ = v_isSharedCheck_2331_;
goto v_resetjp_2324_;
}
v_resetjp_2324_:
{
lean_object* v___x_2328_; 
if (v_isShared_2326_ == 0)
{
lean_ctor_set(v___x_2325_, 0, v_fvarId_2320_);
v___x_2328_ = v___x_2325_;
goto v_reusejp_2327_;
}
else
{
lean_object* v_reuseFailAlloc_2330_; 
v_reuseFailAlloc_2330_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2330_, 0, v_fvarId_2320_);
v___x_2328_ = v_reuseFailAlloc_2330_;
goto v_reusejp_2327_;
}
v_reusejp_2327_:
{
uint8_t v_tag_2329_; 
v_tag_2329_ = 0;
struct lean_results_1 _res = {v___x_2328_, v_tag_2329_};
return _res;
}
}
}
else
{
uint8_t v_tag_2333_; 
lean_dec(v_fvarId_2320_);
v_tag_2333_ = 0;
struct lean_results_1 _res = {v_code_1807_, v_tag_2333_};
return _res;
}
}
else
{
uint8_t v_tag_2334_; 
lean_dec(v_fvarId_2320_);
lean_dec_ref_known(v_code_1807_, 1);
v_tag_2334_ = 1;
struct lean_results_1 _res = {v___y_2321_, v_tag_2334_};
return _res;
}
}
else
{
lean_object* v___y_2335_; uint8_t v___y_2336_; 
lean_dec_ref_known(v_code_1807_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkReturnErased(v___x_2315_, v___y_2224_, v___y_2225_, v___y_2226_, v___y_2227_);
v___y_2335_ = _res.v0;
v___y_2336_ = _res.v1;
}
lean_dec_ref(v___y_2226_);
struct lean_results_1 _res = {v___y_2335_, v___y_2336_};
return _res;
}
}
case 6:
{
lean_object* v_type_2337_; uint8_t v___x_2338_; uint8_t v___x_2339_; lean_object* v___x_2340_; lean_object* v_subst_2341_; lean_object* v___x_2342_; size_t v___x_2343_; size_t v___x_2344_; uint8_t v___x_2345_; 
lean_dec_ref(v___y_2226_);
v_type_2337_ = lean_ctor_get(v_code_1807_, 0);
v___x_2338_ = 0;
v___x_2339_ = 0;
v___x_2340_ = lean_st_ref_get(v___y_2222_);
v_subst_2341_ = lean_ctor_get(v___x_2340_, 0);
lean_inc_ref(v_subst_2341_);
lean_dec(v___x_2340_);
lean_inc_ref(v_type_2337_);
v___x_2342_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v___x_2338_, v_subst_2341_, v___x_2339_, v_type_2337_);
lean_dec_ref(v_subst_2341_);
v___x_2343_ = lean_ptr_addr(v_type_2337_);
v___x_2344_ = lean_ptr_addr(v___x_2342_);
v___x_2345_ = lean_usize_dec_eq(v___x_2343_, v___x_2344_);
if (v___x_2345_ == 0)
{
lean_object* v___x_2347_; uint8_t v_isShared_2348_; uint8_t v_isSharedCheck_2353_; 
v_isSharedCheck_2353_ = !lean_is_exclusive(v_code_1807_);
if (v_isSharedCheck_2353_ == 0)
{
lean_object* v_unused_2354_; 
v_unused_2354_ = lean_ctor_get(v_code_1807_, 0);
lean_dec(v_unused_2354_);
v___x_2347_ = v_code_1807_;
v_isShared_2348_ = v_isSharedCheck_2353_;
goto v_resetjp_2346_;
}
else
{
lean_dec(v_code_1807_);
v___x_2347_ = lean_box(0);
v_isShared_2348_ = v_isSharedCheck_2353_;
goto v_resetjp_2346_;
}
v_resetjp_2346_:
{
lean_object* v___x_2350_; 
if (v_isShared_2348_ == 0)
{
lean_ctor_set(v___x_2347_, 0, v___x_2342_);
v___x_2350_ = v___x_2347_;
goto v_reusejp_2349_;
}
else
{
lean_object* v_reuseFailAlloc_2352_; 
v_reuseFailAlloc_2352_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2352_, 0, v___x_2342_);
v___x_2350_ = v_reuseFailAlloc_2352_;
goto v_reusejp_2349_;
}
v_reusejp_2349_:
{
uint8_t v_tag_2351_; 
v_tag_2351_ = 0;
struct lean_results_1 _res = {v___x_2350_, v_tag_2351_};
return _res;
}
}
}
else
{
uint8_t v_tag_2355_; 
lean_dec_ref(v___x_2342_);
v_tag_2355_ = 0;
struct lean_results_1 _res = {v_code_1807_, v_tag_2355_};
return _res;
}
}
default: 
{
lean_object* v_decl_2356_; lean_object* v_k_2357_; 
v_decl_2356_ = lean_ctor_get(v_code_1807_, 0);
v_k_2357_ = lean_ctor_get(v_code_1807_, 1);
lean_inc_ref(v_k_2357_);
lean_inc_ref(v_decl_2356_);
v_decl_1920_ = v_decl_2356_;
v_k_1921_ = v_k_2357_;
v___y_1922_ = v___y_2221_;
v___y_1923_ = v___y_2222_;
v___y_1924_ = v___y_2223_;
v___y_1925_ = v___y_2224_;
v___y_1926_ = v___y_2225_;
v___y_1927_ = v___y_2226_;
v___y_1928_ = v___y_2227_;
goto v___jp_1919_;
}
}
}
v___jp_2365_:
{
lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___y_2369_; uint8_t v___y_2370_; 
v___x_2366_ = lean_unsigned_to_nat(1u);
v___x_2367_ = lean_nat_add(v_currRecDepth_2359_, v___x_2366_);
lean_dec(v_currRecDepth_2359_);
v___x_2368_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2368_, 0, v_toCold_2358_);
lean_ctor_set(v___x_2368_, 1, v___x_2367_);
lean_ctor_set(v___x_2368_, 2, v_ref_2360_);
lean_ctor_set_uint16(v___x_2368_, sizeof(void*)*3, v_optionFlags_2361_);
lean_ctor_set_uint8(v___x_2368_, sizeof(void*)*3 + 2, v_suppressElabErrors_2362_);
lean_ctor_set_uint8(v___x_2368_, sizeof(void*)*3 + 3, v_checkDeprecated_2363_);
lean_ctor_set_uint8(v___x_2368_, sizeof(void*)*3 + 4, v_isRecordingDeps_2364_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_incVisited___redArg(v_a_1809_);
v___y_2369_ = _res.v0;
v___y_2370_ = _res.v1;
}
if (v___y_2370_ == 0)
{
lean_object* v___x_2371_; lean_object* v_visited_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; lean_object* v___x_2375_; uint8_t v___x_2376_; 
lean_dec(v___y_2369_);
v___x_2371_ = lean_st_ref_get(v_a_1809_);
v_visited_2372_ = lean_ctor_get(v___x_2371_, 4);
lean_inc(v_visited_2372_);
lean_dec(v___x_2371_);
v___x_2373_ = lean_unsigned_to_nat(128u);
v___x_2374_ = lean_nat_mod(v_visited_2372_, v___x_2373_);
lean_dec(v_visited_2372_);
v___x_2375_ = lean_unsigned_to_nat(0u);
v___x_2376_ = lean_nat_dec_eq(v___x_2374_, v___x_2375_);
lean_dec(v___x_2374_);
if (v___x_2376_ == 0)
{
v___y_2221_ = v_a_1808_;
v___y_2222_ = v_a_1809_;
v___y_2223_ = v_a_1810_;
v___y_2224_ = v_a_1811_;
v___y_2225_ = v_a_1812_;
v___y_2226_ = v___x_2368_;
v___y_2227_ = v_a_1814_;
goto v___jp_2220_;
}
else
{
lean_object* v___x_2377_; lean_object* v___y_2378_; uint8_t v___y_2379_; 
v___x_2377_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simp___closed__4));
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_2377_, v___x_2368_, v_a_1814_);
v___y_2378_ = _res.v0;
v___y_2379_ = _res.v1;
}
if (v___y_2379_ == 0)
{
lean_dec(v___y_2378_);
v___y_2221_ = v_a_1808_;
v___y_2222_ = v_a_1809_;
v___y_2223_ = v_a_1810_;
v___y_2224_ = v_a_1811_;
v___y_2225_ = v_a_1812_;
v___y_2226_ = v___x_2368_;
v___y_2227_ = v_a_1814_;
goto v___jp_2220_;
}
else
{
uint8_t v_tag_2380_; 
lean_dec_ref_known(v___x_2368_, 3);
lean_dec_ref(v_code_1807_);
v_tag_2380_ = 1;
struct lean_results_1 _res = {v___y_2378_, v_tag_2380_};
return _res;
}
}
}
else
{
uint8_t v_tag_2381_; 
lean_dec_ref_known(v___x_2368_, 3);
lean_dec_ref(v_code_1807_);
v_tag_2381_ = 1;
struct lean_results_1 _res = {v___y_2369_, v_tag_2381_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpFunDecl(lean_object* v_decl_2388_, lean_object* v_a_2389_, lean_object* v_a_2390_, lean_object* v_a_2391_, lean_object* v_a_2392_, lean_object* v_a_2393_, lean_object* v_a_2394_, lean_object* v_a_2395_){
_start:
{
lean_object* v_params_2397_; lean_object* v_type_2398_; lean_object* v_value_2399_; uint8_t v___x_2400_; uint8_t v___x_2401_; lean_object* v___x_2402_; lean_object* v_subst_2403_; lean_object* v___x_2404_; lean_object* v___y_2405_; uint8_t v___y_2406_; 
v_params_2397_ = lean_ctor_get(v_decl_2388_, 2);
v_type_2398_ = lean_ctor_get(v_decl_2388_, 3);
v_value_2399_ = lean_ctor_get(v_decl_2388_, 4);
v___x_2400_ = 0;
v___x_2401_ = 0;
v___x_2402_ = lean_st_ref_get(v_a_2390_);
v_subst_2403_ = lean_ctor_get(v___x_2402_, 0);
lean_inc_ref(v_subst_2403_);
lean_dec(v___x_2402_);
lean_inc_ref(v_type_2398_);
v___x_2404_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v___x_2400_, v_subst_2403_, v___x_2401_, v_type_2398_);
lean_dec_ref(v_subst_2403_);
lean_inc_ref(v_params_2397_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17(v___x_2400_, v___x_2401_, v_params_2397_, v_a_2389_, v_a_2390_, v_a_2391_, v_a_2392_, v_a_2393_, v_a_2394_, v_a_2395_);
v___y_2405_ = _res.v0;
v___y_2406_ = _res.v1;
}
if (v___y_2406_ == 0)
{
lean_object* v___y_2407_; uint8_t v___y_2408_; 
lean_inc_ref(v_a_2394_);
lean_inc_ref(v_value_2399_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simp(v_value_2399_, v_a_2389_, v_a_2390_, v_a_2391_, v_a_2392_, v_a_2393_, v_a_2394_, v_a_2395_);
v___y_2407_ = _res.v0;
v___y_2408_ = _res.v1;
}
if (v___y_2408_ == 0)
{
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_2400_, v_decl_2388_, v___x_2404_, v___y_2405_, v___y_2407_, v_a_2393_);
}
else
{
uint8_t v_tag_2411_; 
lean_dec(v___y_2405_);
lean_dec_ref(v___x_2404_);
lean_dec_ref(v_decl_2388_);
v_tag_2411_ = 1;
struct lean_results_1 _res = {v___y_2407_, v_tag_2411_};
return _res;
}
}
else
{
uint8_t v_tag_2412_; 
lean_dec_ref(v___x_2404_);
lean_dec_ref(v_decl_2388_);
v_tag_2412_ = 1;
struct lean_results_1 _res = {v___y_2405_, v_tag_2412_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpFunDecl___boxed(lean_object* v_decl_2413_, lean_object* v_a_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_, lean_object* v_a_2419_, lean_object* v_a_2420_, lean_object* v_a_2421_){
_start:
{
lean_object* v_res_2422_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpFunDecl(v_decl_2413_, v_a_2414_, v_a_2415_, v_a_2416_, v_a_2417_, v_a_2418_, v_a_2419_, v_a_2420_);
v_res_2422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2422_, 0, _res.v0);
}
lean_dec(v_a_2420_);
lean_dec_ref(v_a_2419_);
lean_dec(v_a_2418_);
lean_dec_ref(v_a_2417_);
lean_dec_ref(v_a_2416_);
lean_dec(v_a_2415_);
lean_dec_ref(v_a_2414_);
return v_res_2422_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Simp_simp_spec__8___boxed(lean_object* v_fvarId_2423_, lean_object* v_i_2424_, lean_object* v_as_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_, lean_object* v___y_2431_, lean_object* v___y_2432_, lean_object* v___y_2433_){
_start:
{
lean_object* v_res_2434_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Simp_simp_spec__8(v_fvarId_2423_, v_i_2424_, v_as_2425_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_);
v_res_2434_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2434_, 0, _res.v0);
}
lean_dec(v___y_2432_);
lean_dec_ref(v___y_2431_);
lean_dec(v___y_2430_);
lean_dec_ref(v___y_2429_);
lean_dec_ref(v___y_2428_);
lean_dec(v___y_2427_);
lean_dec_ref(v___y_2426_);
return v_res_2434_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f___boxed(lean_object* v_cases_2435_, lean_object* v_a_2436_, lean_object* v_a_2437_, lean_object* v_a_2438_, lean_object* v_a_2439_, lean_object* v_a_2440_, lean_object* v_a_2441_, lean_object* v_a_2442_, lean_object* v_a_2443_){
_start:
{
lean_object* v_res_2444_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f(v_cases_2435_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_, v_a_2440_, v_a_2441_, v_a_2442_);
v_res_2444_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2444_, 0, _res.v0);
}
lean_dec(v_a_2442_);
lean_dec_ref(v_a_2441_);
lean_dec(v_a_2440_);
lean_dec_ref(v_a_2439_);
lean_dec_ref(v_a_2438_);
lean_dec(v_a_2437_);
lean_dec_ref(v_a_2436_);
return v_res_2444_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineApp_x3f___boxed(lean_object* v_letDecl_2445_, lean_object* v_k_2446_, lean_object* v_a_2447_, lean_object* v_a_2448_, lean_object* v_a_2449_, lean_object* v_a_2450_, lean_object* v_a_2451_, lean_object* v_a_2452_, lean_object* v_a_2453_, lean_object* v_a_2454_){
_start:
{
lean_object* v_res_2455_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_inlineApp_x3f(v_letDecl_2445_, v_k_2446_, v_a_2447_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_, v_a_2452_, v_a_2453_);
v_res_2455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2455_, 0, _res.v0);
}
lean_dec(v_a_2453_);
lean_dec_ref(v_a_2452_);
lean_dec(v_a_2451_);
lean_dec_ref(v_a_2450_);
lean_dec_ref(v_a_2449_);
lean_dec(v_a_2448_);
lean_dec_ref(v_a_2447_);
return v_res_2455_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simp___boxed(lean_object* v_code_2456_, lean_object* v_a_2457_, lean_object* v_a_2458_, lean_object* v_a_2459_, lean_object* v_a_2460_, lean_object* v_a_2461_, lean_object* v_a_2462_, lean_object* v_a_2463_, lean_object* v_a_2464_){
_start:
{
lean_object* v_res_2465_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simp(v_code_2456_, v_a_2457_, v_a_2458_, v_a_2459_, v_a_2460_, v_a_2461_, v_a_2462_, v_a_2463_);
v_res_2465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2465_, 0, _res.v0);
}
lean_dec(v_a_2463_);
lean_dec(v_a_2461_);
lean_dec_ref(v_a_2460_);
lean_dec_ref(v_a_2459_);
lean_dec(v_a_2458_);
lean_dec_ref(v_a_2457_);
return v_res_2465_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4(uint8_t v_pu_2466_, uint8_t v_t_2467_, lean_object* v_decl_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_, lean_object* v___y_2473_, lean_object* v___y_2474_, lean_object* v___y_2475_){
_start:
{
return l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4___redArg(v_pu_2466_, v_t_2467_, v_decl_2468_, v___y_2470_, v___y_2473_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4___boxed(lean_object* v_pu_2479_, lean_object* v_t_2480_, lean_object* v_decl_2481_, lean_object* v___y_2482_, lean_object* v___y_2483_, lean_object* v___y_2484_, lean_object* v___y_2485_, lean_object* v___y_2486_, lean_object* v___y_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_){
_start:
{
uint8_t v_pu_boxed_2490_; uint8_t v_t_boxed_2491_; lean_object* v_res_2492_; 
v_pu_boxed_2490_ = lean_unbox(v_pu_2479_);
v_t_boxed_2491_ = lean_unbox(v_t_2480_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_Simp_simp_spec__4(v_pu_boxed_2490_, v_t_boxed_2491_, v_decl_2481_, v___y_2482_, v___y_2483_, v___y_2484_, v___y_2485_, v___y_2486_, v___y_2487_, v___y_2488_);
v_res_2492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2492_, 0, _res.v0);
}
lean_dec(v___y_2488_);
lean_dec_ref(v___y_2487_);
lean_dec(v___y_2486_);
lean_dec_ref(v___y_2485_);
lean_dec_ref(v___y_2484_);
lean_dec(v___y_2483_);
lean_dec_ref(v___y_2482_);
return v_res_2492_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5(uint8_t v_pu_2493_, uint8_t v_t_2494_, lean_object* v_args_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_){
_start:
{
return l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5___redArg(v_pu_2493_, v_t_2494_, v_args_2495_, v___y_2497_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5___boxed(lean_object* v_pu_2506_, lean_object* v_t_2507_, lean_object* v_args_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_){
_start:
{
uint8_t v_pu_boxed_2517_; uint8_t v_t_boxed_2518_; lean_object* v_res_2519_; 
v_pu_boxed_2517_ = lean_unbox(v_pu_2506_);
v_t_boxed_2518_ = lean_unbox(v_t_2507_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_Simp_simp_spec__5(v_pu_boxed_2517_, v_t_boxed_2518_, v_args_2508_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, v___y_2515_);
v_res_2519_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2519_, 0, _res.v0);
}
lean_dec(v___y_2515_);
lean_dec_ref(v___y_2514_);
lean_dec(v___y_2513_);
lean_dec_ref(v___y_2512_);
lean_dec_ref(v___y_2511_);
lean_dec(v___y_2510_);
lean_dec_ref(v___y_2509_);
return v_res_2519_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__0(lean_object* v_inst_2520_, lean_object* v_R_2521_, lean_object* v_a_2522_, lean_object* v_b_2523_){
_start:
{
lean_object* v___x_2524_; 
v___x_2524_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__0___redArg(v_a_2522_, v_b_2523_);
return v___x_2524_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1(lean_object* v_00_u03b2_2525_, lean_object* v_x_2526_, lean_object* v_x_2527_, lean_object* v_x_2528_){
_start:
{
lean_object* v___x_2529_; 
v___x_2529_ = l_Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1___redArg(v_x_2526_, v_x_2527_, v_x_2528_);
return v___x_2529_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6(lean_object* v_as_2530_, size_t v_i_2531_, size_t v_stop_2532_, lean_object* v_b_2533_, lean_object* v___y_2534_, lean_object* v___y_2535_, lean_object* v___y_2536_, lean_object* v___y_2537_, lean_object* v___y_2538_, lean_object* v___y_2539_, lean_object* v___y_2540_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6___redArg(v_as_2530_, v_i_2531_, v_stop_2532_, v_b_2533_, v___y_2535_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6___boxed(lean_object* v_as_2544_, lean_object* v_i_2545_, lean_object* v_stop_2546_, lean_object* v_b_2547_, lean_object* v___y_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_){
_start:
{
size_t v_i_boxed_2556_; size_t v_stop_boxed_2557_; lean_object* v_res_2558_; 
v_i_boxed_2556_ = lean_unbox_usize(v_i_2545_);
lean_dec(v_i_2545_);
v_stop_boxed_2557_ = lean_unbox_usize(v_stop_2546_);
lean_dec(v_stop_2546_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__6(v_as_2544_, v_i_boxed_2556_, v_stop_boxed_2557_, v_b_2547_, v___y_2548_, v___y_2549_, v___y_2550_, v___y_2551_, v___y_2552_, v___y_2553_, v___y_2554_);
v_res_2558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2558_, 0, _res.v0);
}
lean_dec(v___y_2554_);
lean_dec_ref(v___y_2553_);
lean_dec(v___y_2552_);
lean_dec_ref(v___y_2551_);
lean_dec_ref(v___y_2550_);
lean_dec(v___y_2549_);
lean_dec_ref(v___y_2548_);
lean_dec_ref(v_as_2544_);
return v_res_2558_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7(lean_object* v_as_2559_, size_t v_i_2560_, size_t v_stop_2561_, lean_object* v___y_2562_, lean_object* v___y_2563_, lean_object* v___y_2564_, lean_object* v___y_2565_, lean_object* v___y_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7___redArg(v_as_2559_, v_i_2560_, v_stop_2561_, v___y_2568_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7___boxed(lean_object* v_as_2572_, lean_object* v_i_2573_, lean_object* v_stop_2574_, lean_object* v___y_2575_, lean_object* v___y_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_, lean_object* v___y_2581_, lean_object* v___y_2582_){
_start:
{
size_t v_i_boxed_2583_; size_t v_stop_boxed_2584_; lean_object* v_res_2585_; 
v_i_boxed_2583_ = lean_unbox_usize(v_i_2573_);
lean_dec(v_i_2573_);
v_stop_boxed_2584_ = lean_unbox_usize(v_stop_2574_);
lean_dec(v_stop_2574_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__7(v_as_2572_, v_i_boxed_2583_, v_stop_boxed_2584_, v___y_2575_, v___y_2576_, v___y_2577_, v___y_2578_, v___y_2579_, v___y_2580_, v___y_2581_);
v_res_2585_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2585_, 0, _res.v0);
}
lean_dec(v___y_2581_);
lean_dec_ref(v___y_2580_);
lean_dec(v___y_2579_);
lean_dec_ref(v___y_2578_);
lean_dec_ref(v___y_2577_);
lean_dec(v___y_2576_);
lean_dec_ref(v___y_2575_);
lean_dec_ref(v_as_2572_);
return v_res_2585_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9(lean_object* v_as_2586_, size_t v_i_2587_, size_t v_stop_2588_, lean_object* v_b_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_, lean_object* v___y_2592_, lean_object* v___y_2593_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9___redArg(v_as_2586_, v_i_2587_, v_stop_2588_, v_b_2589_, v___y_2591_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9___boxed(lean_object* v_as_2597_, lean_object* v_i_2598_, lean_object* v_stop_2599_, lean_object* v_b_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_, lean_object* v___y_2605_){
_start:
{
size_t v_i_boxed_2606_; size_t v_stop_boxed_2607_; lean_object* v_res_2608_; 
v_i_boxed_2606_ = lean_unbox_usize(v_i_2598_);
lean_dec(v_i_2598_);
v_stop_boxed_2607_ = lean_unbox_usize(v_stop_2599_);
lean_dec(v_stop_2599_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__9(v_as_2597_, v_i_boxed_2606_, v_stop_boxed_2607_, v_b_2600_, v___y_2601_, v___y_2602_, v___y_2603_, v___y_2604_);
v_res_2608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2608_, 0, _res.v0);
}
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2603_);
lean_dec(v___y_2602_);
lean_dec_ref(v___y_2601_);
lean_dec_ref(v_as_2597_);
return v_res_2608_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10(lean_object* v_as_2609_, size_t v_i_2610_, size_t v_stop_2611_, lean_object* v_b_2612_, lean_object* v___y_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10___redArg(v_as_2609_, v_i_2610_, v_stop_2611_, v_b_2612_, v___y_2616_, v___y_2617_, v___y_2618_, v___y_2619_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10___boxed(lean_object* v_as_2623_, lean_object* v_i_2624_, lean_object* v_stop_2625_, lean_object* v_b_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_){
_start:
{
size_t v_i_boxed_2635_; size_t v_stop_boxed_2636_; lean_object* v_res_2637_; 
v_i_boxed_2635_ = lean_unbox_usize(v_i_2624_);
lean_dec(v_i_2624_);
v_stop_boxed_2636_ = lean_unbox_usize(v_stop_2625_);
lean_dec(v_stop_2625_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__10(v_as_2623_, v_i_boxed_2635_, v_stop_boxed_2636_, v_b_2626_, v___y_2627_, v___y_2628_, v___y_2629_, v___y_2630_, v___y_2631_, v___y_2632_, v___y_2633_);
v_res_2637_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2637_, 0, _res.v0);
}
lean_dec(v___y_2633_);
lean_dec_ref(v___y_2632_);
lean_dec(v___y_2631_);
lean_dec_ref(v___y_2630_);
lean_dec_ref(v___y_2629_);
lean_dec(v___y_2628_);
lean_dec_ref(v___y_2627_);
lean_dec_ref(v_as_2623_);
return v_res_2637_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12(lean_object* v_as_2638_, size_t v_i_2639_, size_t v_stop_2640_, lean_object* v_b_2641_, lean_object* v___y_2642_, lean_object* v___y_2643_, lean_object* v___y_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12___redArg(v_as_2638_, v_i_2639_, v_stop_2640_, v_b_2641_, v___y_2646_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12___boxed(lean_object* v_as_2652_, lean_object* v_i_2653_, lean_object* v_stop_2654_, lean_object* v_b_2655_, lean_object* v___y_2656_, lean_object* v___y_2657_, lean_object* v___y_2658_, lean_object* v___y_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_){
_start:
{
size_t v_i_boxed_2664_; size_t v_stop_boxed_2665_; lean_object* v_res_2666_; 
v_i_boxed_2664_ = lean_unbox_usize(v_i_2653_);
lean_dec(v_i_2653_);
v_stop_boxed_2665_ = lean_unbox_usize(v_stop_2654_);
lean_dec(v_stop_2654_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_simp_spec__12(v_as_2652_, v_i_boxed_2664_, v_stop_boxed_2665_, v_b_2655_, v___y_2656_, v___y_2657_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_, v___y_2662_);
v_res_2666_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2666_, 0, _res.v0);
}
lean_dec(v___y_2662_);
lean_dec_ref(v___y_2661_);
lean_dec(v___y_2660_);
lean_dec_ref(v___y_2659_);
lean_dec_ref(v___y_2658_);
lean_dec(v___y_2657_);
lean_dec_ref(v___y_2656_);
lean_dec_ref(v_as_2652_);
return v_res_2666_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13(lean_object* v_as_2667_, size_t v_i_2668_, size_t v_stop_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_, lean_object* v___y_2672_, lean_object* v___y_2673_, lean_object* v___y_2674_, lean_object* v___y_2675_, lean_object* v___y_2676_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13___redArg(v_as_2667_, v_i_2668_, v_stop_2669_, v___y_2671_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13___boxed(lean_object* v_as_2680_, lean_object* v_i_2681_, lean_object* v_stop_2682_, lean_object* v___y_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_, lean_object* v___y_2689_, lean_object* v___y_2690_){
_start:
{
size_t v_i_boxed_2691_; size_t v_stop_boxed_2692_; lean_object* v_res_2693_; 
v_i_boxed_2691_ = lean_unbox_usize(v_i_2681_);
lean_dec(v_i_2681_);
v_stop_boxed_2692_ = lean_unbox_usize(v_stop_2682_);
lean_dec(v_stop_2682_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_Simp_simp_spec__13(v_as_2680_, v_i_boxed_2691_, v_stop_boxed_2692_, v___y_2683_, v___y_2684_, v___y_2685_, v___y_2686_, v___y_2687_, v___y_2688_, v___y_2689_);
v_res_2693_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2693_, 0, _res.v0);
}
lean_dec(v___y_2689_);
lean_dec_ref(v___y_2688_);
lean_dec(v___y_2687_);
lean_dec_ref(v___y_2686_);
lean_dec_ref(v___y_2685_);
lean_dec(v___y_2684_);
lean_dec_ref(v___y_2683_);
lean_dec_ref(v_as_2680_);
return v_res_2693_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15(lean_object* v_as_2694_, size_t v_sz_2695_, size_t v_i_2696_, lean_object* v_b_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_, lean_object* v___y_2704_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15___redArg(v_as_2694_, v_sz_2695_, v_i_2696_, v_b_2697_, v___y_2699_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15___boxed(lean_object* v_as_2708_, lean_object* v_sz_2709_, lean_object* v_i_2710_, lean_object* v_b_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_, lean_object* v___y_2717_, lean_object* v___y_2718_, lean_object* v___y_2719_){
_start:
{
size_t v_sz_boxed_2720_; size_t v_i_boxed_2721_; lean_object* v_res_2722_; 
v_sz_boxed_2720_ = lean_unbox_usize(v_sz_2709_);
lean_dec(v_sz_2709_);
v_i_boxed_2721_ = lean_unbox_usize(v_i_2710_);
lean_dec(v_i_2710_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_simpCasesOnCtor_x3f_spec__15(v_as_2708_, v_sz_boxed_2720_, v_i_boxed_2721_, v_b_2711_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_, v___y_2717_, v___y_2718_);
v_res_2722_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2722_, 0, _res.v0);
}
lean_dec(v___y_2718_);
lean_dec_ref(v___y_2717_);
lean_dec(v___y_2716_);
lean_dec_ref(v___y_2715_);
lean_dec_ref(v___y_2714_);
lean_dec(v___y_2713_);
lean_dec_ref(v___y_2712_);
lean_dec_ref(v_as_2708_);
return v_res_2722_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1(lean_object* v_00_u03b2_2723_, lean_object* v_x_2724_, size_t v_x_2725_, size_t v_x_2726_, lean_object* v_x_2727_, lean_object* v_x_2728_){
_start:
{
lean_object* v___x_2729_; 
v___x_2729_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___redArg(v_x_2724_, v_x_2725_, v_x_2726_, v_x_2727_, v_x_2728_);
return v___x_2729_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1___boxed(lean_object* v_00_u03b2_2730_, lean_object* v_x_2731_, lean_object* v_x_2732_, lean_object* v_x_2733_, lean_object* v_x_2734_, lean_object* v_x_2735_){
_start:
{
size_t v_x_41688__boxed_2736_; size_t v_x_41689__boxed_2737_; lean_object* v_res_2738_; 
v_x_41688__boxed_2736_ = lean_unbox_usize(v_x_2732_);
lean_dec(v_x_2732_);
v_x_41689__boxed_2737_ = lean_unbox_usize(v_x_2733_);
lean_dec(v_x_2733_);
v_res_2738_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1(v_00_u03b2_2730_, v_x_2731_, v_x_41688__boxed_2736_, v_x_41689__boxed_2737_, v_x_2734_, v_x_2735_);
return v_res_2738_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18(uint8_t v_pu_2739_, uint8_t v_t_2740_, lean_object* v_i_2741_, lean_object* v_as_2742_, lean_object* v___y_2743_, lean_object* v___y_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_, lean_object* v___y_2748_, lean_object* v___y_2749_){
_start:
{
return l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18___redArg(v_pu_2739_, v_t_2740_, v_i_2741_, v_as_2742_, v___y_2744_, v___y_2747_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18___boxed(lean_object* v_pu_2753_, lean_object* v_t_2754_, lean_object* v_i_2755_, lean_object* v_as_2756_, lean_object* v___y_2757_, lean_object* v___y_2758_, lean_object* v___y_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_, lean_object* v___y_2762_, lean_object* v___y_2763_, lean_object* v___y_2764_){
_start:
{
uint8_t v_pu_boxed_2765_; uint8_t v_t_boxed_2766_; lean_object* v_res_2767_; 
v_pu_boxed_2765_ = lean_unbox(v_pu_2753_);
v_t_boxed_2766_ = lean_unbox(v_t_2754_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_Simp_simpFunDecl_spec__17_spec__18(v_pu_boxed_2765_, v_t_boxed_2766_, v_i_2755_, v_as_2756_, v___y_2757_, v___y_2758_, v___y_2759_, v___y_2760_, v___y_2761_, v___y_2762_, v___y_2763_);
v_res_2767_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2767_, 0, _res.v0);
}
lean_dec(v___y_2763_);
lean_dec_ref(v___y_2762_);
lean_dec(v___y_2761_);
lean_dec_ref(v___y_2760_);
lean_dec_ref(v___y_2759_);
lean_dec(v___y_2758_);
lean_dec_ref(v___y_2757_);
return v_res_2767_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8(lean_object* v_00_u03b2_2768_, lean_object* v_n_2769_, lean_object* v_k_2770_, lean_object* v_v_2771_){
_start:
{
lean_object* v___x_2772_; 
v___x_2772_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8___redArg(v_n_2769_, v_k_2770_, v_v_2771_);
return v___x_2772_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9(lean_object* v_00_u03b2_2773_, size_t v_depth_2774_, lean_object* v_keys_2775_, lean_object* v_vals_2776_, lean_object* v_heq_2777_, lean_object* v_i_2778_, lean_object* v_entries_2779_){
_start:
{
lean_object* v___x_2780_; 
v___x_2780_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9___redArg(v_depth_2774_, v_keys_2775_, v_vals_2776_, v_i_2778_, v_entries_2779_);
return v___x_2780_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9___boxed(lean_object* v_00_u03b2_2781_, lean_object* v_depth_2782_, lean_object* v_keys_2783_, lean_object* v_vals_2784_, lean_object* v_heq_2785_, lean_object* v_i_2786_, lean_object* v_entries_2787_){
_start:
{
size_t v_depth_boxed_2788_; lean_object* v_res_2789_; 
v_depth_boxed_2788_ = lean_unbox_usize(v_depth_2782_);
lean_dec(v_depth_2782_);
v_res_2789_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__9(v_00_u03b2_2781_, v_depth_boxed_2788_, v_keys_2783_, v_vals_2784_, v_heq_2785_, v_i_2786_, v_entries_2787_);
lean_dec_ref(v_vals_2784_);
lean_dec_ref(v_keys_2783_);
return v_res_2789_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8_spec__19(lean_object* v_00_u03b2_2790_, lean_object* v_x_2791_, lean_object* v_x_2792_, lean_object* v_x_2793_, lean_object* v_x_2794_){
_start:
{
lean_object* v___x_2795_; 
v___x_2795_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Compiler_LCNF_Simp_inlineApp_x3f_spec__1_spec__1_spec__8_spec__19___redArg(v_x_2791_, v_x_2792_, v_x_2793_, v_x_2794_);
return v___x_2795_;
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
