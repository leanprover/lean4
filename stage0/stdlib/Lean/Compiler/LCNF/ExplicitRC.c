// Lean compiler output
// Module: Lean.Compiler.LCNF.ExplicitRC
// Imports: public import Lean.Compiler.LCNF.CompilerM public import Lean.Compiler.LCNF.PassManager import Lean.Compiler.LCNF.PhaseExt import Lean.Compiler.LCNF.PrettyPrinter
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
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_instBEqFVarId_beq___boxed(lean_object*, lean_object*);
lean_object* l_Lean_instHashableFVarId_hash___boxed(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_instBEqArg_beq___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
uint8_t l_Lean_Compiler_LCNF_CtorInfo_isRef(lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Raw_instForInSigmaOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
extern lean_object* l_Lean_instEmptyCollectionFVarIdHashSet;
extern lean_object* l_Lean_instInhabitedFVarIdHashSet;
lean_object* lean_st_mk_ref(lean_object*);
uint8_t l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(lean_object*);
uint8_t l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(lean_object*);
uint8_t l_Lean_Compiler_LCNF_LetValue_isPersistent(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedSignature_default___redArg();
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedFunDecl_default__1___redArg();
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
lean_object* l_List_foldl___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__2(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 83, .m_capacity = 83, .m_length = 82, .m_data = "_private.Lean.Compiler.LCNF.ExplicitRC.0.Lean.Compiler.LCNF.collectResetTargets.go"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Lean.Compiler.LCNF.ExplicitRC"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets(lean_object*);
static const lean_ctor_object l_Lean_Compiler_LCNF_instInhabitedVarInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Compiler_LCNF_instInhabitedVarInfo_default___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_instInhabitedVarInfo_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_instInhabitedVarInfo_default = (const lean_object*)&l_Lean_Compiler_LCNF_instInhabitedVarInfo_default___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_instInhabitedVarInfo = (const lean_object*)&l_Lean_Compiler_LCNF_instInhabitedVarInfo_default___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__1;
static lean_once_cell_t l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_instInhabitedLiveVars;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__0_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__1_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__2_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__3_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__4_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__5_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__6_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__0_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__1_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__7 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__7_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__7_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__2_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__3_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__4_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__5_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__8 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__8_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__8_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__6_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqFVarId_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instHashableFVarId_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___lam__0, .m_arity = 5, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11_value)} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__12 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__12_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DHashMap_Raw_instForInSigmaOfMonad___redArg___lam__2, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9_value)} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__13 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__13_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___lam__1, .m_arity = 5, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__12_value)} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__14 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__14_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_erase(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_insertBorrow(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_insertLive(lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default = (const lean_object*)&l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default___closed__1_value;
LEAN_EXPORT const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_instInhabitedDerivedValInfo = (const lean_object*)&l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default___closed__1_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Array"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "getInternal"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "get!Internal"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "uget"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2_spec__4(lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Std.Data.DTreeMap.Internal.Queries"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Std.DTreeMap.Internal.Impl.Const.get!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Key is not present in map"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "_private.Lean.Compiler.LCNF.ExplicitRC.0.Lean.Compiler.LCNF.useLetValue"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__0_value;
static const lean_array_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__1_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__1_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__1_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0;
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Compiler.LCNF.Basic"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateLetImp"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__1_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "ugetBorrowed"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__3_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "get!InternalBorrowed"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__4_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(91, 223, 205, 20, 178, 155, 84, 168)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__5_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "getInternalBorrowed"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__6_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__6_value),LEAN_SCALAR_PTR_LITERAL(109, 149, 133, 58, 23, 222, 178, 51)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__7 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__7_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__8 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__8_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__9 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__9_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__10 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__10_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "_private.Lean.Compiler.LCNF.ExplicitRC.0.Lean.Compiler.LCNF.LetDecl.explicitRc"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__12 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__12_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4_spec__7(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 76, .m_capacity = 76, .m_length = 75, .m_data = "_private.Lean.Compiler.LCNF.ExplicitRC.0.Lean.Compiler.LCNF.Code.explicitRc"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_runExplicitRc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runExplicitRc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_explicitRc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "explicitRc"};
static const lean_object* l_Lean_Compiler_LCNF_explicitRc___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_explicitRc___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_explicitRc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_explicitRc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(9, 173, 65, 140, 38, 197, 53, 106)}};
static const lean_object* l_Lean_Compiler_LCNF_explicitRc___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_explicitRc___closed__1_value;
static const lean_closure_object l_Lean_Compiler_LCNF_explicitRc___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_explicitRc___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_explicitRc___closed__2_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_explicitRc___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_explicitRc___closed__3;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_explicitRc;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_explicitRc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(31, 132, 102, 171, 122, 154, 149, 18)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ExplicitRC"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(87, 164, 3, 212, 141, 65, 76, 246)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(234, 211, 142, 143, 107, 33, 215, 207)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(107, 250, 223, 192, 104, 128, 184, 149)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(141, 253, 97, 148, 179, 46, 109, 198)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(184, 97, 91, 211, 31, 209, 125, 32)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(245, 202, 70, 178, 192, 164, 153, 156)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(8, 238, 44, 6, 75, 144, 17, 52)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 123, 124, 125, 95, 169, 195, 145)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(143, 99, 255, 139, 23, 91, 187, 231)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(226, 146, 98, 9, 226, 177, 155, 125)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(152, 80, 138, 101, 161, 95, 63, 48)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__2(lean_object* v_msg_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = l_Lean_instInhabitedFVarIdHashSet;
v___x_3_ = lean_panic_fn_borrowed(v___x_2_, v_msg_1_);
return v___x_3_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(lean_object* v_a_4_, lean_object* v_x_5_){
_start:
{
if (!lean_is_scalar(v_x_5_))
{
lean_object* v_key_7_; lean_object* v_tail_8_; uint8_t v___x_9_; 
v_key_7_ = lean_ctor_get(v_x_5_, 0);
v_tail_8_ = lean_ctor_get(v_x_5_, 2);
v___x_9_ = l_Lean_instBEqFVarId_beq(v_key_7_, v_a_4_);
if (v___x_9_ == 0)
{
v_x_5_ = v_tail_8_;
goto _start;
}
else
{
return v___x_9_;
}
}
else
{
uint8_t v___x_6_; 
v___x_6_ = 0;
return v___x_6_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg___boxed(lean_object* v_a_11_, lean_object* v_x_12_){
_start:
{
uint8_t v_res_13_; lean_object* v_r_14_; 
v_res_13_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_11_, v_x_12_);
lean_dec(v_x_12_);
lean_dec(v_a_11_);
v_r_14_ = lean_box(v_res_13_);
return v_r_14_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3_spec__5___redArg(lean_object* v_x_15_, lean_object* v_x_16_){
_start:
{
if (!lean_is_scalar(v_x_16_))
{
lean_object* v_key_17_; lean_object* v_value_18_; lean_object* v_tail_19_; lean_object* v___x_21_; uint8_t v_isShared_22_; uint8_t v_isSharedCheck_42_; 
v_key_17_ = lean_ctor_get(v_x_16_, 0);
v_value_18_ = lean_ctor_get(v_x_16_, 1);
v_tail_19_ = lean_ctor_get(v_x_16_, 2);
v_isSharedCheck_42_ = !lean_is_exclusive(v_x_16_);
if (v_isSharedCheck_42_ == 0)
{
v___x_21_ = v_x_16_;
v_isShared_22_ = v_isSharedCheck_42_;
goto v_resetjp_20_;
}
else
{
lean_inc(v_tail_19_);
lean_inc(v_value_18_);
lean_inc(v_key_17_);
lean_dec(v_x_16_);
v___x_21_ = lean_box(0);
v_isShared_22_ = v_isSharedCheck_42_;
goto v_resetjp_20_;
}
v_resetjp_20_:
{
lean_object* v___x_23_; uint64_t v___x_24_; uint64_t v___x_25_; uint64_t v___x_26_; uint64_t v_fold_27_; uint64_t v___x_28_; uint64_t v___x_29_; uint64_t v___x_30_; size_t v___x_31_; size_t v___x_32_; size_t v___x_33_; size_t v___x_34_; size_t v___x_35_; lean_object* v___x_36_; lean_object* v___x_38_; 
v___x_23_ = lean_array_get_size(v_x_15_);
v___x_24_ = l_Lean_instHashableFVarId_hash(v_key_17_);
v___x_25_ = 32ULL;
v___x_26_ = lean_uint64_shift_right(v___x_24_, v___x_25_);
v_fold_27_ = lean_uint64_xor(v___x_24_, v___x_26_);
v___x_28_ = 16ULL;
v___x_29_ = lean_uint64_shift_right(v_fold_27_, v___x_28_);
v___x_30_ = lean_uint64_xor(v_fold_27_, v___x_29_);
v___x_31_ = lean_uint64_to_usize(v___x_30_);
v___x_32_ = lean_usize_of_nat(v___x_23_);
v___x_33_ = ((size_t)1ULL);
v___x_34_ = lean_usize_sub(v___x_32_, v___x_33_);
v___x_35_ = lean_usize_land(v___x_31_, v___x_34_);
v___x_36_ = lean_array_uget_borrowed(v_x_15_, v___x_35_);
lean_inc(v___x_36_);
if (v_isShared_22_ == 0)
{
lean_ctor_set(v___x_21_, 2, v___x_36_);
v___x_38_ = v___x_21_;
goto v_reusejp_37_;
}
else
{
lean_object* v_reuseFailAlloc_41_; 
v_reuseFailAlloc_41_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_41_, 0, v_key_17_);
lean_ctor_set(v_reuseFailAlloc_41_, 1, v_value_18_);
lean_ctor_set(v_reuseFailAlloc_41_, 2, v___x_36_);
v___x_38_ = v_reuseFailAlloc_41_;
goto v_reusejp_37_;
}
v_reusejp_37_:
{
lean_object* v___x_39_; 
v___x_39_ = lean_array_uset(v_x_15_, v___x_35_, v___x_38_);
v_x_15_ = v___x_39_;
v_x_16_ = v_tail_19_;
goto _start;
}
}
}
else
{
return v_x_15_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3___redArg(lean_object* v_i_43_, lean_object* v_source_44_, lean_object* v_target_45_){
_start:
{
lean_object* v___x_46_; uint8_t v___x_47_; 
v___x_46_ = lean_array_get_size(v_source_44_);
v___x_47_ = lean_nat_dec_lt(v_i_43_, v___x_46_);
if (v___x_47_ == 0)
{
lean_dec_ref(v_source_44_);
lean_dec(v_i_43_);
return v_target_45_;
}
else
{
lean_object* v_xs_48_; lean_object* v_es_49_; lean_object* v___x_50_; lean_object* v_source_51_; lean_object* v_target_52_; lean_object* v___x_53_; lean_object* v___x_54_; 
v_xs_48_ = lean_ensure_exclusive_array(v_source_44_);
v_es_49_ = lean_array_fget_borrowed(v_xs_48_, v_i_43_);
v___x_50_ = lean_box(0);
v_source_51_ = lean_array_fset_exclusive_no_dec(v_xs_48_, v_i_43_, v___x_50_);
v_target_52_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3_spec__5___redArg(v_target_45_, v_es_49_);
v___x_53_ = lean_unsigned_to_nat(1u);
v___x_54_ = lean_nat_add(v_i_43_, v___x_53_);
lean_dec(v_i_43_);
v_i_43_ = v___x_54_;
v_source_44_ = v_source_51_;
v_target_45_ = v_target_52_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1___redArg(lean_object* v_data_56_){
_start:
{
lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v_nbuckets_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_57_ = lean_array_get_size(v_data_56_);
v___x_58_ = lean_unsigned_to_nat(2u);
v_nbuckets_59_ = lean_nat_mul(v___x_57_, v___x_58_);
v___x_60_ = lean_unsigned_to_nat(0u);
v___x_61_ = lean_box(0);
v___x_62_ = lean_mk_array(v_nbuckets_59_, v___x_61_);
v___x_63_ = lean_array_propagate_mark(v_data_56_, v___x_62_);
v___x_64_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3___redArg(v___x_60_, v_data_56_, v___x_63_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(lean_object* v_m_65_, lean_object* v_a_66_, lean_object* v_b_67_){
_start:
{
lean_object* v_size_68_; lean_object* v_buckets_69_; lean_object* v___x_70_; uint64_t v___x_71_; uint64_t v___x_72_; uint64_t v___x_73_; uint64_t v_fold_74_; uint64_t v___x_75_; uint64_t v___x_76_; uint64_t v___x_77_; size_t v___x_78_; size_t v___x_79_; size_t v___x_80_; size_t v___x_81_; size_t v___x_82_; lean_object* v_bkt_83_; uint8_t v___x_84_; 
v_size_68_ = lean_ctor_get(v_m_65_, 0);
v_buckets_69_ = lean_ctor_get(v_m_65_, 1);
v___x_70_ = lean_array_get_size(v_buckets_69_);
v___x_71_ = l_Lean_instHashableFVarId_hash(v_a_66_);
v___x_72_ = 32ULL;
v___x_73_ = lean_uint64_shift_right(v___x_71_, v___x_72_);
v_fold_74_ = lean_uint64_xor(v___x_71_, v___x_73_);
v___x_75_ = 16ULL;
v___x_76_ = lean_uint64_shift_right(v_fold_74_, v___x_75_);
v___x_77_ = lean_uint64_xor(v_fold_74_, v___x_76_);
v___x_78_ = lean_uint64_to_usize(v___x_77_);
v___x_79_ = lean_usize_of_nat(v___x_70_);
v___x_80_ = ((size_t)1ULL);
v___x_81_ = lean_usize_sub(v___x_79_, v___x_80_);
v___x_82_ = lean_usize_land(v___x_78_, v___x_81_);
v_bkt_83_ = lean_array_uget_borrowed(v_buckets_69_, v___x_82_);
v___x_84_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_66_, v_bkt_83_);
if (v___x_84_ == 0)
{
lean_object* v___x_86_; uint8_t v_isShared_87_; uint8_t v_isSharedCheck_105_; 
lean_inc_ref(v_buckets_69_);
lean_inc(v_size_68_);
v_isSharedCheck_105_ = !lean_is_exclusive(v_m_65_);
if (v_isSharedCheck_105_ == 0)
{
lean_object* v_unused_106_; lean_object* v_unused_107_; 
v_unused_106_ = lean_ctor_get(v_m_65_, 1);
lean_dec(v_unused_106_);
v_unused_107_ = lean_ctor_get(v_m_65_, 0);
lean_dec(v_unused_107_);
v___x_86_ = v_m_65_;
v_isShared_87_ = v_isSharedCheck_105_;
goto v_resetjp_85_;
}
else
{
lean_dec(v_m_65_);
v___x_86_ = lean_box(0);
v_isShared_87_ = v_isSharedCheck_105_;
goto v_resetjp_85_;
}
v_resetjp_85_:
{
lean_object* v___x_88_; lean_object* v_size_x27_89_; lean_object* v___x_90_; lean_object* v_buckets_x27_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; uint8_t v___x_97_; 
v___x_88_ = lean_unsigned_to_nat(1u);
v_size_x27_89_ = lean_nat_add(v_size_68_, v___x_88_);
lean_dec(v_size_68_);
lean_inc(v_bkt_83_);
v___x_90_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_90_, 0, v_a_66_);
lean_ctor_set(v___x_90_, 1, v_b_67_);
lean_ctor_set(v___x_90_, 2, v_bkt_83_);
v_buckets_x27_91_ = lean_array_uset(v_buckets_69_, v___x_82_, v___x_90_);
v___x_92_ = lean_unsigned_to_nat(4u);
v___x_93_ = lean_nat_mul(v_size_x27_89_, v___x_92_);
v___x_94_ = lean_unsigned_to_nat(3u);
v___x_95_ = lean_nat_div(v___x_93_, v___x_94_);
lean_dec(v___x_93_);
v___x_96_ = lean_array_get_size(v_buckets_x27_91_);
v___x_97_ = lean_nat_dec_le(v___x_95_, v___x_96_);
lean_dec(v___x_95_);
if (v___x_97_ == 0)
{
lean_object* v_val_98_; lean_object* v___x_100_; 
v_val_98_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1___redArg(v_buckets_x27_91_);
if (v_isShared_87_ == 0)
{
lean_ctor_set(v___x_86_, 1, v_val_98_);
lean_ctor_set(v___x_86_, 0, v_size_x27_89_);
v___x_100_ = v___x_86_;
goto v_reusejp_99_;
}
else
{
lean_object* v_reuseFailAlloc_101_; 
v_reuseFailAlloc_101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_101_, 0, v_size_x27_89_);
lean_ctor_set(v_reuseFailAlloc_101_, 1, v_val_98_);
v___x_100_ = v_reuseFailAlloc_101_;
goto v_reusejp_99_;
}
v_reusejp_99_:
{
return v___x_100_;
}
}
else
{
lean_object* v___x_103_; 
if (v_isShared_87_ == 0)
{
lean_ctor_set(v___x_86_, 1, v_buckets_x27_91_);
lean_ctor_set(v___x_86_, 0, v_size_x27_89_);
v___x_103_ = v___x_86_;
goto v_reusejp_102_;
}
else
{
lean_object* v_reuseFailAlloc_104_; 
v_reuseFailAlloc_104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_104_, 0, v_size_x27_89_);
lean_ctor_set(v_reuseFailAlloc_104_, 1, v_buckets_x27_91_);
v___x_103_ = v_reuseFailAlloc_104_;
goto v_reusejp_102_;
}
v_reusejp_102_:
{
return v___x_103_;
}
}
}
}
else
{
lean_dec(v_b_67_);
lean_dec(v_a_66_);
return v_m_65_;
}
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__3(void){
_start:
{
lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_111_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_112_ = lean_unsigned_to_nat(61u);
v___x_113_ = lean_unsigned_to_nat(49u);
v___x_114_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__1));
v___x_115_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_116_ = l_mkPanicMessageWithDecl(v___x_115_, v___x_114_, v___x_113_, v___x_112_, v___x_111_);
return v___x_116_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go(lean_object* v_code_117_, lean_object* v_s_118_){
_start:
{
switch(lean_ptr_tag(v_code_117_))
{
case 0:
{
lean_object* v_decl_119_; lean_object* v_value_120_; 
v_decl_119_ = lean_ctor_get(v_code_117_, 0);
v_value_120_ = lean_ctor_get(v_decl_119_, 3);
if (lean_obj_tag(v_value_120_) == 11)
{
lean_object* v_k_121_; lean_object* v_var_122_; lean_object* v___x_123_; lean_object* v___x_124_; 
lean_inc_ref(v_value_120_);
v_k_121_ = lean_ctor_get(v_code_117_, 1);
lean_inc_ref(v_k_121_);
lean_dec_ref_known(v_code_117_, 2);
v_var_122_ = lean_ctor_get(v_value_120_, 1);
lean_inc(v_var_122_);
lean_dec_ref_known(v_value_120_, 2);
v___x_123_ = lean_box(0);
v___x_124_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_s_118_, v_var_122_, v___x_123_);
v_code_117_ = v_k_121_;
v_s_118_ = v___x_124_;
goto _start;
}
else
{
lean_object* v_k_126_; 
v_k_126_ = lean_ctor_get(v_code_117_, 1);
lean_inc_ref(v_k_126_);
lean_dec_ref_known(v_code_117_, 2);
v_code_117_ = v_k_126_;
goto _start;
}
}
case 2:
{
lean_object* v_decl_128_; lean_object* v_k_129_; lean_object* v_value_130_; lean_object* v___x_131_; 
v_decl_128_ = lean_ctor_get(v_code_117_, 0);
lean_inc_ref(v_decl_128_);
v_k_129_ = lean_ctor_get(v_code_117_, 1);
lean_inc_ref(v_k_129_);
lean_dec_ref_known(v_code_117_, 2);
v_value_130_ = lean_ctor_get(v_decl_128_, 4);
lean_inc_ref(v_value_130_);
lean_dec_ref(v_decl_128_);
v___x_131_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go(v_value_130_, v_s_118_);
v_code_117_ = v_k_129_;
v_s_118_ = v___x_131_;
goto _start;
}
case 3:
{
lean_dec_ref_known(v_code_117_, 2);
return v_s_118_;
}
case 4:
{
lean_object* v_cases_133_; lean_object* v_alts_134_; lean_object* v___x_135_; lean_object* v___x_136_; uint8_t v___x_137_; 
v_cases_133_ = lean_ctor_get(v_code_117_, 0);
lean_inc_ref(v_cases_133_);
lean_dec_ref_known(v_code_117_, 1);
v_alts_134_ = lean_ctor_get(v_cases_133_, 3);
lean_inc_ref(v_alts_134_);
lean_dec_ref(v_cases_133_);
v___x_135_ = lean_unsigned_to_nat(0u);
v___x_136_ = lean_array_get_size(v_alts_134_);
v___x_137_ = lean_nat_dec_lt(v___x_135_, v___x_136_);
if (v___x_137_ == 0)
{
lean_dec_ref(v_alts_134_);
return v_s_118_;
}
else
{
size_t v___x_138_; size_t v___x_139_; lean_object* v___x_140_; 
v___x_138_ = ((size_t)0ULL);
v___x_139_ = lean_usize_of_nat(v___x_136_);
v___x_140_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__1(v_alts_134_, v___x_138_, v___x_139_, v_s_118_);
lean_dec_ref(v_alts_134_);
return v___x_140_;
}
}
case 5:
{
lean_dec_ref_known(v_code_117_, 1);
return v_s_118_;
}
case 6:
{
lean_dec_ref_known(v_code_117_, 1);
return v_s_118_;
}
case 8:
{
lean_object* v_k_141_; 
v_k_141_ = lean_ctor_get(v_code_117_, 3);
lean_inc_ref(v_k_141_);
lean_dec_ref_known(v_code_117_, 4);
v_code_117_ = v_k_141_;
goto _start;
}
case 9:
{
lean_object* v_k_143_; 
v_k_143_ = lean_ctor_get(v_code_117_, 5);
lean_inc_ref(v_k_143_);
lean_dec_ref_known(v_code_117_, 6);
v_code_117_ = v_k_143_;
goto _start;
}
case 14:
{
lean_object* v_k_145_; 
v_k_145_ = lean_ctor_get(v_code_117_, 3);
lean_inc_ref(v_k_145_);
lean_dec_ref_known(v_code_117_, 4);
v_code_117_ = v_k_145_;
goto _start;
}
case 15:
{
lean_dec_ref_known(v_code_117_, 1);
return v_s_118_;
}
default: 
{
lean_object* v___x_147_; lean_object* v___x_148_; 
lean_dec_ref(v_s_118_);
lean_dec_ref(v_code_117_);
v___x_147_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__3);
v___x_148_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__2(v___x_147_);
return v___x_148_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__1(lean_object* v_as_149_, size_t v_i_150_, size_t v_stop_151_, lean_object* v_b_152_){
_start:
{
lean_object* v___y_154_; uint8_t v___x_159_; 
v___x_159_ = lean_usize_dec_eq(v_i_150_, v_stop_151_);
if (v___x_159_ == 0)
{
lean_object* v___x_160_; 
v___x_160_ = lean_array_uget_borrowed(v_as_149_, v_i_150_);
switch(lean_obj_tag(v___x_160_))
{
case 0:
{
lean_object* v_code_161_; 
v_code_161_ = lean_ctor_get(v___x_160_, 2);
lean_inc_ref(v_code_161_);
v___y_154_ = v_code_161_;
goto v___jp_153_;
}
case 1:
{
lean_object* v_code_162_; 
v_code_162_ = lean_ctor_get(v___x_160_, 1);
lean_inc_ref(v_code_162_);
v___y_154_ = v_code_162_;
goto v___jp_153_;
}
case 2:
{
lean_object* v_code_163_; 
v_code_163_ = lean_ctor_get(v___x_160_, 0);
lean_inc_ref(v_code_163_);
v___y_154_ = v_code_163_;
goto v___jp_153_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
return v_b_152_;
}
v___jp_153_:
{
lean_object* v___x_155_; size_t v___x_156_; size_t v___x_157_; 
v___x_155_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go(v___y_154_, v_b_152_);
v___x_156_ = ((size_t)1ULL);
v___x_157_ = lean_usize_add(v_i_150_, v___x_156_);
v_i_150_ = v___x_157_;
v_b_152_ = v___x_155_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__1___boxed(lean_object* v_as_164_, lean_object* v_i_165_, lean_object* v_stop_166_, lean_object* v_b_167_){
_start:
{
size_t v_i_boxed_168_; size_t v_stop_boxed_169_; lean_object* v_res_170_; 
v_i_boxed_168_ = lean_unbox_usize(v_i_165_);
lean_dec(v_i_165_);
v_stop_boxed_169_ = lean_unbox_usize(v_stop_166_);
lean_dec(v_stop_166_);
v_res_170_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__1(v_as_164_, v_i_boxed_168_, v_stop_boxed_169_, v_b_167_);
lean_dec_ref(v_as_164_);
return v_res_170_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0(lean_object* v_00_u03b2_171_, lean_object* v_m_172_, lean_object* v_a_173_, lean_object* v_b_174_){
_start:
{
lean_object* v___x_175_; 
v___x_175_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_m_172_, v_a_173_, v_b_174_);
return v___x_175_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0(lean_object* v_00_u03b2_176_, lean_object* v_a_177_, lean_object* v_x_178_){
_start:
{
uint8_t v___x_179_; 
v___x_179_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_177_, v_x_178_);
return v___x_179_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___boxed(lean_object* v_00_u03b2_180_, lean_object* v_a_181_, lean_object* v_x_182_){
_start:
{
uint8_t v_res_183_; lean_object* v_r_184_; 
v_res_183_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0(v_00_u03b2_180_, v_a_181_, v_x_182_);
lean_dec(v_x_182_);
lean_dec(v_a_181_);
v_r_184_ = lean_box(v_res_183_);
return v_r_184_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1(lean_object* v_00_u03b2_185_, lean_object* v_data_186_){
_start:
{
lean_object* v___x_187_; 
v___x_187_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1___redArg(v_data_186_);
return v___x_187_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_188_, lean_object* v_i_189_, lean_object* v_source_190_, lean_object* v_target_191_){
_start:
{
lean_object* v___x_192_; 
v___x_192_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3___redArg(v_i_189_, v_source_190_, v_target_191_);
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_193_, lean_object* v_x_194_, lean_object* v_x_195_){
_start:
{
lean_object* v___x_196_; 
v___x_196_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3_spec__5___redArg(v_x_194_, v_x_195_);
return v___x_196_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets(lean_object* v_code_197_){
_start:
{
lean_object* v___x_198_; lean_object* v___x_199_; 
v___x_198_ = l_Lean_instEmptyCollectionFVarIdHashSet;
v___x_199_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go(v_code_197_, v___x_198_);
return v___x_199_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__0(void){
_start:
{
lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; 
v___x_206_ = lean_box(0);
v___x_207_ = lean_unsigned_to_nat(16u);
v___x_208_ = lean_mk_array(v___x_207_, v___x_206_);
return v___x_208_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__1(void){
_start:
{
lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; 
v___x_209_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__0, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__0_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__0);
v___x_210_ = lean_unsigned_to_nat(0u);
v___x_211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_211_, 0, v___x_210_);
lean_ctor_set(v___x_211_, 1, v___x_209_);
return v___x_211_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2(void){
_start:
{
lean_object* v___x_212_; lean_object* v___x_213_; 
v___x_212_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__1, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__1_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__1);
v___x_213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_213_, 0, v___x_212_);
lean_ctor_set(v___x_213_, 1, v___x_212_);
return v___x_213_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default(void){
_start:
{
lean_object* v___x_214_; 
v___x_214_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
return v___x_214_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_instInhabitedLiveVars(void){
_start:
{
lean_object* v___x_215_; 
v___x_215_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
return v___x_215_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___lam__0(lean_object* v___x_216_, lean_object* v___x_217_, lean_object* v_a_218_, lean_object* v_b_219_, lean_object* v_acc_220_){
_start:
{
lean_object* v_r_221_; lean_object* v___x_222_; 
v_r_221_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_216_, v___x_217_, v_acc_220_, v_a_218_, v_b_219_);
v___x_222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_222_, 0, v_r_221_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___lam__1(lean_object* v___x_223_, lean_object* v___f_224_, lean_object* v_a_225_, lean_object* v_x_226_, lean_object* v___y_227_){
_start:
{
lean_object* v___x_228_; 
v___x_228_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v___x_223_, v___f_224_, v_a_225_, v___y_227_);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union(lean_object* v_liveVars1_258_, lean_object* v_liveVars2_259_){
_start:
{
lean_object* v_vars_260_; lean_object* v_borrows_261_; lean_object* v_vars_262_; lean_object* v_borrows_263_; lean_object* v___x_265_; uint8_t v_isShared_266_; uint8_t v_isSharedCheck_312_; 
v_vars_260_ = lean_ctor_get(v_liveVars1_258_, 0);
lean_inc_ref(v_vars_260_);
v_borrows_261_ = lean_ctor_get(v_liveVars1_258_, 1);
lean_inc_ref(v_borrows_261_);
lean_dec_ref(v_liveVars1_258_);
v_vars_262_ = lean_ctor_get(v_liveVars2_259_, 0);
v_borrows_263_ = lean_ctor_get(v_liveVars2_259_, 1);
v_isSharedCheck_312_ = !lean_is_exclusive(v_liveVars2_259_);
if (v_isSharedCheck_312_ == 0)
{
v___x_265_ = v_liveVars2_259_;
v_isShared_266_ = v_isSharedCheck_312_;
goto v_resetjp_264_;
}
else
{
lean_inc(v_borrows_263_);
lean_inc(v_vars_262_);
lean_dec(v_liveVars2_259_);
v___x_265_ = lean_box(0);
v_isShared_266_ = v_isSharedCheck_312_;
goto v_resetjp_264_;
}
v_resetjp_264_:
{
lean_object* v___x_267_; lean_object* v_size_268_; lean_object* v_buckets_269_; lean_object* v_size_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___y_274_; uint8_t v___x_301_; 
v___x_267_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v_size_268_ = lean_ctor_get(v_vars_260_, 0);
v_buckets_269_ = lean_ctor_get(v_vars_260_, 1);
v_size_270_ = lean_ctor_get(v_vars_262_, 0);
v___x_271_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_272_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_301_ = lean_nat_dec_le(v_size_268_, v_size_270_);
if (v___x_301_ == 0)
{
lean_object* v___x_302_; uint8_t v___x_303_; 
v___x_302_ = lean_unsigned_to_nat(0u);
v___x_303_ = lean_nat_dec_eq(v_size_270_, v___x_302_);
if (v___x_303_ == 0)
{
lean_object* v___f_304_; lean_object* v___x_305_; 
v___f_304_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__13));
v___x_305_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(v___f_304_, v___x_271_, v___x_272_, v_vars_260_, v_vars_262_);
v___y_274_ = v___x_305_;
goto v___jp_273_;
}
else
{
lean_dec_ref(v_vars_262_);
v___y_274_ = v_vars_260_;
goto v___jp_273_;
}
}
else
{
lean_object* v___x_306_; uint8_t v___x_307_; 
lean_inc_ref(v_buckets_269_);
lean_inc(v_size_268_);
lean_dec_ref(v_vars_260_);
v___x_306_ = lean_unsigned_to_nat(0u);
v___x_307_ = lean_nat_dec_eq(v_size_268_, v___x_306_);
lean_dec(v_size_268_);
if (v___x_307_ == 0)
{
lean_object* v___f_308_; size_t v_sz_309_; size_t v___x_310_; lean_object* v___x_311_; 
v___f_308_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__14));
v_sz_309_ = lean_array_size(v_buckets_269_);
v___x_310_ = ((size_t)0ULL);
v___x_311_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_267_, v_buckets_269_, v___f_308_, v_sz_309_, v___x_310_, v_vars_262_);
v___y_274_ = v___x_311_;
goto v___jp_273_;
}
else
{
lean_dec_ref(v_buckets_269_);
v___y_274_ = v_vars_262_;
goto v___jp_273_;
}
}
v___jp_273_:
{
lean_object* v_size_275_; lean_object* v_buckets_276_; lean_object* v_size_277_; uint8_t v___x_278_; 
v_size_275_ = lean_ctor_get(v_borrows_261_, 0);
v_buckets_276_ = lean_ctor_get(v_borrows_261_, 1);
v_size_277_ = lean_ctor_get(v_borrows_263_, 0);
v___x_278_ = lean_nat_dec_le(v_size_275_, v_size_277_);
if (v___x_278_ == 0)
{
lean_object* v___x_279_; uint8_t v___x_280_; 
v___x_279_ = lean_unsigned_to_nat(0u);
v___x_280_ = lean_nat_dec_eq(v_size_277_, v___x_279_);
if (v___x_280_ == 0)
{
lean_object* v___f_281_; lean_object* v___x_282_; lean_object* v___x_284_; 
v___f_281_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__13));
v___x_282_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(v___f_281_, v___x_271_, v___x_272_, v_borrows_261_, v_borrows_263_);
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 1, v___x_282_);
lean_ctor_set(v___x_265_, 0, v___y_274_);
v___x_284_ = v___x_265_;
goto v_reusejp_283_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v___y_274_);
lean_ctor_set(v_reuseFailAlloc_285_, 1, v___x_282_);
v___x_284_ = v_reuseFailAlloc_285_;
goto v_reusejp_283_;
}
v_reusejp_283_:
{
return v___x_284_;
}
}
else
{
lean_object* v___x_287_; 
lean_dec_ref(v_borrows_263_);
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 1, v_borrows_261_);
lean_ctor_set(v___x_265_, 0, v___y_274_);
v___x_287_ = v___x_265_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_288_; 
v_reuseFailAlloc_288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_288_, 0, v___y_274_);
lean_ctor_set(v_reuseFailAlloc_288_, 1, v_borrows_261_);
v___x_287_ = v_reuseFailAlloc_288_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
return v___x_287_;
}
}
}
else
{
lean_object* v___x_289_; uint8_t v___x_290_; 
lean_inc_ref(v_buckets_276_);
lean_inc(v_size_275_);
lean_dec_ref(v_borrows_261_);
v___x_289_ = lean_unsigned_to_nat(0u);
v___x_290_ = lean_nat_dec_eq(v_size_275_, v___x_289_);
lean_dec(v_size_275_);
if (v___x_290_ == 0)
{
lean_object* v___f_291_; size_t v_sz_292_; size_t v___x_293_; lean_object* v___x_294_; lean_object* v___x_296_; 
v___f_291_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__14));
v_sz_292_ = lean_array_size(v_buckets_276_);
v___x_293_ = ((size_t)0ULL);
v___x_294_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_267_, v_buckets_276_, v___f_291_, v_sz_292_, v___x_293_, v_borrows_263_);
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 1, v___x_294_);
lean_ctor_set(v___x_265_, 0, v___y_274_);
v___x_296_ = v___x_265_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v___y_274_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v___x_294_);
v___x_296_ = v_reuseFailAlloc_297_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
return v___x_296_;
}
}
else
{
lean_object* v___x_299_; 
lean_dec_ref(v_buckets_276_);
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 0, v___y_274_);
v___x_299_ = v___x_265_;
goto v_reusejp_298_;
}
else
{
lean_object* v_reuseFailAlloc_300_; 
v_reuseFailAlloc_300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_300_, 0, v___y_274_);
lean_ctor_set(v_reuseFailAlloc_300_, 1, v_borrows_263_);
v___x_299_ = v_reuseFailAlloc_300_;
goto v_reusejp_298_;
}
v_reusejp_298_:
{
return v___x_299_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_erase(lean_object* v_liveVars_313_, lean_object* v_fvarId_314_){
_start:
{
lean_object* v_vars_315_; lean_object* v_borrows_316_; lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_327_; 
v_vars_315_ = lean_ctor_get(v_liveVars_313_, 0);
v_borrows_316_ = lean_ctor_get(v_liveVars_313_, 1);
v_isSharedCheck_327_ = !lean_is_exclusive(v_liveVars_313_);
if (v_isSharedCheck_327_ == 0)
{
v___x_318_ = v_liveVars_313_;
v_isShared_319_ = v_isSharedCheck_327_;
goto v_resetjp_317_;
}
else
{
lean_inc(v_borrows_316_);
lean_inc(v_vars_315_);
lean_dec(v_liveVars_313_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_327_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v_vars_322_; lean_object* v_borrows_323_; lean_object* v___x_325_; 
v___x_320_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_321_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
lean_inc(v_fvarId_314_);
v_vars_322_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_320_, v___x_321_, v_vars_315_, v_fvarId_314_);
v_borrows_323_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_320_, v___x_321_, v_borrows_316_, v_fvarId_314_);
if (v_isShared_319_ == 0)
{
lean_ctor_set(v___x_318_, 1, v_borrows_323_);
lean_ctor_set(v___x_318_, 0, v_vars_322_);
v___x_325_ = v___x_318_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_326_; 
v_reuseFailAlloc_326_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_326_, 0, v_vars_322_);
lean_ctor_set(v_reuseFailAlloc_326_, 1, v_borrows_323_);
v___x_325_ = v_reuseFailAlloc_326_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
return v___x_325_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_insertBorrow(lean_object* v_liveVars_328_, lean_object* v_fvarId_329_){
_start:
{
lean_object* v_vars_330_; lean_object* v_borrows_331_; lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_342_; 
v_vars_330_ = lean_ctor_get(v_liveVars_328_, 0);
v_borrows_331_ = lean_ctor_get(v_liveVars_328_, 1);
v_isSharedCheck_342_ = !lean_is_exclusive(v_liveVars_328_);
if (v_isSharedCheck_342_ == 0)
{
v___x_333_ = v_liveVars_328_;
v_isShared_334_ = v_isSharedCheck_342_;
goto v_resetjp_332_;
}
else
{
lean_inc(v_borrows_331_);
lean_inc(v_vars_330_);
lean_dec(v_liveVars_328_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_342_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_340_; 
v___x_335_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_336_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_337_ = lean_box(0);
v___x_338_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_335_, v___x_336_, v_borrows_331_, v_fvarId_329_, v___x_337_);
if (v_isShared_334_ == 0)
{
lean_ctor_set(v___x_333_, 1, v___x_338_);
v___x_340_ = v___x_333_;
goto v_reusejp_339_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v_vars_330_);
lean_ctor_set(v_reuseFailAlloc_341_, 1, v___x_338_);
v___x_340_ = v_reuseFailAlloc_341_;
goto v_reusejp_339_;
}
v_reusejp_339_:
{
return v___x_340_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_insertLive(lean_object* v_liveVars_343_, lean_object* v_fvarId_344_){
_start:
{
lean_object* v_vars_345_; lean_object* v_borrows_346_; lean_object* v___x_348_; uint8_t v_isShared_349_; uint8_t v_isSharedCheck_357_; 
v_vars_345_ = lean_ctor_get(v_liveVars_343_, 0);
v_borrows_346_ = lean_ctor_get(v_liveVars_343_, 1);
v_isSharedCheck_357_ = !lean_is_exclusive(v_liveVars_343_);
if (v_isSharedCheck_357_ == 0)
{
v___x_348_ = v_liveVars_343_;
v_isShared_349_ = v_isSharedCheck_357_;
goto v_resetjp_347_;
}
else
{
lean_inc(v_borrows_346_);
lean_inc(v_vars_345_);
lean_dec(v_liveVars_343_);
v___x_348_ = lean_box(0);
v_isShared_349_ = v_isSharedCheck_357_;
goto v_resetjp_347_;
}
v_resetjp_347_:
{
lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_355_; 
v___x_350_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_351_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_352_ = lean_box(0);
v___x_353_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_350_, v___x_351_, v_vars_345_, v_fvarId_344_, v___x_352_);
if (v_isShared_349_ == 0)
{
lean_ctor_set(v___x_348_, 0, v___x_353_);
v___x_355_ = v___x_348_;
goto v_reusejp_354_;
}
else
{
lean_object* v_reuseFailAlloc_356_; 
v_reuseFailAlloc_356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_356_, 0, v___x_353_);
lean_ctor_set(v_reuseFailAlloc_356_, 1, v_borrows_346_);
v___x_355_ = v_reuseFailAlloc_356_;
goto v_reusejp_354_;
}
v_reusejp_354_:
{
return v___x_355_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg(lean_object* v_fvarId_366_, lean_object* v_a_367_){
_start:
{
lean_object* v_varMap_369_; lean_object* v___f_370_; lean_object* v___x_371_; lean_object* v___x_372_; uint8_t v_tag_373_; 
v_varMap_369_ = lean_ctor_get(v_a_367_, 3);
v___f_370_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_371_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_varMap_369_);
v___x_372_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_370_, v___x_371_, v_varMap_369_, v_fvarId_366_);
v_tag_373_ = 0;
struct lean_results_1 _res = {v___x_372_, v_tag_373_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___boxed(lean_object* v_fvarId_374_, lean_object* v_a_375_, lean_object* v_a_376_){
_start:
{
lean_object* v_res_377_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg(v_fvarId_374_, v_a_375_);
v_res_377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_377_, 0, _res.v0);
}
lean_dec_ref(v_a_375_);
return v_res_377_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo(lean_object* v_fvarId_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_){
_start:
{
lean_object* v_varMap_386_; lean_object* v___f_387_; lean_object* v___x_388_; lean_object* v___x_389_; uint8_t v_tag_390_; 
v_varMap_386_ = lean_ctor_get(v_a_379_, 3);
v___f_387_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_388_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_varMap_386_);
v___x_389_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_387_, v___x_388_, v_varMap_386_, v_fvarId_378_);
v_tag_390_ = 0;
struct lean_results_1 _res = {v___x_389_, v_tag_390_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___boxed(lean_object* v_fvarId_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_){
_start:
{
lean_object* v_res_399_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo(v_fvarId_391_, v_a_392_, v_a_393_, v_a_394_, v_a_395_, v_a_396_, v_a_397_);
v_res_399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_399_, 0, _res.v0);
}
lean_dec(v_a_397_);
lean_dec_ref(v_a_396_);
lean_dec(v_a_395_);
lean_dec_ref(v_a_394_);
lean_dec(v_a_393_);
lean_dec_ref(v_a_392_);
return v_res_399_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg(lean_object* v_fvarId_400_, lean_object* v_a_401_){
_start:
{
lean_object* v_jpLiveVarMap_403_; lean_object* v___f_404_; lean_object* v___x_405_; lean_object* v___x_406_; uint8_t v_tag_407_; 
v_jpLiveVarMap_403_ = lean_ctor_get(v_a_401_, 4);
v___f_404_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_405_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
lean_inc(v_jpLiveVarMap_403_);
v___x_406_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_404_, v___x_405_, v_jpLiveVarMap_403_, v_fvarId_400_);
v_tag_407_ = 0;
struct lean_results_1 _res = {v___x_406_, v_tag_407_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg___boxed(lean_object* v_fvarId_408_, lean_object* v_a_409_, lean_object* v_a_410_){
_start:
{
lean_object* v_res_411_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg(v_fvarId_408_, v_a_409_);
v_res_411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_411_, 0, _res.v0);
}
lean_dec_ref(v_a_409_);
return v_res_411_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars(lean_object* v_fvarId_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_){
_start:
{
lean_object* v_jpLiveVarMap_420_; lean_object* v___f_421_; lean_object* v___x_422_; lean_object* v___x_423_; uint8_t v_tag_424_; 
v_jpLiveVarMap_420_ = lean_ctor_get(v_a_413_, 4);
v___f_421_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_422_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
lean_inc(v_jpLiveVarMap_420_);
v___x_423_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_421_, v___x_422_, v_jpLiveVarMap_420_, v_fvarId_412_);
v_tag_424_ = 0;
struct lean_results_1 _res = {v___x_423_, v_tag_424_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___boxed(lean_object* v_fvarId_425_, lean_object* v_a_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_){
_start:
{
lean_object* v_res_433_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars(v_fvarId_425_, v_a_426_, v_a_427_, v_a_428_, v_a_429_, v_a_430_, v_a_431_);
v_res_433_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_433_, 0, _res.v0);
}
lean_dec(v_a_431_);
lean_dec_ref(v_a_430_);
lean_dec(v_a_429_);
lean_dec_ref(v_a_428_);
lean_dec(v_a_427_);
lean_dec_ref(v_a_426_);
return v_res_433_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg(lean_object* v_fvarId_434_, lean_object* v_a_435_){
_start:
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v_vars_440_; uint8_t v___x_441_; uint8_t v_tag_442_; lean_object* v___x_443_; 
v___x_437_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_438_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_439_ = lean_st_ref_get(v_a_435_);
v_vars_440_ = lean_ctor_get(v___x_439_, 0);
lean_inc_ref(v_vars_440_);
lean_dec(v___x_439_);
v___x_441_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_437_, v___x_438_, v_vars_440_, v_fvarId_434_);
lean_dec_ref(v_vars_440_);
v_tag_442_ = 0;
v___x_443_ = lean_box(v___x_441_);
struct lean_results_1 _res = {v___x_443_, v_tag_442_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg___boxed(lean_object* v_fvarId_444_, lean_object* v_a_445_, lean_object* v_a_446_){
_start:
{
lean_object* v_res_447_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg(v_fvarId_444_, v_a_445_);
v_res_447_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_447_, 0, _res.v0);
}
lean_dec(v_a_445_);
return v_res_447_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive(lean_object* v_fvarId_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_){
_start:
{
lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v_vars_459_; uint8_t v___x_460_; uint8_t v_tag_461_; lean_object* v___x_462_; 
v___x_456_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_457_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_458_ = lean_st_ref_get(v_a_450_);
v_vars_459_ = lean_ctor_get(v___x_458_, 0);
lean_inc_ref(v_vars_459_);
lean_dec(v___x_458_);
v___x_460_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_456_, v___x_457_, v_vars_459_, v_fvarId_448_);
lean_dec_ref(v_vars_459_);
v_tag_461_ = 0;
v___x_462_ = lean_box(v___x_460_);
struct lean_results_1 _res = {v___x_462_, v_tag_461_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___boxed(lean_object* v_fvarId_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_){
_start:
{
lean_object* v_res_471_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive(v_fvarId_463_, v_a_464_, v_a_465_, v_a_466_, v_a_467_, v_a_468_, v_a_469_);
v_res_471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_471_, 0, _res.v0);
}
lean_dec(v_a_469_);
lean_dec_ref(v_a_468_);
lean_dec(v_a_467_);
lean_dec_ref(v_a_466_);
lean_dec(v_a_465_);
lean_dec_ref(v_a_464_);
return v_res_471_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg(lean_object* v_fvarId_472_, lean_object* v_a_473_){
_start:
{
lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v_borrows_478_; uint8_t v___x_479_; uint8_t v_tag_480_; lean_object* v___x_481_; 
v___x_475_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_476_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_477_ = lean_st_ref_get(v_a_473_);
v_borrows_478_ = lean_ctor_get(v___x_477_, 1);
lean_inc_ref(v_borrows_478_);
lean_dec(v___x_477_);
v___x_479_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_475_, v___x_476_, v_borrows_478_, v_fvarId_472_);
lean_dec_ref(v_borrows_478_);
v_tag_480_ = 0;
v___x_481_ = lean_box(v___x_479_);
struct lean_results_1 _res = {v___x_481_, v_tag_480_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg___boxed(lean_object* v_fvarId_482_, lean_object* v_a_483_, lean_object* v_a_484_){
_start:
{
lean_object* v_res_485_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg(v_fvarId_482_, v_a_483_);
v_res_485_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_485_, 0, _res.v0);
}
lean_dec(v_a_483_);
return v_res_485_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed(lean_object* v_fvarId_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_){
_start:
{
lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v_borrows_497_; uint8_t v___x_498_; uint8_t v_tag_499_; lean_object* v___x_500_; 
v___x_494_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_495_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_496_ = lean_st_ref_get(v_a_488_);
v_borrows_497_ = lean_ctor_get(v___x_496_, 1);
lean_inc_ref(v_borrows_497_);
lean_dec(v___x_496_);
v___x_498_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_494_, v___x_495_, v_borrows_497_, v_fvarId_486_);
lean_dec_ref(v_borrows_497_);
v_tag_499_ = 0;
v___x_500_ = lean_box(v___x_498_);
struct lean_results_1 _res = {v___x_500_, v_tag_499_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___boxed(lean_object* v_fvarId_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_){
_start:
{
lean_object* v_res_509_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed(v_fvarId_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_);
v_res_509_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_509_, 0, _res.v0);
}
lean_dec(v_a_507_);
lean_dec_ref(v_a_506_);
lean_dec(v_a_505_);
lean_dec_ref(v_a_504_);
lean_dec(v_a_503_);
lean_dec_ref(v_a_502_);
return v_res_509_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg(lean_object* v_f_510_, lean_object* v_a_511_){
_start:
{
lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; uint8_t v_tag_517_; 
v___x_513_ = lean_st_ref_take(v_a_511_);
v___x_514_ = lean_box(0);
v___x_515_ = lean_apply_1(v_f_510_, v___x_513_);
v___x_516_ = lean_st_ref_put(v_a_511_, v___x_515_);
v_tag_517_ = 0;
struct lean_results_1 _res = {v___x_514_, v_tag_517_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg___boxed(lean_object* v_f_518_, lean_object* v_a_519_, lean_object* v_a_520_){
_start:
{
lean_object* v_res_521_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg(v_f_518_, v_a_519_);
v_res_521_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_521_, 0, _res.v0);
}
lean_dec(v_a_519_);
return v_res_521_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive(lean_object* v_f_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_){
_start:
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; uint8_t v_tag_534_; 
v___x_530_ = lean_st_ref_take(v_a_524_);
v___x_531_ = lean_box(0);
v___x_532_ = lean_apply_1(v_f_522_, v___x_530_);
v___x_533_ = lean_st_ref_put(v_a_524_, v___x_532_);
v_tag_534_ = 0;
struct lean_results_1 _res = {v___x_531_, v_tag_534_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___boxed(lean_object* v_f_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_){
_start:
{
lean_object* v_res_543_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive(v_f_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_);
v_res_543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_543_, 0, _res.v0);
}
lean_dec(v_a_541_);
lean_dec_ref(v_a_540_);
lean_dec(v_a_539_);
lean_dec_ref(v_a_538_);
lean_dec(v_a_537_);
lean_dec_ref(v_a_536_);
return v_res_543_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__0(lean_object* v_child_544_, lean_object* v_k_545_, lean_object* v_t_546_){
_start:
{
if (!lean_is_scalar(v_t_546_))
{
lean_object* v_size_547_; lean_object* v_k_548_; lean_object* v_v_549_; lean_object* v_l_550_; lean_object* v_r_551_; lean_object* v___x_553_; uint8_t v_isShared_554_; uint8_t v_isSharedCheck_577_; 
v_size_547_ = lean_ctor_get(v_t_546_, 0);
v_k_548_ = lean_ctor_get(v_t_546_, 1);
v_v_549_ = lean_ctor_get(v_t_546_, 2);
v_l_550_ = lean_ctor_get(v_t_546_, 3);
v_r_551_ = lean_ctor_get(v_t_546_, 4);
v_isSharedCheck_577_ = !lean_is_exclusive(v_t_546_);
if (v_isSharedCheck_577_ == 0)
{
v___x_553_ = v_t_546_;
v_isShared_554_ = v_isSharedCheck_577_;
goto v_resetjp_552_;
}
else
{
lean_inc(v_r_551_);
lean_inc(v_l_550_);
lean_inc(v_v_549_);
lean_inc(v_k_548_);
lean_inc(v_size_547_);
lean_dec(v_t_546_);
v___x_553_ = lean_box(0);
v_isShared_554_ = v_isSharedCheck_577_;
goto v_resetjp_552_;
}
v_resetjp_552_:
{
uint8_t v___x_555_; 
v___x_555_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_545_, v_k_548_);
switch(v___x_555_)
{
case 0:
{
lean_object* v___x_556_; lean_object* v___x_558_; 
v___x_556_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__0(v_child_544_, v_k_545_, v_l_550_);
if (v_isShared_554_ == 0)
{
lean_ctor_set(v___x_553_, 3, v___x_556_);
v___x_558_ = v___x_553_;
goto v_reusejp_557_;
}
else
{
lean_object* v_reuseFailAlloc_559_; 
v_reuseFailAlloc_559_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_559_, 0, v_size_547_);
lean_ctor_set(v_reuseFailAlloc_559_, 1, v_k_548_);
lean_ctor_set(v_reuseFailAlloc_559_, 2, v_v_549_);
lean_ctor_set(v_reuseFailAlloc_559_, 3, v___x_556_);
lean_ctor_set(v_reuseFailAlloc_559_, 4, v_r_551_);
v___x_558_ = v_reuseFailAlloc_559_;
goto v_reusejp_557_;
}
v_reusejp_557_:
{
return v___x_558_;
}
}
case 1:
{
lean_object* v_parents_560_; lean_object* v_children_561_; lean_object* v___x_563_; uint8_t v_isShared_564_; uint8_t v_isSharedCheck_572_; 
lean_dec(v_k_548_);
v_parents_560_ = lean_ctor_get(v_v_549_, 0);
v_children_561_ = lean_ctor_get(v_v_549_, 1);
v_isSharedCheck_572_ = !lean_is_exclusive(v_v_549_);
if (v_isSharedCheck_572_ == 0)
{
v___x_563_ = v_v_549_;
v_isShared_564_ = v_isSharedCheck_572_;
goto v_resetjp_562_;
}
else
{
lean_inc(v_children_561_);
lean_inc(v_parents_560_);
lean_dec(v_v_549_);
v___x_563_ = lean_box(0);
v_isShared_564_ = v_isSharedCheck_572_;
goto v_resetjp_562_;
}
v_resetjp_562_:
{
lean_object* v___x_565_; lean_object* v___x_567_; 
v___x_565_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_565_, 0, v_child_544_);
lean_ctor_set(v___x_565_, 1, v_children_561_);
if (v_isShared_564_ == 0)
{
lean_ctor_set(v___x_563_, 1, v___x_565_);
v___x_567_ = v___x_563_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_571_; 
v_reuseFailAlloc_571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_571_, 0, v_parents_560_);
lean_ctor_set(v_reuseFailAlloc_571_, 1, v___x_565_);
v___x_567_ = v_reuseFailAlloc_571_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
lean_object* v___x_569_; 
if (v_isShared_554_ == 0)
{
lean_ctor_set(v___x_553_, 2, v___x_567_);
lean_ctor_set(v___x_553_, 1, v_k_545_);
v___x_569_ = v___x_553_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v_size_547_);
lean_ctor_set(v_reuseFailAlloc_570_, 1, v_k_545_);
lean_ctor_set(v_reuseFailAlloc_570_, 2, v___x_567_);
lean_ctor_set(v_reuseFailAlloc_570_, 3, v_l_550_);
lean_ctor_set(v_reuseFailAlloc_570_, 4, v_r_551_);
v___x_569_ = v_reuseFailAlloc_570_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
return v___x_569_;
}
}
}
}
case 2:
{
lean_object* v___x_573_; lean_object* v___x_575_; 
v___x_573_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__0(v_child_544_, v_k_545_, v_r_551_);
if (v_isShared_554_ == 0)
{
lean_ctor_set(v___x_553_, 4, v___x_573_);
v___x_575_ = v___x_553_;
goto v_reusejp_574_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v_size_547_);
lean_ctor_set(v_reuseFailAlloc_576_, 1, v_k_548_);
lean_ctor_set(v_reuseFailAlloc_576_, 2, v_v_549_);
lean_ctor_set(v_reuseFailAlloc_576_, 3, v_l_550_);
lean_ctor_set(v_reuseFailAlloc_576_, 4, v___x_573_);
v___x_575_ = v_reuseFailAlloc_576_;
goto v_reusejp_574_;
}
v_reusejp_574_:
{
return v___x_575_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_dec(v_k_545_);
lean_dec(v_child_544_);
return v_t_546_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3(lean_object* v_child_578_, lean_object* v_as_579_, size_t v_i_580_, size_t v_stop_581_, lean_object* v_b_582_){
_start:
{
uint8_t v___x_583_; 
v___x_583_ = lean_usize_dec_eq(v_i_580_, v_stop_581_);
if (v___x_583_ == 0)
{
lean_object* v___x_584_; lean_object* v___x_585_; size_t v___x_586_; size_t v___x_587_; 
v___x_584_ = lean_array_uget_borrowed(v_as_579_, v_i_580_);
lean_inc(v___x_584_);
lean_inc(v_child_578_);
v___x_585_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__0(v_child_578_, v___x_584_, v_b_582_);
v___x_586_ = ((size_t)1ULL);
v___x_587_ = lean_usize_add(v_i_580_, v___x_586_);
v_i_580_ = v___x_587_;
v_b_582_ = v___x_585_;
goto _start;
}
else
{
lean_dec(v_child_578_);
return v_b_582_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3___boxed(lean_object* v_child_589_, lean_object* v_as_590_, lean_object* v_i_591_, lean_object* v_stop_592_, lean_object* v_b_593_){
_start:
{
size_t v_i_boxed_594_; size_t v_stop_boxed_595_; lean_object* v_res_596_; 
v_i_boxed_594_ = lean_unbox_usize(v_i_591_);
lean_dec(v_i_591_);
v_stop_boxed_595_ = lean_unbox_usize(v_stop_592_);
lean_dec(v_stop_592_);
v_res_596_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3(v_child_589_, v_as_590_, v_i_boxed_594_, v_stop_boxed_595_, v_b_593_);
lean_dec_ref(v_as_590_);
return v_res_596_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(lean_object* v_k_597_, lean_object* v_v_598_, lean_object* v_t_599_){
_start:
{
if (!lean_is_scalar(v_t_599_))
{
lean_object* v_size_600_; lean_object* v_k_601_; lean_object* v_v_602_; lean_object* v_l_603_; lean_object* v_r_604_; lean_object* v___x_606_; uint8_t v_isShared_607_; uint8_t v_isSharedCheck_866_; 
v_size_600_ = lean_ctor_get(v_t_599_, 0);
v_k_601_ = lean_ctor_get(v_t_599_, 1);
v_v_602_ = lean_ctor_get(v_t_599_, 2);
v_l_603_ = lean_ctor_get(v_t_599_, 3);
v_r_604_ = lean_ctor_get(v_t_599_, 4);
v_isSharedCheck_866_ = !lean_is_exclusive(v_t_599_);
if (v_isSharedCheck_866_ == 0)
{
v___x_606_ = v_t_599_;
v_isShared_607_ = v_isSharedCheck_866_;
goto v_resetjp_605_;
}
else
{
lean_inc(v_r_604_);
lean_inc(v_l_603_);
lean_inc(v_v_602_);
lean_inc(v_k_601_);
lean_inc(v_size_600_);
lean_dec(v_t_599_);
v___x_606_ = lean_box(0);
v_isShared_607_ = v_isSharedCheck_866_;
goto v_resetjp_605_;
}
v_resetjp_605_:
{
uint8_t v___x_608_; 
v___x_608_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_597_, v_k_601_);
switch(v___x_608_)
{
case 0:
{
lean_object* v_impl_609_; lean_object* v___x_610_; 
lean_dec(v_size_600_);
v_impl_609_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_k_597_, v_v_598_, v_l_603_);
v___x_610_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_604_))
{
lean_object* v_size_611_; lean_object* v_size_612_; lean_object* v_k_613_; lean_object* v_v_614_; lean_object* v_l_615_; lean_object* v_r_616_; lean_object* v___x_617_; lean_object* v___x_618_; uint8_t v___x_619_; 
v_size_611_ = lean_ctor_get(v_r_604_, 0);
v_size_612_ = lean_ctor_get(v_impl_609_, 0);
v_k_613_ = lean_ctor_get(v_impl_609_, 1);
v_v_614_ = lean_ctor_get(v_impl_609_, 2);
v_l_615_ = lean_ctor_get(v_impl_609_, 3);
v_r_616_ = lean_ctor_get(v_impl_609_, 4);
lean_inc(v_r_616_);
v___x_617_ = lean_unsigned_to_nat(3u);
v___x_618_ = lean_nat_mul(v___x_617_, v_size_611_);
v___x_619_ = lean_nat_dec_lt(v___x_618_, v_size_612_);
lean_dec(v___x_618_);
if (v___x_619_ == 0)
{
lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_623_; 
lean_dec(v_r_616_);
v___x_620_ = lean_nat_add(v___x_610_, v_size_612_);
v___x_621_ = lean_nat_add(v___x_620_, v_size_611_);
lean_dec(v___x_620_);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 3, v_impl_609_);
lean_ctor_set(v___x_606_, 0, v___x_621_);
v___x_623_ = v___x_606_;
goto v_reusejp_622_;
}
else
{
lean_object* v_reuseFailAlloc_624_; 
v_reuseFailAlloc_624_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_624_, 0, v___x_621_);
lean_ctor_set(v_reuseFailAlloc_624_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_624_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_624_, 3, v_impl_609_);
lean_ctor_set(v_reuseFailAlloc_624_, 4, v_r_604_);
v___x_623_ = v_reuseFailAlloc_624_;
goto v_reusejp_622_;
}
v_reusejp_622_:
{
return v___x_623_;
}
}
else
{
lean_object* v___x_626_; uint8_t v_isShared_627_; uint8_t v_isSharedCheck_681_; 
lean_inc(v_l_615_);
lean_inc(v_v_614_);
lean_inc(v_k_613_);
lean_inc(v_size_612_);
v_isSharedCheck_681_ = !lean_is_exclusive(v_impl_609_);
if (v_isSharedCheck_681_ == 0)
{
lean_object* v_unused_682_; lean_object* v_unused_683_; lean_object* v_unused_684_; lean_object* v_unused_685_; lean_object* v_unused_686_; 
v_unused_682_ = lean_ctor_get(v_impl_609_, 4);
lean_dec(v_unused_682_);
v_unused_683_ = lean_ctor_get(v_impl_609_, 3);
lean_dec(v_unused_683_);
v_unused_684_ = lean_ctor_get(v_impl_609_, 2);
lean_dec(v_unused_684_);
v_unused_685_ = lean_ctor_get(v_impl_609_, 1);
lean_dec(v_unused_685_);
v_unused_686_ = lean_ctor_get(v_impl_609_, 0);
lean_dec(v_unused_686_);
v___x_626_ = v_impl_609_;
v_isShared_627_ = v_isSharedCheck_681_;
goto v_resetjp_625_;
}
else
{
lean_dec(v_impl_609_);
v___x_626_ = lean_box(0);
v_isShared_627_ = v_isSharedCheck_681_;
goto v_resetjp_625_;
}
v_resetjp_625_:
{
lean_object* v_size_628_; lean_object* v_size_629_; lean_object* v_k_630_; lean_object* v_v_631_; lean_object* v_l_632_; lean_object* v_r_633_; lean_object* v___x_634_; lean_object* v___x_635_; uint8_t v___x_636_; 
v_size_628_ = lean_ctor_get(v_l_615_, 0);
v_size_629_ = lean_ctor_get(v_r_616_, 0);
v_k_630_ = lean_ctor_get(v_r_616_, 1);
v_v_631_ = lean_ctor_get(v_r_616_, 2);
v_l_632_ = lean_ctor_get(v_r_616_, 3);
v_r_633_ = lean_ctor_get(v_r_616_, 4);
v___x_634_ = lean_unsigned_to_nat(2u);
v___x_635_ = lean_nat_mul(v___x_634_, v_size_628_);
v___x_636_ = lean_nat_dec_lt(v_size_629_, v___x_635_);
lean_dec(v___x_635_);
if (v___x_636_ == 0)
{
lean_object* v___x_638_; uint8_t v_isShared_639_; uint8_t v_isSharedCheck_665_; 
lean_inc(v_r_633_);
lean_inc(v_l_632_);
lean_inc(v_v_631_);
lean_inc(v_k_630_);
v_isSharedCheck_665_ = !lean_is_exclusive(v_r_616_);
if (v_isSharedCheck_665_ == 0)
{
lean_object* v_unused_666_; lean_object* v_unused_667_; lean_object* v_unused_668_; lean_object* v_unused_669_; lean_object* v_unused_670_; 
v_unused_666_ = lean_ctor_get(v_r_616_, 4);
lean_dec(v_unused_666_);
v_unused_667_ = lean_ctor_get(v_r_616_, 3);
lean_dec(v_unused_667_);
v_unused_668_ = lean_ctor_get(v_r_616_, 2);
lean_dec(v_unused_668_);
v_unused_669_ = lean_ctor_get(v_r_616_, 1);
lean_dec(v_unused_669_);
v_unused_670_ = lean_ctor_get(v_r_616_, 0);
lean_dec(v_unused_670_);
v___x_638_ = v_r_616_;
v_isShared_639_ = v_isSharedCheck_665_;
goto v_resetjp_637_;
}
else
{
lean_dec(v_r_616_);
v___x_638_ = lean_box(0);
v_isShared_639_ = v_isSharedCheck_665_;
goto v_resetjp_637_;
}
v_resetjp_637_:
{
lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___y_643_; lean_object* v___y_644_; lean_object* v___y_645_; lean_object* v___x_653_; lean_object* v___y_655_; 
v___x_640_ = lean_nat_add(v___x_610_, v_size_612_);
lean_dec(v_size_612_);
v___x_641_ = lean_nat_add(v___x_640_, v_size_611_);
lean_dec(v___x_640_);
v___x_653_ = lean_nat_add(v___x_610_, v_size_628_);
if (!lean_is_scalar(v_l_632_))
{
lean_object* v_size_663_; 
v_size_663_ = lean_ctor_get(v_l_632_, 0);
lean_inc(v_size_663_);
v___y_655_ = v_size_663_;
goto v___jp_654_;
}
else
{
lean_object* v___x_664_; 
v___x_664_ = lean_unsigned_to_nat(0u);
v___y_655_ = v___x_664_;
goto v___jp_654_;
}
v___jp_642_:
{
lean_object* v___x_646_; lean_object* v___x_648_; 
v___x_646_ = lean_nat_add(v___y_643_, v___y_645_);
lean_dec(v___y_645_);
lean_dec(v___y_643_);
if (v_isShared_639_ == 0)
{
lean_ctor_set(v___x_638_, 4, v_r_604_);
lean_ctor_set(v___x_638_, 3, v_r_633_);
lean_ctor_set(v___x_638_, 2, v_v_602_);
lean_ctor_set(v___x_638_, 1, v_k_601_);
lean_ctor_set(v___x_638_, 0, v___x_646_);
v___x_648_ = v___x_638_;
goto v_reusejp_647_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v___x_646_);
lean_ctor_set(v_reuseFailAlloc_652_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_652_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_652_, 3, v_r_633_);
lean_ctor_set(v_reuseFailAlloc_652_, 4, v_r_604_);
v___x_648_ = v_reuseFailAlloc_652_;
goto v_reusejp_647_;
}
v_reusejp_647_:
{
lean_object* v___x_650_; 
if (v_isShared_627_ == 0)
{
lean_ctor_set(v___x_626_, 4, v___x_648_);
lean_ctor_set(v___x_626_, 3, v___y_644_);
lean_ctor_set(v___x_626_, 2, v_v_631_);
lean_ctor_set(v___x_626_, 1, v_k_630_);
lean_ctor_set(v___x_626_, 0, v___x_641_);
v___x_650_ = v___x_626_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v___x_641_);
lean_ctor_set(v_reuseFailAlloc_651_, 1, v_k_630_);
lean_ctor_set(v_reuseFailAlloc_651_, 2, v_v_631_);
lean_ctor_set(v_reuseFailAlloc_651_, 3, v___y_644_);
lean_ctor_set(v_reuseFailAlloc_651_, 4, v___x_648_);
v___x_650_ = v_reuseFailAlloc_651_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
return v___x_650_;
}
}
}
v___jp_654_:
{
lean_object* v___x_656_; lean_object* v___x_658_; 
v___x_656_ = lean_nat_add(v___x_653_, v___y_655_);
lean_dec(v___y_655_);
lean_dec(v___x_653_);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v_l_632_);
lean_ctor_set(v___x_606_, 3, v_l_615_);
lean_ctor_set(v___x_606_, 2, v_v_614_);
lean_ctor_set(v___x_606_, 1, v_k_613_);
lean_ctor_set(v___x_606_, 0, v___x_656_);
v___x_658_ = v___x_606_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v___x_656_);
lean_ctor_set(v_reuseFailAlloc_662_, 1, v_k_613_);
lean_ctor_set(v_reuseFailAlloc_662_, 2, v_v_614_);
lean_ctor_set(v_reuseFailAlloc_662_, 3, v_l_615_);
lean_ctor_set(v_reuseFailAlloc_662_, 4, v_l_632_);
v___x_658_ = v_reuseFailAlloc_662_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
lean_object* v___x_659_; 
v___x_659_ = lean_nat_add(v___x_610_, v_size_611_);
if (!lean_is_scalar(v_r_633_))
{
lean_object* v_size_660_; 
v_size_660_ = lean_ctor_get(v_r_633_, 0);
lean_inc(v_size_660_);
v___y_643_ = v___x_659_;
v___y_644_ = v___x_658_;
v___y_645_ = v_size_660_;
goto v___jp_642_;
}
else
{
lean_object* v___x_661_; 
v___x_661_ = lean_unsigned_to_nat(0u);
v___y_643_ = v___x_659_;
v___y_644_ = v___x_658_;
v___y_645_ = v___x_661_;
goto v___jp_642_;
}
}
}
}
}
else
{
lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_676_; 
v___x_671_ = lean_nat_add(v___x_610_, v_size_612_);
lean_dec(v_size_612_);
v___x_672_ = lean_nat_add(v___x_671_, v_size_611_);
lean_dec(v___x_671_);
v___x_673_ = lean_nat_add(v___x_610_, v_size_611_);
v___x_674_ = lean_nat_add(v___x_673_, v_size_629_);
lean_dec(v___x_673_);
if (v_isShared_627_ == 0)
{
lean_ctor_set(v___x_626_, 4, v_r_604_);
lean_ctor_set(v___x_626_, 3, v_r_616_);
lean_ctor_set(v___x_626_, 2, v_v_602_);
lean_ctor_set(v___x_626_, 1, v_k_601_);
lean_ctor_set(v___x_626_, 0, v___x_674_);
v___x_676_ = v___x_626_;
goto v_reusejp_675_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v___x_674_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_680_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_680_, 3, v_r_616_);
lean_ctor_set(v_reuseFailAlloc_680_, 4, v_r_604_);
v___x_676_ = v_reuseFailAlloc_680_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
lean_object* v___x_678_; 
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v___x_676_);
lean_ctor_set(v___x_606_, 3, v_l_615_);
lean_ctor_set(v___x_606_, 2, v_v_614_);
lean_ctor_set(v___x_606_, 1, v_k_613_);
lean_ctor_set(v___x_606_, 0, v___x_672_);
v___x_678_ = v___x_606_;
goto v_reusejp_677_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v___x_672_);
lean_ctor_set(v_reuseFailAlloc_679_, 1, v_k_613_);
lean_ctor_set(v_reuseFailAlloc_679_, 2, v_v_614_);
lean_ctor_set(v_reuseFailAlloc_679_, 3, v_l_615_);
lean_ctor_set(v_reuseFailAlloc_679_, 4, v___x_676_);
v___x_678_ = v_reuseFailAlloc_679_;
goto v_reusejp_677_;
}
v_reusejp_677_:
{
return v___x_678_;
}
}
}
}
}
}
else
{
lean_object* v_l_687_; 
v_l_687_ = lean_ctor_get(v_impl_609_, 3);
if (!lean_is_scalar(v_l_687_))
{
lean_object* v_r_688_; lean_object* v_k_689_; lean_object* v_v_690_; lean_object* v___x_692_; uint8_t v_isShared_693_; uint8_t v_isSharedCheck_701_; 
lean_inc_ref(v_l_687_);
v_r_688_ = lean_ctor_get(v_impl_609_, 4);
v_k_689_ = lean_ctor_get(v_impl_609_, 1);
v_v_690_ = lean_ctor_get(v_impl_609_, 2);
v_isSharedCheck_701_ = !lean_is_exclusive(v_impl_609_);
if (v_isSharedCheck_701_ == 0)
{
lean_object* v_unused_702_; lean_object* v_unused_703_; 
v_unused_702_ = lean_ctor_get(v_impl_609_, 3);
lean_dec(v_unused_702_);
v_unused_703_ = lean_ctor_get(v_impl_609_, 0);
lean_dec(v_unused_703_);
v___x_692_ = v_impl_609_;
v_isShared_693_ = v_isSharedCheck_701_;
goto v_resetjp_691_;
}
else
{
lean_inc(v_r_688_);
lean_inc(v_v_690_);
lean_inc(v_k_689_);
lean_dec(v_impl_609_);
v___x_692_ = lean_box(0);
v_isShared_693_ = v_isSharedCheck_701_;
goto v_resetjp_691_;
}
v_resetjp_691_:
{
lean_object* v___x_694_; lean_object* v___x_696_; 
v___x_694_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_688_);
if (v_isShared_693_ == 0)
{
lean_ctor_set(v___x_692_, 3, v_r_688_);
lean_ctor_set(v___x_692_, 2, v_v_602_);
lean_ctor_set(v___x_692_, 1, v_k_601_);
lean_ctor_set(v___x_692_, 0, v___x_610_);
v___x_696_ = v___x_692_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_700_; 
v_reuseFailAlloc_700_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_700_, 0, v___x_610_);
lean_ctor_set(v_reuseFailAlloc_700_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_700_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_700_, 3, v_r_688_);
lean_ctor_set(v_reuseFailAlloc_700_, 4, v_r_688_);
v___x_696_ = v_reuseFailAlloc_700_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
lean_object* v___x_698_; 
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v___x_696_);
lean_ctor_set(v___x_606_, 3, v_l_687_);
lean_ctor_set(v___x_606_, 2, v_v_690_);
lean_ctor_set(v___x_606_, 1, v_k_689_);
lean_ctor_set(v___x_606_, 0, v___x_694_);
v___x_698_ = v___x_606_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v___x_694_);
lean_ctor_set(v_reuseFailAlloc_699_, 1, v_k_689_);
lean_ctor_set(v_reuseFailAlloc_699_, 2, v_v_690_);
lean_ctor_set(v_reuseFailAlloc_699_, 3, v_l_687_);
lean_ctor_set(v_reuseFailAlloc_699_, 4, v___x_696_);
v___x_698_ = v_reuseFailAlloc_699_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
return v___x_698_;
}
}
}
}
else
{
lean_object* v_r_704_; 
v_r_704_ = lean_ctor_get(v_impl_609_, 4);
lean_inc(v_r_704_);
if (!lean_is_scalar(v_r_704_))
{
lean_object* v_k_705_; lean_object* v_v_706_; lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_729_; 
lean_inc(v_l_687_);
v_k_705_ = lean_ctor_get(v_impl_609_, 1);
v_v_706_ = lean_ctor_get(v_impl_609_, 2);
v_isSharedCheck_729_ = !lean_is_exclusive(v_impl_609_);
if (v_isSharedCheck_729_ == 0)
{
lean_object* v_unused_730_; lean_object* v_unused_731_; lean_object* v_unused_732_; 
v_unused_730_ = lean_ctor_get(v_impl_609_, 4);
lean_dec(v_unused_730_);
v_unused_731_ = lean_ctor_get(v_impl_609_, 3);
lean_dec(v_unused_731_);
v_unused_732_ = lean_ctor_get(v_impl_609_, 0);
lean_dec(v_unused_732_);
v___x_708_ = v_impl_609_;
v_isShared_709_ = v_isSharedCheck_729_;
goto v_resetjp_707_;
}
else
{
lean_inc(v_v_706_);
lean_inc(v_k_705_);
lean_dec(v_impl_609_);
v___x_708_ = lean_box(0);
v_isShared_709_ = v_isSharedCheck_729_;
goto v_resetjp_707_;
}
v_resetjp_707_:
{
lean_object* v_k_710_; lean_object* v_v_711_; lean_object* v___x_713_; uint8_t v_isShared_714_; uint8_t v_isSharedCheck_725_; 
v_k_710_ = lean_ctor_get(v_r_704_, 1);
v_v_711_ = lean_ctor_get(v_r_704_, 2);
v_isSharedCheck_725_ = !lean_is_exclusive(v_r_704_);
if (v_isSharedCheck_725_ == 0)
{
lean_object* v_unused_726_; lean_object* v_unused_727_; lean_object* v_unused_728_; 
v_unused_726_ = lean_ctor_get(v_r_704_, 4);
lean_dec(v_unused_726_);
v_unused_727_ = lean_ctor_get(v_r_704_, 3);
lean_dec(v_unused_727_);
v_unused_728_ = lean_ctor_get(v_r_704_, 0);
lean_dec(v_unused_728_);
v___x_713_ = v_r_704_;
v_isShared_714_ = v_isSharedCheck_725_;
goto v_resetjp_712_;
}
else
{
lean_inc(v_v_711_);
lean_inc(v_k_710_);
lean_dec(v_r_704_);
v___x_713_ = lean_box(0);
v_isShared_714_ = v_isSharedCheck_725_;
goto v_resetjp_712_;
}
v_resetjp_712_:
{
lean_object* v___x_715_; lean_object* v___x_717_; 
v___x_715_ = lean_unsigned_to_nat(3u);
if (v_isShared_714_ == 0)
{
lean_ctor_set(v___x_713_, 4, v_l_687_);
lean_ctor_set(v___x_713_, 3, v_l_687_);
lean_ctor_set(v___x_713_, 2, v_v_706_);
lean_ctor_set(v___x_713_, 1, v_k_705_);
lean_ctor_set(v___x_713_, 0, v___x_610_);
v___x_717_ = v___x_713_;
goto v_reusejp_716_;
}
else
{
lean_object* v_reuseFailAlloc_724_; 
v_reuseFailAlloc_724_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_724_, 0, v___x_610_);
lean_ctor_set(v_reuseFailAlloc_724_, 1, v_k_705_);
lean_ctor_set(v_reuseFailAlloc_724_, 2, v_v_706_);
lean_ctor_set(v_reuseFailAlloc_724_, 3, v_l_687_);
lean_ctor_set(v_reuseFailAlloc_724_, 4, v_l_687_);
v___x_717_ = v_reuseFailAlloc_724_;
goto v_reusejp_716_;
}
v_reusejp_716_:
{
lean_object* v___x_719_; 
if (v_isShared_709_ == 0)
{
lean_ctor_set(v___x_708_, 4, v_l_687_);
lean_ctor_set(v___x_708_, 2, v_v_602_);
lean_ctor_set(v___x_708_, 1, v_k_601_);
lean_ctor_set(v___x_708_, 0, v___x_610_);
v___x_719_ = v___x_708_;
goto v_reusejp_718_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v___x_610_);
lean_ctor_set(v_reuseFailAlloc_723_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_723_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_723_, 3, v_l_687_);
lean_ctor_set(v_reuseFailAlloc_723_, 4, v_l_687_);
v___x_719_ = v_reuseFailAlloc_723_;
goto v_reusejp_718_;
}
v_reusejp_718_:
{
lean_object* v___x_721_; 
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v___x_719_);
lean_ctor_set(v___x_606_, 3, v___x_717_);
lean_ctor_set(v___x_606_, 2, v_v_711_);
lean_ctor_set(v___x_606_, 1, v_k_710_);
lean_ctor_set(v___x_606_, 0, v___x_715_);
v___x_721_ = v___x_606_;
goto v_reusejp_720_;
}
else
{
lean_object* v_reuseFailAlloc_722_; 
v_reuseFailAlloc_722_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_722_, 0, v___x_715_);
lean_ctor_set(v_reuseFailAlloc_722_, 1, v_k_710_);
lean_ctor_set(v_reuseFailAlloc_722_, 2, v_v_711_);
lean_ctor_set(v_reuseFailAlloc_722_, 3, v___x_717_);
lean_ctor_set(v_reuseFailAlloc_722_, 4, v___x_719_);
v___x_721_ = v_reuseFailAlloc_722_;
goto v_reusejp_720_;
}
v_reusejp_720_:
{
return v___x_721_;
}
}
}
}
}
}
else
{
lean_object* v___x_733_; lean_object* v___x_735_; 
v___x_733_ = lean_unsigned_to_nat(2u);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v_r_704_);
lean_ctor_set(v___x_606_, 3, v_impl_609_);
lean_ctor_set(v___x_606_, 0, v___x_733_);
v___x_735_ = v___x_606_;
goto v_reusejp_734_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v___x_733_);
lean_ctor_set(v_reuseFailAlloc_736_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_736_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_736_, 3, v_impl_609_);
lean_ctor_set(v_reuseFailAlloc_736_, 4, v_r_704_);
v___x_735_ = v_reuseFailAlloc_736_;
goto v_reusejp_734_;
}
v_reusejp_734_:
{
return v___x_735_;
}
}
}
}
}
case 1:
{
lean_object* v___x_738_; 
lean_dec(v_v_602_);
lean_dec(v_k_601_);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 2, v_v_598_);
lean_ctor_set(v___x_606_, 1, v_k_597_);
v___x_738_ = v___x_606_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_739_; 
v_reuseFailAlloc_739_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_739_, 0, v_size_600_);
lean_ctor_set(v_reuseFailAlloc_739_, 1, v_k_597_);
lean_ctor_set(v_reuseFailAlloc_739_, 2, v_v_598_);
lean_ctor_set(v_reuseFailAlloc_739_, 3, v_l_603_);
lean_ctor_set(v_reuseFailAlloc_739_, 4, v_r_604_);
v___x_738_ = v_reuseFailAlloc_739_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
return v___x_738_;
}
}
case 2:
{
lean_object* v_impl_740_; lean_object* v___x_741_; 
lean_dec(v_size_600_);
v_impl_740_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_k_597_, v_v_598_, v_r_604_);
v___x_741_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_603_))
{
lean_object* v_size_742_; lean_object* v_size_743_; lean_object* v_k_744_; lean_object* v_v_745_; lean_object* v_l_746_; lean_object* v_r_747_; lean_object* v___x_748_; lean_object* v___x_749_; uint8_t v___x_750_; 
v_size_742_ = lean_ctor_get(v_l_603_, 0);
v_size_743_ = lean_ctor_get(v_impl_740_, 0);
v_k_744_ = lean_ctor_get(v_impl_740_, 1);
v_v_745_ = lean_ctor_get(v_impl_740_, 2);
v_l_746_ = lean_ctor_get(v_impl_740_, 3);
lean_inc(v_l_746_);
v_r_747_ = lean_ctor_get(v_impl_740_, 4);
v___x_748_ = lean_unsigned_to_nat(3u);
v___x_749_ = lean_nat_mul(v___x_748_, v_size_742_);
v___x_750_ = lean_nat_dec_lt(v___x_749_, v_size_743_);
lean_dec(v___x_749_);
if (v___x_750_ == 0)
{
lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_754_; 
lean_dec(v_l_746_);
v___x_751_ = lean_nat_add(v___x_741_, v_size_742_);
v___x_752_ = lean_nat_add(v___x_751_, v_size_743_);
lean_dec(v___x_751_);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v_impl_740_);
lean_ctor_set(v___x_606_, 0, v___x_752_);
v___x_754_ = v___x_606_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_755_; 
v_reuseFailAlloc_755_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_755_, 0, v___x_752_);
lean_ctor_set(v_reuseFailAlloc_755_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_755_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_755_, 3, v_l_603_);
lean_ctor_set(v_reuseFailAlloc_755_, 4, v_impl_740_);
v___x_754_ = v_reuseFailAlloc_755_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
return v___x_754_;
}
}
else
{
lean_object* v___x_757_; uint8_t v_isShared_758_; uint8_t v_isSharedCheck_810_; 
lean_inc(v_r_747_);
lean_inc(v_v_745_);
lean_inc(v_k_744_);
lean_inc(v_size_743_);
v_isSharedCheck_810_ = !lean_is_exclusive(v_impl_740_);
if (v_isSharedCheck_810_ == 0)
{
lean_object* v_unused_811_; lean_object* v_unused_812_; lean_object* v_unused_813_; lean_object* v_unused_814_; lean_object* v_unused_815_; 
v_unused_811_ = lean_ctor_get(v_impl_740_, 4);
lean_dec(v_unused_811_);
v_unused_812_ = lean_ctor_get(v_impl_740_, 3);
lean_dec(v_unused_812_);
v_unused_813_ = lean_ctor_get(v_impl_740_, 2);
lean_dec(v_unused_813_);
v_unused_814_ = lean_ctor_get(v_impl_740_, 1);
lean_dec(v_unused_814_);
v_unused_815_ = lean_ctor_get(v_impl_740_, 0);
lean_dec(v_unused_815_);
v___x_757_ = v_impl_740_;
v_isShared_758_ = v_isSharedCheck_810_;
goto v_resetjp_756_;
}
else
{
lean_dec(v_impl_740_);
v___x_757_ = lean_box(0);
v_isShared_758_ = v_isSharedCheck_810_;
goto v_resetjp_756_;
}
v_resetjp_756_:
{
lean_object* v_size_759_; lean_object* v_k_760_; lean_object* v_v_761_; lean_object* v_l_762_; lean_object* v_r_763_; lean_object* v_size_764_; lean_object* v___x_765_; lean_object* v___x_766_; uint8_t v___x_767_; 
v_size_759_ = lean_ctor_get(v_l_746_, 0);
v_k_760_ = lean_ctor_get(v_l_746_, 1);
v_v_761_ = lean_ctor_get(v_l_746_, 2);
v_l_762_ = lean_ctor_get(v_l_746_, 3);
v_r_763_ = lean_ctor_get(v_l_746_, 4);
v_size_764_ = lean_ctor_get(v_r_747_, 0);
v___x_765_ = lean_unsigned_to_nat(2u);
v___x_766_ = lean_nat_mul(v___x_765_, v_size_764_);
v___x_767_ = lean_nat_dec_lt(v_size_759_, v___x_766_);
lean_dec(v___x_766_);
if (v___x_767_ == 0)
{
lean_object* v___x_769_; uint8_t v_isShared_770_; uint8_t v_isSharedCheck_795_; 
lean_inc(v_r_763_);
lean_inc(v_l_762_);
lean_inc(v_v_761_);
lean_inc(v_k_760_);
v_isSharedCheck_795_ = !lean_is_exclusive(v_l_746_);
if (v_isSharedCheck_795_ == 0)
{
lean_object* v_unused_796_; lean_object* v_unused_797_; lean_object* v_unused_798_; lean_object* v_unused_799_; lean_object* v_unused_800_; 
v_unused_796_ = lean_ctor_get(v_l_746_, 4);
lean_dec(v_unused_796_);
v_unused_797_ = lean_ctor_get(v_l_746_, 3);
lean_dec(v_unused_797_);
v_unused_798_ = lean_ctor_get(v_l_746_, 2);
lean_dec(v_unused_798_);
v_unused_799_ = lean_ctor_get(v_l_746_, 1);
lean_dec(v_unused_799_);
v_unused_800_ = lean_ctor_get(v_l_746_, 0);
lean_dec(v_unused_800_);
v___x_769_ = v_l_746_;
v_isShared_770_ = v_isSharedCheck_795_;
goto v_resetjp_768_;
}
else
{
lean_dec(v_l_746_);
v___x_769_ = lean_box(0);
v_isShared_770_ = v_isSharedCheck_795_;
goto v_resetjp_768_;
}
v_resetjp_768_:
{
lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___y_774_; lean_object* v___y_775_; lean_object* v___y_776_; lean_object* v___y_785_; 
v___x_771_ = lean_nat_add(v___x_741_, v_size_742_);
v___x_772_ = lean_nat_add(v___x_771_, v_size_743_);
lean_dec(v_size_743_);
if (!lean_is_scalar(v_l_762_))
{
lean_object* v_size_793_; 
v_size_793_ = lean_ctor_get(v_l_762_, 0);
lean_inc(v_size_793_);
v___y_785_ = v_size_793_;
goto v___jp_784_;
}
else
{
lean_object* v___x_794_; 
v___x_794_ = lean_unsigned_to_nat(0u);
v___y_785_ = v___x_794_;
goto v___jp_784_;
}
v___jp_773_:
{
lean_object* v___x_777_; lean_object* v___x_779_; 
v___x_777_ = lean_nat_add(v___y_775_, v___y_776_);
lean_dec(v___y_776_);
lean_dec(v___y_775_);
if (v_isShared_770_ == 0)
{
lean_ctor_set(v___x_769_, 4, v_r_747_);
lean_ctor_set(v___x_769_, 3, v_r_763_);
lean_ctor_set(v___x_769_, 2, v_v_745_);
lean_ctor_set(v___x_769_, 1, v_k_744_);
lean_ctor_set(v___x_769_, 0, v___x_777_);
v___x_779_ = v___x_769_;
goto v_reusejp_778_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v___x_777_);
lean_ctor_set(v_reuseFailAlloc_783_, 1, v_k_744_);
lean_ctor_set(v_reuseFailAlloc_783_, 2, v_v_745_);
lean_ctor_set(v_reuseFailAlloc_783_, 3, v_r_763_);
lean_ctor_set(v_reuseFailAlloc_783_, 4, v_r_747_);
v___x_779_ = v_reuseFailAlloc_783_;
goto v_reusejp_778_;
}
v_reusejp_778_:
{
lean_object* v___x_781_; 
if (v_isShared_758_ == 0)
{
lean_ctor_set(v___x_757_, 4, v___x_779_);
lean_ctor_set(v___x_757_, 3, v___y_774_);
lean_ctor_set(v___x_757_, 2, v_v_761_);
lean_ctor_set(v___x_757_, 1, v_k_760_);
lean_ctor_set(v___x_757_, 0, v___x_772_);
v___x_781_ = v___x_757_;
goto v_reusejp_780_;
}
else
{
lean_object* v_reuseFailAlloc_782_; 
v_reuseFailAlloc_782_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_782_, 0, v___x_772_);
lean_ctor_set(v_reuseFailAlloc_782_, 1, v_k_760_);
lean_ctor_set(v_reuseFailAlloc_782_, 2, v_v_761_);
lean_ctor_set(v_reuseFailAlloc_782_, 3, v___y_774_);
lean_ctor_set(v_reuseFailAlloc_782_, 4, v___x_779_);
v___x_781_ = v_reuseFailAlloc_782_;
goto v_reusejp_780_;
}
v_reusejp_780_:
{
return v___x_781_;
}
}
}
v___jp_784_:
{
lean_object* v___x_786_; lean_object* v___x_788_; 
v___x_786_ = lean_nat_add(v___x_771_, v___y_785_);
lean_dec(v___y_785_);
lean_dec(v___x_771_);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v_l_762_);
lean_ctor_set(v___x_606_, 0, v___x_786_);
v___x_788_ = v___x_606_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_792_; 
v_reuseFailAlloc_792_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_792_, 0, v___x_786_);
lean_ctor_set(v_reuseFailAlloc_792_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_792_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_792_, 3, v_l_603_);
lean_ctor_set(v_reuseFailAlloc_792_, 4, v_l_762_);
v___x_788_ = v_reuseFailAlloc_792_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
lean_object* v___x_789_; 
v___x_789_ = lean_nat_add(v___x_741_, v_size_764_);
if (!lean_is_scalar(v_r_763_))
{
lean_object* v_size_790_; 
v_size_790_ = lean_ctor_get(v_r_763_, 0);
lean_inc(v_size_790_);
v___y_774_ = v___x_788_;
v___y_775_ = v___x_789_;
v___y_776_ = v_size_790_;
goto v___jp_773_;
}
else
{
lean_object* v___x_791_; 
v___x_791_ = lean_unsigned_to_nat(0u);
v___y_774_ = v___x_788_;
v___y_775_ = v___x_789_;
v___y_776_ = v___x_791_;
goto v___jp_773_;
}
}
}
}
}
else
{
lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_805_; 
v___x_801_ = lean_nat_add(v___x_741_, v_size_742_);
v___x_802_ = lean_nat_add(v___x_801_, v_size_743_);
lean_dec(v_size_743_);
v___x_803_ = lean_nat_add(v___x_801_, v_size_759_);
lean_dec(v___x_801_);
if (v_isShared_758_ == 0)
{
lean_ctor_set(v___x_757_, 4, v_l_746_);
lean_ctor_set(v___x_757_, 3, v_l_603_);
lean_ctor_set(v___x_757_, 2, v_v_602_);
lean_ctor_set(v___x_757_, 1, v_k_601_);
lean_ctor_set(v___x_757_, 0, v___x_803_);
v___x_805_ = v___x_757_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_809_; 
v_reuseFailAlloc_809_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_809_, 0, v___x_803_);
lean_ctor_set(v_reuseFailAlloc_809_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_809_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_809_, 3, v_l_603_);
lean_ctor_set(v_reuseFailAlloc_809_, 4, v_l_746_);
v___x_805_ = v_reuseFailAlloc_809_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
lean_object* v___x_807_; 
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v_r_747_);
lean_ctor_set(v___x_606_, 3, v___x_805_);
lean_ctor_set(v___x_606_, 2, v_v_745_);
lean_ctor_set(v___x_606_, 1, v_k_744_);
lean_ctor_set(v___x_606_, 0, v___x_802_);
v___x_807_ = v___x_606_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v___x_802_);
lean_ctor_set(v_reuseFailAlloc_808_, 1, v_k_744_);
lean_ctor_set(v_reuseFailAlloc_808_, 2, v_v_745_);
lean_ctor_set(v_reuseFailAlloc_808_, 3, v___x_805_);
lean_ctor_set(v_reuseFailAlloc_808_, 4, v_r_747_);
v___x_807_ = v_reuseFailAlloc_808_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
return v___x_807_;
}
}
}
}
}
}
else
{
lean_object* v_l_816_; 
v_l_816_ = lean_ctor_get(v_impl_740_, 3);
lean_inc(v_l_816_);
if (!lean_is_scalar(v_l_816_))
{
lean_object* v_r_817_; lean_object* v_k_818_; lean_object* v_v_819_; lean_object* v___x_821_; uint8_t v_isShared_822_; uint8_t v_isSharedCheck_842_; 
v_r_817_ = lean_ctor_get(v_impl_740_, 4);
v_k_818_ = lean_ctor_get(v_impl_740_, 1);
v_v_819_ = lean_ctor_get(v_impl_740_, 2);
v_isSharedCheck_842_ = !lean_is_exclusive(v_impl_740_);
if (v_isSharedCheck_842_ == 0)
{
lean_object* v_unused_843_; lean_object* v_unused_844_; 
v_unused_843_ = lean_ctor_get(v_impl_740_, 3);
lean_dec(v_unused_843_);
v_unused_844_ = lean_ctor_get(v_impl_740_, 0);
lean_dec(v_unused_844_);
v___x_821_ = v_impl_740_;
v_isShared_822_ = v_isSharedCheck_842_;
goto v_resetjp_820_;
}
else
{
lean_inc(v_r_817_);
lean_inc(v_v_819_);
lean_inc(v_k_818_);
lean_dec(v_impl_740_);
v___x_821_ = lean_box(0);
v_isShared_822_ = v_isSharedCheck_842_;
goto v_resetjp_820_;
}
v_resetjp_820_:
{
lean_object* v_k_823_; lean_object* v_v_824_; lean_object* v___x_826_; uint8_t v_isShared_827_; uint8_t v_isSharedCheck_838_; 
v_k_823_ = lean_ctor_get(v_l_816_, 1);
v_v_824_ = lean_ctor_get(v_l_816_, 2);
v_isSharedCheck_838_ = !lean_is_exclusive(v_l_816_);
if (v_isSharedCheck_838_ == 0)
{
lean_object* v_unused_839_; lean_object* v_unused_840_; lean_object* v_unused_841_; 
v_unused_839_ = lean_ctor_get(v_l_816_, 4);
lean_dec(v_unused_839_);
v_unused_840_ = lean_ctor_get(v_l_816_, 3);
lean_dec(v_unused_840_);
v_unused_841_ = lean_ctor_get(v_l_816_, 0);
lean_dec(v_unused_841_);
v___x_826_ = v_l_816_;
v_isShared_827_ = v_isSharedCheck_838_;
goto v_resetjp_825_;
}
else
{
lean_inc(v_v_824_);
lean_inc(v_k_823_);
lean_dec(v_l_816_);
v___x_826_ = lean_box(0);
v_isShared_827_ = v_isSharedCheck_838_;
goto v_resetjp_825_;
}
v_resetjp_825_:
{
lean_object* v___x_828_; lean_object* v___x_830_; 
v___x_828_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_817_, 2);
if (v_isShared_827_ == 0)
{
lean_ctor_set(v___x_826_, 4, v_r_817_);
lean_ctor_set(v___x_826_, 3, v_r_817_);
lean_ctor_set(v___x_826_, 2, v_v_602_);
lean_ctor_set(v___x_826_, 1, v_k_601_);
lean_ctor_set(v___x_826_, 0, v___x_741_);
v___x_830_ = v___x_826_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v___x_741_);
lean_ctor_set(v_reuseFailAlloc_837_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_837_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_837_, 3, v_r_817_);
lean_ctor_set(v_reuseFailAlloc_837_, 4, v_r_817_);
v___x_830_ = v_reuseFailAlloc_837_;
goto v_reusejp_829_;
}
v_reusejp_829_:
{
lean_object* v___x_832_; 
lean_inc(v_r_817_);
if (v_isShared_822_ == 0)
{
lean_ctor_set(v___x_821_, 3, v_r_817_);
lean_ctor_set(v___x_821_, 0, v___x_741_);
v___x_832_ = v___x_821_;
goto v_reusejp_831_;
}
else
{
lean_object* v_reuseFailAlloc_836_; 
v_reuseFailAlloc_836_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_836_, 0, v___x_741_);
lean_ctor_set(v_reuseFailAlloc_836_, 1, v_k_818_);
lean_ctor_set(v_reuseFailAlloc_836_, 2, v_v_819_);
lean_ctor_set(v_reuseFailAlloc_836_, 3, v_r_817_);
lean_ctor_set(v_reuseFailAlloc_836_, 4, v_r_817_);
v___x_832_ = v_reuseFailAlloc_836_;
goto v_reusejp_831_;
}
v_reusejp_831_:
{
lean_object* v___x_834_; 
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v___x_832_);
lean_ctor_set(v___x_606_, 3, v___x_830_);
lean_ctor_set(v___x_606_, 2, v_v_824_);
lean_ctor_set(v___x_606_, 1, v_k_823_);
lean_ctor_set(v___x_606_, 0, v___x_828_);
v___x_834_ = v___x_606_;
goto v_reusejp_833_;
}
else
{
lean_object* v_reuseFailAlloc_835_; 
v_reuseFailAlloc_835_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_835_, 0, v___x_828_);
lean_ctor_set(v_reuseFailAlloc_835_, 1, v_k_823_);
lean_ctor_set(v_reuseFailAlloc_835_, 2, v_v_824_);
lean_ctor_set(v_reuseFailAlloc_835_, 3, v___x_830_);
lean_ctor_set(v_reuseFailAlloc_835_, 4, v___x_832_);
v___x_834_ = v_reuseFailAlloc_835_;
goto v_reusejp_833_;
}
v_reusejp_833_:
{
return v___x_834_;
}
}
}
}
}
}
else
{
lean_object* v_r_845_; 
v_r_845_ = lean_ctor_get(v_impl_740_, 4);
lean_inc(v_r_845_);
if (!lean_is_scalar(v_r_845_))
{
lean_object* v_k_846_; lean_object* v_v_847_; lean_object* v___x_849_; uint8_t v_isShared_850_; uint8_t v_isSharedCheck_858_; 
v_k_846_ = lean_ctor_get(v_impl_740_, 1);
v_v_847_ = lean_ctor_get(v_impl_740_, 2);
v_isSharedCheck_858_ = !lean_is_exclusive(v_impl_740_);
if (v_isSharedCheck_858_ == 0)
{
lean_object* v_unused_859_; lean_object* v_unused_860_; lean_object* v_unused_861_; 
v_unused_859_ = lean_ctor_get(v_impl_740_, 4);
lean_dec(v_unused_859_);
v_unused_860_ = lean_ctor_get(v_impl_740_, 3);
lean_dec(v_unused_860_);
v_unused_861_ = lean_ctor_get(v_impl_740_, 0);
lean_dec(v_unused_861_);
v___x_849_ = v_impl_740_;
v_isShared_850_ = v_isSharedCheck_858_;
goto v_resetjp_848_;
}
else
{
lean_inc(v_v_847_);
lean_inc(v_k_846_);
lean_dec(v_impl_740_);
v___x_849_ = lean_box(0);
v_isShared_850_ = v_isSharedCheck_858_;
goto v_resetjp_848_;
}
v_resetjp_848_:
{
lean_object* v___x_851_; lean_object* v___x_853_; 
v___x_851_ = lean_unsigned_to_nat(3u);
if (v_isShared_850_ == 0)
{
lean_ctor_set(v___x_849_, 4, v_l_816_);
lean_ctor_set(v___x_849_, 2, v_v_602_);
lean_ctor_set(v___x_849_, 1, v_k_601_);
lean_ctor_set(v___x_849_, 0, v___x_741_);
v___x_853_ = v___x_849_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v___x_741_);
lean_ctor_set(v_reuseFailAlloc_857_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_857_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_857_, 3, v_l_816_);
lean_ctor_set(v_reuseFailAlloc_857_, 4, v_l_816_);
v___x_853_ = v_reuseFailAlloc_857_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
lean_object* v___x_855_; 
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v_r_845_);
lean_ctor_set(v___x_606_, 3, v___x_853_);
lean_ctor_set(v___x_606_, 2, v_v_847_);
lean_ctor_set(v___x_606_, 1, v_k_846_);
lean_ctor_set(v___x_606_, 0, v___x_851_);
v___x_855_ = v___x_606_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v___x_851_);
lean_ctor_set(v_reuseFailAlloc_856_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_856_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_856_, 3, v___x_853_);
lean_ctor_set(v_reuseFailAlloc_856_, 4, v_r_845_);
v___x_855_ = v_reuseFailAlloc_856_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
return v___x_855_;
}
}
}
}
else
{
lean_object* v___x_862_; lean_object* v___x_864_; 
v___x_862_ = lean_unsigned_to_nat(2u);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v_impl_740_);
lean_ctor_set(v___x_606_, 3, v_r_845_);
lean_ctor_set(v___x_606_, 0, v___x_862_);
v___x_864_ = v___x_606_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_865_; 
v_reuseFailAlloc_865_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_865_, 0, v___x_862_);
lean_ctor_set(v_reuseFailAlloc_865_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_865_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_865_, 3, v_r_845_);
lean_ctor_set(v_reuseFailAlloc_865_, 4, v_impl_740_);
v___x_864_ = v_reuseFailAlloc_865_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
return v___x_864_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_867_; lean_object* v___x_868_; 
v___x_867_ = lean_unsigned_to_nat(1u);
v___x_868_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_868_, 0, v___x_867_);
lean_ctor_set(v___x_868_, 1, v_k_597_);
lean_ctor_set(v___x_868_, 2, v_v_598_);
lean_ctor_set(v___x_868_, 3, v_t_599_);
lean_ctor_set(v___x_868_, 4, v_t_599_);
return v___x_868_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(lean_object* v_m_869_, lean_object* v_a_870_){
_start:
{
lean_object* v_buckets_871_; lean_object* v___x_872_; uint64_t v___x_873_; uint64_t v___x_874_; uint64_t v___x_875_; uint64_t v_fold_876_; uint64_t v___x_877_; uint64_t v___x_878_; uint64_t v___x_879_; size_t v___x_880_; size_t v___x_881_; size_t v___x_882_; size_t v___x_883_; size_t v___x_884_; lean_object* v___x_885_; uint8_t v___x_886_; 
v_buckets_871_ = lean_ctor_get(v_m_869_, 1);
v___x_872_ = lean_array_get_size(v_buckets_871_);
v___x_873_ = l_Lean_instHashableFVarId_hash(v_a_870_);
v___x_874_ = 32ULL;
v___x_875_ = lean_uint64_shift_right(v___x_873_, v___x_874_);
v_fold_876_ = lean_uint64_xor(v___x_873_, v___x_875_);
v___x_877_ = 16ULL;
v___x_878_ = lean_uint64_shift_right(v_fold_876_, v___x_877_);
v___x_879_ = lean_uint64_xor(v_fold_876_, v___x_878_);
v___x_880_ = lean_uint64_to_usize(v___x_879_);
v___x_881_ = lean_usize_of_nat(v___x_872_);
v___x_882_ = ((size_t)1ULL);
v___x_883_ = lean_usize_sub(v___x_881_, v___x_882_);
v___x_884_ = lean_usize_land(v___x_880_, v___x_883_);
v___x_885_ = lean_array_uget_borrowed(v_buckets_871_, v___x_884_);
v___x_886_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_870_, v___x_885_);
return v___x_886_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg___boxed(lean_object* v_m_887_, lean_object* v_a_888_){
_start:
{
uint8_t v_res_889_; lean_object* v_r_890_; 
v_res_889_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_m_887_, v_a_888_);
lean_dec(v_a_888_);
lean_dec_ref(v_m_887_);
v_r_890_ = lean_box(v_res_889_);
return v_r_890_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(lean_object* v_ctx_891_, lean_object* v_parents_892_, lean_object* v_child_893_){
_start:
{
lean_object* v_resetTargets_894_; lean_object* v_unconditionalBorrows_895_; lean_object* v_derivedValMap_896_; lean_object* v_varMap_897_; lean_object* v_jpLiveVarMap_898_; lean_object* v_idx_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_922_; 
v_resetTargets_894_ = lean_ctor_get(v_ctx_891_, 0);
v_unconditionalBorrows_895_ = lean_ctor_get(v_ctx_891_, 1);
v_derivedValMap_896_ = lean_ctor_get(v_ctx_891_, 2);
v_varMap_897_ = lean_ctor_get(v_ctx_891_, 3);
v_jpLiveVarMap_898_ = lean_ctor_get(v_ctx_891_, 4);
v_idx_899_ = lean_ctor_get(v_ctx_891_, 5);
v_isSharedCheck_922_ = !lean_is_exclusive(v_ctx_891_);
if (v_isSharedCheck_922_ == 0)
{
v___x_901_ = v_ctx_891_;
v_isShared_902_ = v_isSharedCheck_922_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_idx_899_);
lean_inc(v_jpLiveVarMap_898_);
lean_inc(v_varMap_897_);
lean_inc(v_derivedValMap_896_);
lean_inc(v_unconditionalBorrows_895_);
lean_inc(v_resetTargets_894_);
lean_dec(v_ctx_891_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_922_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v_derivedValMap_905_; uint8_t v___x_906_; 
v___x_903_ = lean_box(0);
lean_inc_ref(v_parents_892_);
v___x_904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_904_, 0, v_parents_892_);
lean_ctor_set(v___x_904_, 1, v___x_903_);
lean_inc(v_child_893_);
v_derivedValMap_905_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_child_893_, v___x_904_, v_derivedValMap_896_);
v___x_906_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_resetTargets_894_, v_child_893_);
if (v___x_906_ == 0)
{
lean_object* v___x_907_; lean_object* v___x_908_; uint8_t v___x_909_; 
v___x_907_ = lean_unsigned_to_nat(0u);
v___x_908_ = lean_array_get_size(v_parents_892_);
v___x_909_ = lean_nat_dec_lt(v___x_907_, v___x_908_);
if (v___x_909_ == 0)
{
lean_object* v___x_911_; 
lean_dec(v_child_893_);
lean_dec_ref(v_parents_892_);
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 2, v_derivedValMap_905_);
v___x_911_ = v___x_901_;
goto v_reusejp_910_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v_resetTargets_894_);
lean_ctor_set(v_reuseFailAlloc_912_, 1, v_unconditionalBorrows_895_);
lean_ctor_set(v_reuseFailAlloc_912_, 2, v_derivedValMap_905_);
lean_ctor_set(v_reuseFailAlloc_912_, 3, v_varMap_897_);
lean_ctor_set(v_reuseFailAlloc_912_, 4, v_jpLiveVarMap_898_);
lean_ctor_set(v_reuseFailAlloc_912_, 5, v_idx_899_);
v___x_911_ = v_reuseFailAlloc_912_;
goto v_reusejp_910_;
}
v_reusejp_910_:
{
return v___x_911_;
}
}
else
{
size_t v___x_913_; size_t v___x_914_; lean_object* v___x_915_; lean_object* v___x_917_; 
v___x_913_ = ((size_t)0ULL);
v___x_914_ = lean_usize_of_nat(v___x_908_);
v___x_915_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3(v_child_893_, v_parents_892_, v___x_913_, v___x_914_, v_derivedValMap_905_);
lean_dec_ref(v_parents_892_);
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 2, v___x_915_);
v___x_917_ = v___x_901_;
goto v_reusejp_916_;
}
else
{
lean_object* v_reuseFailAlloc_918_; 
v_reuseFailAlloc_918_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_918_, 0, v_resetTargets_894_);
lean_ctor_set(v_reuseFailAlloc_918_, 1, v_unconditionalBorrows_895_);
lean_ctor_set(v_reuseFailAlloc_918_, 2, v___x_915_);
lean_ctor_set(v_reuseFailAlloc_918_, 3, v_varMap_897_);
lean_ctor_set(v_reuseFailAlloc_918_, 4, v_jpLiveVarMap_898_);
lean_ctor_set(v_reuseFailAlloc_918_, 5, v_idx_899_);
v___x_917_ = v_reuseFailAlloc_918_;
goto v_reusejp_916_;
}
v_reusejp_916_:
{
return v___x_917_;
}
}
}
else
{
lean_object* v___x_920_; 
lean_dec(v_child_893_);
lean_dec_ref(v_parents_892_);
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 2, v_derivedValMap_905_);
v___x_920_ = v___x_901_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v_resetTargets_894_);
lean_ctor_set(v_reuseFailAlloc_921_, 1, v_unconditionalBorrows_895_);
lean_ctor_set(v_reuseFailAlloc_921_, 2, v_derivedValMap_905_);
lean_ctor_set(v_reuseFailAlloc_921_, 3, v_varMap_897_);
lean_ctor_set(v_reuseFailAlloc_921_, 4, v_jpLiveVarMap_898_);
lean_ctor_set(v_reuseFailAlloc_921_, 5, v_idx_899_);
v___x_920_ = v_reuseFailAlloc_921_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
return v___x_920_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1(lean_object* v_00_u03b2_923_, lean_object* v_k_924_, lean_object* v_v_925_, lean_object* v_t_926_, lean_object* v_hl_927_){
_start:
{
lean_object* v___x_928_; 
v___x_928_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_k_924_, v_v_925_, v_t_926_);
return v___x_928_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2(lean_object* v_00_u03b2_929_, lean_object* v_m_930_, lean_object* v_a_931_){
_start:
{
uint8_t v___x_932_; 
v___x_932_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_m_930_, v_a_931_);
return v___x_932_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___boxed(lean_object* v_00_u03b2_933_, lean_object* v_m_934_, lean_object* v_a_935_){
_start:
{
uint8_t v_res_936_; lean_object* v_r_937_; 
v_res_936_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2(v_00_u03b2_933_, v_m_934_, v_a_935_);
lean_dec(v_a_935_);
lean_dec_ref(v_m_934_);
v_r_937_ = lean_box(v_res_936_);
return v_r_937_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(lean_object* v_ctx_938_, lean_object* v_fvarId_939_){
_start:
{
lean_object* v_resetTargets_940_; lean_object* v_unconditionalBorrows_941_; lean_object* v_derivedValMap_942_; lean_object* v_varMap_943_; lean_object* v_jpLiveVarMap_944_; lean_object* v_idx_945_; lean_object* v___x_947_; uint8_t v_isShared_948_; uint8_t v_isSharedCheck_953_; 
v_resetTargets_940_ = lean_ctor_get(v_ctx_938_, 0);
v_unconditionalBorrows_941_ = lean_ctor_get(v_ctx_938_, 1);
v_derivedValMap_942_ = lean_ctor_get(v_ctx_938_, 2);
v_varMap_943_ = lean_ctor_get(v_ctx_938_, 3);
v_jpLiveVarMap_944_ = lean_ctor_get(v_ctx_938_, 4);
v_idx_945_ = lean_ctor_get(v_ctx_938_, 5);
v_isSharedCheck_953_ = !lean_is_exclusive(v_ctx_938_);
if (v_isSharedCheck_953_ == 0)
{
v___x_947_ = v_ctx_938_;
v_isShared_948_ = v_isSharedCheck_953_;
goto v_resetjp_946_;
}
else
{
lean_inc(v_idx_945_);
lean_inc(v_jpLiveVarMap_944_);
lean_inc(v_varMap_943_);
lean_inc(v_derivedValMap_942_);
lean_inc(v_unconditionalBorrows_941_);
lean_inc(v_resetTargets_940_);
lean_dec(v_ctx_938_);
v___x_947_ = lean_box(0);
v_isShared_948_ = v_isSharedCheck_953_;
goto v_resetjp_946_;
}
v_resetjp_946_:
{
lean_object* v___x_949_; lean_object* v___x_951_; 
v___x_949_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_949_, 0, v_fvarId_939_);
lean_ctor_set(v___x_949_, 1, v_unconditionalBorrows_941_);
if (v_isShared_948_ == 0)
{
lean_ctor_set(v___x_947_, 1, v___x_949_);
v___x_951_ = v___x_947_;
goto v_reusejp_950_;
}
else
{
lean_object* v_reuseFailAlloc_952_; 
v_reuseFailAlloc_952_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_952_, 0, v_resetTargets_940_);
lean_ctor_set(v_reuseFailAlloc_952_, 1, v___x_949_);
lean_ctor_set(v_reuseFailAlloc_952_, 2, v_derivedValMap_942_);
lean_ctor_set(v_reuseFailAlloc_952_, 3, v_varMap_943_);
lean_ctor_set(v_reuseFailAlloc_952_, 4, v_jpLiveVarMap_944_);
lean_ctor_set(v_reuseFailAlloc_952_, 5, v_idx_945_);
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
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(lean_object* v_t_954_, lean_object* v_k_955_){
_start:
{
if (!lean_is_scalar(v_t_954_))
{
lean_object* v_k_956_; lean_object* v_v_957_; lean_object* v_l_958_; lean_object* v_r_959_; uint8_t v___x_960_; 
v_k_956_ = lean_ctor_get(v_t_954_, 1);
v_v_957_ = lean_ctor_get(v_t_954_, 2);
v_l_958_ = lean_ctor_get(v_t_954_, 3);
v_r_959_ = lean_ctor_get(v_t_954_, 4);
v___x_960_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_955_, v_k_956_);
switch(v___x_960_)
{
case 0:
{
v_t_954_ = v_l_958_;
goto _start;
}
case 1:
{
lean_object* v___x_962_; 
lean_inc(v_v_957_);
v___x_962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_962_, 0, v_v_957_);
return v___x_962_;
}
case 2:
{
v_t_954_ = v_r_959_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_964_; 
v___x_964_ = lean_box(0);
return v___x_964_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg___boxed(lean_object* v_t_965_, lean_object* v_k_966_){
_start:
{
lean_object* v_res_967_; 
v_res_967_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_t_965_, v_k_966_);
lean_dec(v_k_966_);
lean_dec(v_t_965_);
return v_res_967_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1(lean_object* v_ctx_968_, lean_object* v_as_969_, size_t v_i_970_, size_t v_stop_971_, lean_object* v_b_972_){
_start:
{
lean_object* v___y_974_; uint8_t v___x_978_; 
v___x_978_ = lean_usize_dec_eq(v_i_970_, v_stop_971_);
if (v___x_978_ == 0)
{
lean_object* v_varMap_979_; lean_object* v___x_980_; lean_object* v___x_981_; 
v_varMap_979_ = lean_ctor_get(v_ctx_968_, 3);
v___x_980_ = lean_array_uget_borrowed(v_as_969_, v_i_970_);
v___x_981_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_varMap_979_, v___x_980_);
if (!lean_is_scalar(v___x_981_))
{
lean_object* v_val_982_; uint8_t v_isPossibleRef_983_; 
v_val_982_ = lean_ctor_get(v___x_981_, 0);
lean_inc(v_val_982_);
lean_dec_ref_known(v___x_981_, 1);
v_isPossibleRef_983_ = lean_ctor_get_uint8(v_val_982_, sizeof(void*)*2);
lean_dec(v_val_982_);
if (v_isPossibleRef_983_ == 0)
{
v___y_974_ = v_b_972_;
goto v___jp_973_;
}
else
{
lean_object* v___x_984_; 
lean_inc(v___x_980_);
v___x_984_ = lean_array_push(v_b_972_, v___x_980_);
v___y_974_ = v___x_984_;
goto v___jp_973_;
}
}
else
{
v___y_974_ = v_b_972_;
goto v___jp_973_;
}
}
else
{
return v_b_972_;
}
v___jp_973_:
{
size_t v___x_975_; size_t v___x_976_; 
v___x_975_ = ((size_t)1ULL);
v___x_976_ = lean_usize_add(v_i_970_, v___x_975_);
v_i_970_ = v___x_976_;
v_b_972_ = v___y_974_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1___boxed(lean_object* v_ctx_985_, lean_object* v_as_986_, lean_object* v_i_987_, lean_object* v_stop_988_, lean_object* v_b_989_){
_start:
{
size_t v_i_boxed_990_; size_t v_stop_boxed_991_; lean_object* v_res_992_; 
v_i_boxed_990_ = lean_unbox_usize(v_i_987_);
lean_dec(v_i_987_);
v_stop_boxed_991_ = lean_unbox_usize(v_stop_988_);
lean_dec(v_stop_988_);
v_res_992_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1(v_ctx_985_, v_as_986_, v_i_boxed_990_, v_stop_boxed_991_, v_b_989_);
lean_dec_ref(v_as_986_);
lean_dec_ref(v_ctx_985_);
return v_res_992_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(lean_object* v_ctx_995_, lean_object* v_parents_996_, lean_object* v_decl_997_){
_start:
{
lean_object* v_fvarId_998_; lean_object* v_type_999_; uint8_t v___x_1000_; 
v_fvarId_998_ = lean_ctor_get(v_decl_997_, 0);
lean_inc(v_fvarId_998_);
v_type_999_ = lean_ctor_get(v_decl_997_, 2);
lean_inc_ref(v_type_999_);
lean_dec_ref(v_decl_997_);
v___x_1000_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_999_);
lean_dec_ref(v_type_999_);
if (v___x_1000_ == 0)
{
lean_dec(v_fvarId_998_);
return v_ctx_995_;
}
else
{
lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; uint8_t v___x_1004_; 
v___x_1001_ = lean_unsigned_to_nat(0u);
v___x_1002_ = lean_array_get_size(v_parents_996_);
v___x_1003_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1004_ = lean_nat_dec_lt(v___x_1001_, v___x_1002_);
if (v___x_1004_ == 0)
{
lean_object* v___x_1005_; 
v___x_1005_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_995_, v___x_1003_, v_fvarId_998_);
return v___x_1005_;
}
else
{
size_t v___x_1006_; size_t v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; 
v___x_1006_ = ((size_t)0ULL);
v___x_1007_ = lean_usize_of_nat(v___x_1002_);
v___x_1008_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1(v_ctx_995_, v_parents_996_, v___x_1006_, v___x_1007_, v___x_1003_);
v___x_1009_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_995_, v___x_1008_, v_fvarId_998_);
return v___x_1009_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___boxed(lean_object* v_ctx_1010_, lean_object* v_parents_1011_, lean_object* v_decl_1012_){
_start:
{
lean_object* v_res_1013_; 
v_res_1013_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1010_, v_parents_1011_, v_decl_1012_);
lean_dec_ref(v_parents_1011_);
return v_res_1013_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0(lean_object* v_00_u03b4_1014_, lean_object* v_t_1015_, lean_object* v_k_1016_){
_start:
{
lean_object* v___x_1017_; 
v___x_1017_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_t_1015_, v_k_1016_);
return v___x_1017_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___boxed(lean_object* v_00_u03b4_1018_, lean_object* v_t_1019_, lean_object* v_k_1020_){
_start:
{
lean_object* v_res_1021_; 
v_res_1021_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0(v_00_u03b4_1018_, v_t_1019_, v_k_1020_);
lean_dec(v_k_1020_);
lean_dec(v_t_1019_);
return v_res_1021_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(lean_object* v_as_1022_, size_t v_i_1023_, size_t v_stop_1024_, lean_object* v_b_1025_){
_start:
{
lean_object* v___y_1027_; uint8_t v___x_1031_; 
v___x_1031_ = lean_usize_dec_eq(v_i_1023_, v_stop_1024_);
if (v___x_1031_ == 0)
{
lean_object* v___x_1032_; 
v___x_1032_ = lean_array_uget_borrowed(v_as_1022_, v_i_1023_);
if (!lean_is_scalar(v___x_1032_))
{
lean_object* v_fvarId_1033_; lean_object* v___x_1034_; 
v_fvarId_1033_ = lean_ctor_get(v___x_1032_, 0);
lean_inc(v_fvarId_1033_);
v___x_1034_ = lean_array_push(v_b_1025_, v_fvarId_1033_);
v___y_1027_ = v___x_1034_;
goto v___jp_1026_;
}
else
{
v___y_1027_ = v_b_1025_;
goto v___jp_1026_;
}
}
else
{
return v_b_1025_;
}
v___jp_1026_:
{
size_t v___x_1028_; size_t v___x_1029_; 
v___x_1028_ = ((size_t)1ULL);
v___x_1029_ = lean_usize_add(v_i_1023_, v___x_1028_);
v_i_1023_ = v___x_1029_;
v_b_1025_ = v___y_1027_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0___boxed(lean_object* v_as_1035_, lean_object* v_i_1036_, lean_object* v_stop_1037_, lean_object* v_b_1038_){
_start:
{
size_t v_i_boxed_1039_; size_t v_stop_boxed_1040_; lean_object* v_res_1041_; 
v_i_boxed_1039_ = lean_unbox_usize(v_i_1036_);
lean_dec(v_i_1036_);
v_stop_boxed_1040_ = lean_unbox_usize(v_stop_1037_);
lean_dec(v_stop_1037_);
v_res_1041_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(v_as_1035_, v_i_boxed_1039_, v_stop_boxed_1040_, v_b_1038_);
lean_dec_ref(v_as_1035_);
return v_res_1041_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0(lean_object* v_as_1042_, lean_object* v_start_1043_, lean_object* v_stop_1044_){
_start:
{
lean_object* v___x_1045_; uint8_t v___x_1046_; 
v___x_1045_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1046_ = lean_nat_dec_lt(v_start_1043_, v_stop_1044_);
if (v___x_1046_ == 0)
{
return v___x_1045_;
}
else
{
lean_object* v___x_1047_; uint8_t v___x_1048_; 
v___x_1047_ = lean_array_get_size(v_as_1042_);
v___x_1048_ = lean_nat_dec_le(v_stop_1044_, v___x_1047_);
if (v___x_1048_ == 0)
{
uint8_t v___x_1049_; 
v___x_1049_ = lean_nat_dec_lt(v_start_1043_, v___x_1047_);
if (v___x_1049_ == 0)
{
return v___x_1045_;
}
else
{
size_t v___x_1050_; size_t v___x_1051_; lean_object* v___x_1052_; 
v___x_1050_ = lean_usize_of_nat(v_start_1043_);
v___x_1051_ = lean_usize_of_nat(v___x_1047_);
v___x_1052_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(v_as_1042_, v___x_1050_, v___x_1051_, v___x_1045_);
return v___x_1052_;
}
}
else
{
size_t v___x_1053_; size_t v___x_1054_; lean_object* v___x_1055_; 
v___x_1053_ = lean_usize_of_nat(v_start_1043_);
v___x_1054_ = lean_usize_of_nat(v_stop_1044_);
v___x_1055_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(v_as_1042_, v___x_1053_, v___x_1054_, v___x_1045_);
return v___x_1055_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0___boxed(lean_object* v_as_1056_, lean_object* v_start_1057_, lean_object* v_stop_1058_){
_start:
{
lean_object* v_res_1059_; 
v_res_1059_ = l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0(v_as_1056_, v_start_1057_, v_stop_1058_);
lean_dec(v_stop_1058_);
lean_dec(v_start_1057_);
lean_dec_ref(v_as_1056_);
return v_res_1059_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(lean_object* v_ctx_1064_, lean_object* v_decl_1065_){
_start:
{
lean_object* v_args_1067_; lean_object* v_fvarId_1078_; lean_object* v_value_1079_; 
v_fvarId_1078_ = lean_ctor_get(v_decl_1065_, 0);
v_value_1079_ = lean_ctor_get(v_decl_1065_, 3);
switch(lean_obj_tag(v_value_1079_))
{
case 6:
{
lean_object* v_var_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; 
v_var_1084_ = lean_ctor_get(v_value_1079_, 1);
v___x_1085_ = lean_unsigned_to_nat(1u);
v___x_1086_ = lean_mk_empty_array_with_capacity(v___x_1085_);
lean_inc(v_var_1084_);
v___x_1087_ = lean_array_push(v___x_1086_, v_var_1084_);
v___x_1088_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1064_, v___x_1087_, v_decl_1065_);
lean_dec_ref(v___x_1087_);
return v___x_1088_;
}
case 9:
{
lean_object* v_fn_1089_; 
v_fn_1089_ = lean_ctor_get(v_value_1079_, 0);
if (lean_obj_tag(v_fn_1089_) == 1)
{
lean_object* v_pre_1090_; 
v_pre_1090_ = lean_ctor_get(v_fn_1089_, 0);
if (lean_obj_tag(v_pre_1090_) == 1)
{
lean_object* v_pre_1091_; 
v_pre_1091_ = lean_ctor_get(v_pre_1090_, 0);
if (lean_obj_tag(v_pre_1091_) == 0)
{
lean_object* v_args_1092_; lean_object* v_str_1093_; lean_object* v_str_1094_; lean_object* v___x_1095_; uint8_t v___x_1096_; 
v_args_1092_ = lean_ctor_get(v_value_1079_, 1);
v_str_1093_ = lean_ctor_get(v_fn_1089_, 1);
v_str_1094_ = lean_ctor_get(v_pre_1090_, 1);
v___x_1095_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__0));
v___x_1096_ = lean_string_dec_eq(v_str_1094_, v___x_1095_);
if (v___x_1096_ == 0)
{
lean_object* v___x_1097_; lean_object* v___x_1098_; uint8_t v___x_1099_; 
v___x_1097_ = lean_array_get_size(v_args_1092_);
v___x_1098_ = lean_unsigned_to_nat(0u);
v___x_1099_ = lean_nat_dec_eq(v___x_1097_, v___x_1098_);
if (v___x_1099_ == 0)
{
goto v___jp_1075_;
}
else
{
lean_inc(v_fvarId_1078_);
goto v___jp_1080_;
}
}
else
{
lean_object* v___x_1100_; uint8_t v___x_1101_; 
v___x_1100_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__1));
v___x_1101_ = lean_string_dec_eq(v_str_1093_, v___x_1100_);
if (v___x_1101_ == 0)
{
lean_object* v___x_1102_; uint8_t v___x_1103_; 
v___x_1102_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__2));
v___x_1103_ = lean_string_dec_eq(v_str_1093_, v___x_1102_);
if (v___x_1103_ == 0)
{
lean_object* v___x_1104_; uint8_t v___x_1105_; 
v___x_1104_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__3));
v___x_1105_ = lean_string_dec_eq(v_str_1093_, v___x_1104_);
if (v___x_1105_ == 0)
{
lean_object* v___x_1106_; lean_object* v___x_1107_; uint8_t v___x_1108_; 
v___x_1106_ = lean_array_get_size(v_args_1092_);
v___x_1107_ = lean_unsigned_to_nat(0u);
v___x_1108_ = lean_nat_dec_eq(v___x_1106_, v___x_1107_);
if (v___x_1108_ == 0)
{
goto v___jp_1075_;
}
else
{
lean_inc(v_fvarId_1078_);
goto v___jp_1080_;
}
}
else
{
lean_inc_ref(v_args_1092_);
v_args_1067_ = v_args_1092_;
goto v___jp_1066_;
}
}
else
{
lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v_parents_1119_; lean_object* v___x_1120_; 
v___x_1109_ = lean_box(0);
v___x_1110_ = lean_unsigned_to_nat(1u);
v___x_1111_ = lean_array_get_borrowed(v___x_1109_, v_args_1092_, v___x_1110_);
v___x_1112_ = lean_unsigned_to_nat(2u);
v___x_1113_ = lean_array_get_borrowed(v___x_1109_, v_args_1092_, v___x_1112_);
v___x_1114_ = lean_mk_empty_array_with_capacity(v___x_1112_);
lean_inc(v___x_1111_);
v___x_1115_ = lean_array_push(v___x_1114_, v___x_1111_);
lean_inc(v___x_1113_);
v___x_1116_ = lean_array_push(v___x_1115_, v___x_1113_);
v___x_1117_ = lean_unsigned_to_nat(0u);
v___x_1118_ = lean_array_get_size(v___x_1116_);
v_parents_1119_ = l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0(v___x_1116_, v___x_1117_, v___x_1118_);
lean_dec_ref(v___x_1116_);
v___x_1120_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1064_, v_parents_1119_, v_decl_1065_);
lean_dec_ref(v_parents_1119_);
return v___x_1120_;
}
}
else
{
lean_inc_ref(v_args_1092_);
v_args_1067_ = v_args_1092_;
goto v___jp_1066_;
}
}
}
else
{
lean_object* v_args_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; uint8_t v___x_1124_; 
v_args_1121_ = lean_ctor_get(v_value_1079_, 1);
v___x_1122_ = lean_array_get_size(v_args_1121_);
v___x_1123_ = lean_unsigned_to_nat(0u);
v___x_1124_ = lean_nat_dec_eq(v___x_1122_, v___x_1123_);
if (v___x_1124_ == 0)
{
goto v___jp_1075_;
}
else
{
lean_inc(v_fvarId_1078_);
goto v___jp_1080_;
}
}
}
else
{
lean_object* v_args_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; uint8_t v___x_1128_; 
v_args_1125_ = lean_ctor_get(v_value_1079_, 1);
v___x_1126_ = lean_array_get_size(v_args_1125_);
v___x_1127_ = lean_unsigned_to_nat(0u);
v___x_1128_ = lean_nat_dec_eq(v___x_1126_, v___x_1127_);
if (v___x_1128_ == 0)
{
goto v___jp_1075_;
}
else
{
lean_inc(v_fvarId_1078_);
goto v___jp_1080_;
}
}
}
else
{
lean_object* v_args_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; uint8_t v___x_1132_; 
v_args_1129_ = lean_ctor_get(v_value_1079_, 1);
v___x_1130_ = lean_array_get_size(v_args_1129_);
v___x_1131_ = lean_unsigned_to_nat(0u);
v___x_1132_ = lean_nat_dec_eq(v___x_1130_, v___x_1131_);
if (v___x_1132_ == 0)
{
goto v___jp_1075_;
}
else
{
lean_inc(v_fvarId_1078_);
goto v___jp_1080_;
}
}
}
case 5:
{
lean_object* v___x_1133_; lean_object* v___x_1134_; 
v___x_1133_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1134_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1064_, v___x_1133_, v_decl_1065_);
return v___x_1134_;
}
case 12:
{
lean_object* v___x_1135_; lean_object* v___x_1136_; 
v___x_1135_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1136_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1064_, v___x_1135_, v_decl_1065_);
return v___x_1136_;
}
default: 
{
lean_dec_ref(v_decl_1065_);
return v_ctx_1064_;
}
}
v___jp_1066_:
{
lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; 
v___x_1068_ = lean_box(0);
v___x_1069_ = lean_unsigned_to_nat(1u);
v___x_1070_ = lean_array_get(v___x_1068_, v_args_1067_, v___x_1069_);
lean_dec_ref(v_args_1067_);
if (lean_obj_tag(v___x_1070_) == 1)
{
lean_object* v_fvarId_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; 
v_fvarId_1071_ = lean_ctor_get(v___x_1070_, 0);
lean_inc(v_fvarId_1071_);
lean_dec_ref_known(v___x_1070_, 1);
v___x_1072_ = lean_mk_empty_array_with_capacity(v___x_1069_);
v___x_1073_ = lean_array_push(v___x_1072_, v_fvarId_1071_);
v___x_1074_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1064_, v___x_1073_, v_decl_1065_);
lean_dec_ref(v___x_1073_);
return v___x_1074_;
}
else
{
lean_dec(v___x_1070_);
lean_dec_ref(v_decl_1065_);
return v_ctx_1064_;
}
}
v___jp_1075_:
{
lean_object* v___x_1076_; lean_object* v___x_1077_; 
v___x_1076_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1077_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1064_, v___x_1076_, v_decl_1065_);
return v___x_1077_;
}
v___jp_1080_:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; 
v___x_1081_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1082_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1064_, v___x_1081_, v_decl_1065_);
v___x_1083_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(v___x_1082_, v_fvarId_1078_);
return v___x_1083_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___lam__0(lean_object* v_x1_1137_, lean_object* v_x2_1138_){
_start:
{
lean_object* v_resetTargets_1139_; lean_object* v_unconditionalBorrows_1140_; lean_object* v_derivedValMap_1141_; lean_object* v_varMap_1142_; lean_object* v_jpLiveVarMap_1143_; lean_object* v_idx_1144_; lean_object* v___x_1146_; uint8_t v_isShared_1147_; uint8_t v_isSharedCheck_1165_; 
v_resetTargets_1139_ = lean_ctor_get(v_x1_1137_, 0);
v_unconditionalBorrows_1140_ = lean_ctor_get(v_x1_1137_, 1);
v_derivedValMap_1141_ = lean_ctor_get(v_x1_1137_, 2);
v_varMap_1142_ = lean_ctor_get(v_x1_1137_, 3);
v_jpLiveVarMap_1143_ = lean_ctor_get(v_x1_1137_, 4);
v_idx_1144_ = lean_ctor_get(v_x1_1137_, 5);
v_isSharedCheck_1165_ = !lean_is_exclusive(v_x1_1137_);
if (v_isSharedCheck_1165_ == 0)
{
v___x_1146_ = v_x1_1137_;
v_isShared_1147_ = v_isSharedCheck_1165_;
goto v_resetjp_1145_;
}
else
{
lean_inc(v_idx_1144_);
lean_inc(v_jpLiveVarMap_1143_);
lean_inc(v_varMap_1142_);
lean_inc(v_derivedValMap_1141_);
lean_inc(v_unconditionalBorrows_1140_);
lean_inc(v_resetTargets_1139_);
lean_dec(v_x1_1137_);
v___x_1146_ = lean_box(0);
v_isShared_1147_ = v_isSharedCheck_1165_;
goto v_resetjp_1145_;
}
v_resetjp_1145_:
{
lean_object* v_fvarId_1148_; lean_object* v_type_1149_; uint8_t v_borrow_1150_; uint8_t v___x_1151_; uint8_t v___x_1152_; uint8_t v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v_varMap_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v_ctx_1160_; 
v_fvarId_1148_ = lean_ctor_get(v_x2_1138_, 0);
lean_inc_n(v_fvarId_1148_, 2);
v_type_1149_ = lean_ctor_get(v_x2_1138_, 2);
lean_inc_ref(v_type_1149_);
v_borrow_1150_ = lean_ctor_get_uint8(v_x2_1138_, sizeof(void*)*3);
lean_dec_ref(v_x2_1138_);
v___x_1151_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1149_);
v___x_1152_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_1149_);
lean_dec_ref(v_type_1149_);
v___x_1153_ = 0;
v___x_1154_ = lean_box(0);
lean_inc(v_idx_1144_);
v___x_1155_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_1155_, 0, v_idx_1144_);
lean_ctor_set(v___x_1155_, 1, v___x_1154_);
lean_ctor_set_uint8(v___x_1155_, sizeof(void*)*2, v___x_1151_);
lean_ctor_set_uint8(v___x_1155_, sizeof(void*)*2 + 1, v___x_1152_);
lean_ctor_set_uint8(v___x_1155_, sizeof(void*)*2 + 2, v___x_1153_);
v_varMap_1156_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1148_, v___x_1155_, v_varMap_1142_);
v___x_1157_ = lean_unsigned_to_nat(1u);
v___x_1158_ = lean_nat_add(v_idx_1144_, v___x_1157_);
lean_dec(v_idx_1144_);
if (v_isShared_1147_ == 0)
{
lean_ctor_set(v___x_1146_, 5, v___x_1158_);
lean_ctor_set(v___x_1146_, 3, v_varMap_1156_);
v_ctx_1160_ = v___x_1146_;
goto v_reusejp_1159_;
}
else
{
lean_object* v_reuseFailAlloc_1164_; 
v_reuseFailAlloc_1164_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1164_, 0, v_resetTargets_1139_);
lean_ctor_set(v_reuseFailAlloc_1164_, 1, v_unconditionalBorrows_1140_);
lean_ctor_set(v_reuseFailAlloc_1164_, 2, v_derivedValMap_1141_);
lean_ctor_set(v_reuseFailAlloc_1164_, 3, v_varMap_1156_);
lean_ctor_set(v_reuseFailAlloc_1164_, 4, v_jpLiveVarMap_1143_);
lean_ctor_set(v_reuseFailAlloc_1164_, 5, v___x_1158_);
v_ctx_1160_ = v_reuseFailAlloc_1164_;
goto v_reusejp_1159_;
}
v_reusejp_1159_:
{
lean_object* v___x_1161_; lean_object* v_ctx_1162_; 
v___x_1161_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
lean_inc(v_fvarId_1148_);
v_ctx_1162_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_1160_, v___x_1161_, v_fvarId_1148_);
if (v_borrow_1150_ == 0)
{
lean_dec(v_fvarId_1148_);
return v_ctx_1162_;
}
else
{
if (v___x_1151_ == 0)
{
lean_dec(v_fvarId_1148_);
return v_ctx_1162_;
}
else
{
lean_object* v___x_1163_; 
v___x_1163_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(v_ctx_1162_, v_fvarId_1148_);
return v___x_1163_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg(lean_object* v_ps_1167_, lean_object* v_x_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_){
_start:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; uint8_t v___x_1179_; 
v___x_1176_ = lean_unsigned_to_nat(0u);
v___x_1177_ = lean_array_get_size(v_ps_1167_);
v___x_1178_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v___x_1179_ = lean_nat_dec_lt(v___x_1176_, v___x_1177_);
if (v___x_1179_ == 0)
{
lean_object* v___x_1180_; 
lean_dec_ref(v_ps_1167_);
lean_inc(v_a_1174_);
lean_inc_ref(v_a_1173_);
lean_inc(v_a_1172_);
lean_inc_ref(v_a_1171_);
lean_inc(v_a_1170_);
lean_inc_ref(v_a_1169_);
v___x_1180_ = lean_apply_7(v_x_1168_, v_a_1169_, v_a_1170_, v_a_1171_, v_a_1172_, v_a_1173_, v_a_1174_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1180_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1180_);
lean_dec_ref(v___x_1180_);
return _res;
}
else
{
lean_object* v___f_1181_; size_t v___x_1182_; size_t v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; 
v___f_1181_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___closed__0));
v___x_1182_ = ((size_t)0ULL);
v___x_1183_ = lean_usize_of_nat(v___x_1177_);
lean_inc_ref(v_a_1169_);
v___x_1184_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1178_, v___f_1181_, v_ps_1167_, v___x_1182_, v___x_1183_, v_a_1169_);
lean_inc(v_a_1174_);
lean_inc_ref(v_a_1173_);
lean_inc(v_a_1172_);
lean_inc_ref(v_a_1171_);
lean_inc(v_a_1170_);
v___x_1185_ = lean_apply_7(v_x_1168_, v___x_1184_, v_a_1170_, v_a_1171_, v_a_1172_, v_a_1173_, v_a_1174_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1185_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1185_);
lean_dec_ref(v___x_1185_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___boxed(lean_object* v_ps_1186_, lean_object* v_x_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_){
_start:
{
lean_object* v_res_1195_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg(v_ps_1186_, v_x_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
v_res_1195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1195_, 0, _res.v0);
}
lean_dec(v_a_1193_);
lean_dec_ref(v_a_1192_);
lean_dec(v_a_1191_);
lean_dec_ref(v_a_1190_);
lean_dec(v_a_1189_);
lean_dec_ref(v_a_1188_);
return v_res_1195_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams(lean_object* v_00_u03b1_1196_, lean_object* v_ps_1197_, lean_object* v_x_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_){
_start:
{
lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; uint8_t v___x_1209_; 
v___x_1206_ = lean_unsigned_to_nat(0u);
v___x_1207_ = lean_array_get_size(v_ps_1197_);
v___x_1208_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v___x_1209_ = lean_nat_dec_lt(v___x_1206_, v___x_1207_);
if (v___x_1209_ == 0)
{
lean_object* v___x_1210_; 
lean_dec_ref(v_ps_1197_);
lean_inc(v_a_1204_);
lean_inc_ref(v_a_1203_);
lean_inc(v_a_1202_);
lean_inc_ref(v_a_1201_);
lean_inc(v_a_1200_);
lean_inc_ref(v_a_1199_);
v___x_1210_ = lean_apply_7(v_x_1198_, v_a_1199_, v_a_1200_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1210_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1210_);
lean_dec_ref(v___x_1210_);
return _res;
}
else
{
lean_object* v___f_1211_; size_t v___x_1212_; size_t v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; 
v___f_1211_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___closed__0));
v___x_1212_ = ((size_t)0ULL);
v___x_1213_ = lean_usize_of_nat(v___x_1207_);
lean_inc_ref(v_a_1199_);
v___x_1214_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1208_, v___f_1211_, v_ps_1197_, v___x_1212_, v___x_1213_, v_a_1199_);
lean_inc(v_a_1204_);
lean_inc_ref(v_a_1203_);
lean_inc(v_a_1202_);
lean_inc_ref(v_a_1201_);
lean_inc(v_a_1200_);
v___x_1215_ = lean_apply_7(v_x_1198_, v___x_1214_, v_a_1200_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1215_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1215_);
lean_dec_ref(v___x_1215_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___boxed(lean_object* v_00_u03b1_1216_, lean_object* v_ps_1217_, lean_object* v_x_1218_, lean_object* v_a_1219_, lean_object* v_a_1220_, lean_object* v_a_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_, lean_object* v_a_1225_){
_start:
{
lean_object* v_res_1226_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams(v_00_u03b1_1216_, v_ps_1217_, v_x_1218_, v_a_1219_, v_a_1220_, v_a_1221_, v_a_1222_, v_a_1223_, v_a_1224_);
v_res_1226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1226_, 0, _res.v0);
}
lean_dec(v_a_1224_);
lean_dec_ref(v_a_1223_);
lean_dec(v_a_1222_);
lean_dec_ref(v_a_1221_);
lean_dec(v_a_1220_);
lean_dec_ref(v_a_1219_);
return v_res_1226_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg(lean_object* v_decl_1227_, lean_object* v_x_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_, lean_object* v_a_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_){
_start:
{
lean_object* v_fvarId_1236_; lean_object* v_type_1237_; lean_object* v_value_1238_; lean_object* v___y_1240_; 
v_fvarId_1236_ = lean_ctor_get(v_decl_1227_, 0);
v_type_1237_ = lean_ctor_get(v_decl_1227_, 2);
v_value_1238_ = lean_ctor_get(v_decl_1227_, 3);
if (lean_obj_tag(v_value_1238_) == 5)
{
lean_object* v_i_1257_; lean_object* v___x_1258_; 
v_i_1257_ = lean_ctor_get(v_value_1238_, 0);
lean_inc_ref(v_i_1257_);
v___x_1258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1258_, 0, v_i_1257_);
v___y_1240_ = v___x_1258_;
goto v___jp_1239_;
}
else
{
lean_object* v___x_1259_; 
v___x_1259_ = lean_box(0);
v___y_1240_ = v___x_1259_;
goto v___jp_1239_;
}
v___jp_1239_:
{
lean_object* v_resetTargets_1241_; lean_object* v_unconditionalBorrows_1242_; lean_object* v_derivedValMap_1243_; lean_object* v_varMap_1244_; lean_object* v_jpLiveVarMap_1245_; lean_object* v_idx_1246_; uint8_t v___x_1247_; uint8_t v___x_1248_; uint8_t v___x_1249_; lean_object* v_varInfo_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v_ctx_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; 
v_resetTargets_1241_ = lean_ctor_get(v_a_1229_, 0);
v_unconditionalBorrows_1242_ = lean_ctor_get(v_a_1229_, 1);
v_derivedValMap_1243_ = lean_ctor_get(v_a_1229_, 2);
v_varMap_1244_ = lean_ctor_get(v_a_1229_, 3);
v_jpLiveVarMap_1245_ = lean_ctor_get(v_a_1229_, 4);
v_idx_1246_ = lean_ctor_get(v_a_1229_, 5);
v___x_1247_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1237_);
v___x_1248_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_1237_);
v___x_1249_ = l_Lean_Compiler_LCNF_LetValue_isPersistent(v_value_1238_);
lean_inc(v_idx_1246_);
v_varInfo_1250_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_varInfo_1250_, 0, v_idx_1246_);
lean_ctor_set(v_varInfo_1250_, 1, v___y_1240_);
lean_ctor_set_uint8(v_varInfo_1250_, sizeof(void*)*2, v___x_1247_);
lean_ctor_set_uint8(v_varInfo_1250_, sizeof(void*)*2 + 1, v___x_1248_);
lean_ctor_set_uint8(v_varInfo_1250_, sizeof(void*)*2 + 2, v___x_1249_);
lean_inc(v_varMap_1244_);
lean_inc(v_fvarId_1236_);
v___x_1251_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1236_, v_varInfo_1250_, v_varMap_1244_);
v___x_1252_ = lean_unsigned_to_nat(1u);
v___x_1253_ = lean_nat_add(v_idx_1246_, v___x_1252_);
lean_inc(v_jpLiveVarMap_1245_);
lean_inc(v_derivedValMap_1243_);
lean_inc(v_unconditionalBorrows_1242_);
lean_inc_ref(v_resetTargets_1241_);
v_ctx_1254_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_ctx_1254_, 0, v_resetTargets_1241_);
lean_ctor_set(v_ctx_1254_, 1, v_unconditionalBorrows_1242_);
lean_ctor_set(v_ctx_1254_, 2, v_derivedValMap_1243_);
lean_ctor_set(v_ctx_1254_, 3, v___x_1251_);
lean_ctor_set(v_ctx_1254_, 4, v_jpLiveVarMap_1245_);
lean_ctor_set(v_ctx_1254_, 5, v___x_1253_);
v___x_1255_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(v_ctx_1254_, v_decl_1227_);
lean_inc(v_a_1234_);
lean_inc_ref(v_a_1233_);
lean_inc(v_a_1232_);
lean_inc_ref(v_a_1231_);
lean_inc(v_a_1230_);
v___x_1256_ = lean_apply_7(v_x_1228_, v___x_1255_, v_a_1230_, v_a_1231_, v_a_1232_, v_a_1233_, v_a_1234_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1256_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1256_);
lean_dec_ref(v___x_1256_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg___boxed(lean_object* v_decl_1260_, lean_object* v_x_1261_, lean_object* v_a_1262_, lean_object* v_a_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_){
_start:
{
lean_object* v_res_1269_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg(v_decl_1260_, v_x_1261_, v_a_1262_, v_a_1263_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_);
v_res_1269_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1269_, 0, _res.v0);
}
lean_dec(v_a_1267_);
lean_dec_ref(v_a_1266_);
lean_dec(v_a_1265_);
lean_dec_ref(v_a_1264_);
lean_dec(v_a_1263_);
lean_dec_ref(v_a_1262_);
return v_res_1269_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl(lean_object* v_00_u03b1_1270_, lean_object* v_decl_1271_, lean_object* v_x_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_){
_start:
{
lean_object* v_fvarId_1280_; lean_object* v_type_1281_; lean_object* v_value_1282_; lean_object* v___y_1284_; 
v_fvarId_1280_ = lean_ctor_get(v_decl_1271_, 0);
v_type_1281_ = lean_ctor_get(v_decl_1271_, 2);
v_value_1282_ = lean_ctor_get(v_decl_1271_, 3);
if (lean_obj_tag(v_value_1282_) == 5)
{
lean_object* v_i_1301_; lean_object* v___x_1302_; 
v_i_1301_ = lean_ctor_get(v_value_1282_, 0);
lean_inc_ref(v_i_1301_);
v___x_1302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1302_, 0, v_i_1301_);
v___y_1284_ = v___x_1302_;
goto v___jp_1283_;
}
else
{
lean_object* v___x_1303_; 
v___x_1303_ = lean_box(0);
v___y_1284_ = v___x_1303_;
goto v___jp_1283_;
}
v___jp_1283_:
{
lean_object* v_resetTargets_1285_; lean_object* v_unconditionalBorrows_1286_; lean_object* v_derivedValMap_1287_; lean_object* v_varMap_1288_; lean_object* v_jpLiveVarMap_1289_; lean_object* v_idx_1290_; uint8_t v___x_1291_; uint8_t v___x_1292_; uint8_t v___x_1293_; lean_object* v_varInfo_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v_ctx_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; 
v_resetTargets_1285_ = lean_ctor_get(v_a_1273_, 0);
v_unconditionalBorrows_1286_ = lean_ctor_get(v_a_1273_, 1);
v_derivedValMap_1287_ = lean_ctor_get(v_a_1273_, 2);
v_varMap_1288_ = lean_ctor_get(v_a_1273_, 3);
v_jpLiveVarMap_1289_ = lean_ctor_get(v_a_1273_, 4);
v_idx_1290_ = lean_ctor_get(v_a_1273_, 5);
v___x_1291_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1281_);
v___x_1292_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_1281_);
v___x_1293_ = l_Lean_Compiler_LCNF_LetValue_isPersistent(v_value_1282_);
lean_inc(v_idx_1290_);
v_varInfo_1294_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_varInfo_1294_, 0, v_idx_1290_);
lean_ctor_set(v_varInfo_1294_, 1, v___y_1284_);
lean_ctor_set_uint8(v_varInfo_1294_, sizeof(void*)*2, v___x_1291_);
lean_ctor_set_uint8(v_varInfo_1294_, sizeof(void*)*2 + 1, v___x_1292_);
lean_ctor_set_uint8(v_varInfo_1294_, sizeof(void*)*2 + 2, v___x_1293_);
lean_inc(v_varMap_1288_);
lean_inc(v_fvarId_1280_);
v___x_1295_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1280_, v_varInfo_1294_, v_varMap_1288_);
v___x_1296_ = lean_unsigned_to_nat(1u);
v___x_1297_ = lean_nat_add(v_idx_1290_, v___x_1296_);
lean_inc(v_jpLiveVarMap_1289_);
lean_inc(v_derivedValMap_1287_);
lean_inc(v_unconditionalBorrows_1286_);
lean_inc_ref(v_resetTargets_1285_);
v_ctx_1298_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_ctx_1298_, 0, v_resetTargets_1285_);
lean_ctor_set(v_ctx_1298_, 1, v_unconditionalBorrows_1286_);
lean_ctor_set(v_ctx_1298_, 2, v_derivedValMap_1287_);
lean_ctor_set(v_ctx_1298_, 3, v___x_1295_);
lean_ctor_set(v_ctx_1298_, 4, v_jpLiveVarMap_1289_);
lean_ctor_set(v_ctx_1298_, 5, v___x_1297_);
v___x_1299_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(v_ctx_1298_, v_decl_1271_);
lean_inc(v_a_1278_);
lean_inc_ref(v_a_1277_);
lean_inc(v_a_1276_);
lean_inc_ref(v_a_1275_);
lean_inc(v_a_1274_);
v___x_1300_ = lean_apply_7(v_x_1272_, v___x_1299_, v_a_1274_, v_a_1275_, v_a_1276_, v_a_1277_, v_a_1278_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1300_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1300_);
lean_dec_ref(v___x_1300_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___boxed(lean_object* v_00_u03b1_1304_, lean_object* v_decl_1305_, lean_object* v_x_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_){
_start:
{
lean_object* v_res_1314_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl(v_00_u03b1_1304_, v_decl_1305_, v_x_1306_, v_a_1307_, v_a_1308_, v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_);
v_res_1314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1314_, 0, _res.v0);
}
lean_dec(v_a_1312_);
lean_dec_ref(v_a_1311_);
lean_dec(v_a_1310_);
lean_dec_ref(v_a_1309_);
lean_dec(v_a_1308_);
lean_dec_ref(v_a_1307_);
return v_res_1314_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg(lean_object* v_discr_1315_, lean_object* v_c_1316_, lean_object* v_x_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_){
_start:
{
lean_object* v_resetTargets_1325_; lean_object* v_unconditionalBorrows_1326_; lean_object* v_derivedValMap_1327_; lean_object* v_varMap_1328_; lean_object* v_jpLiveVarMap_1329_; lean_object* v_idx_1330_; lean_object* v___y_1332_; lean_object* v___f_1337_; lean_object* v___x_1338_; 
v_resetTargets_1325_ = lean_ctor_get(v_a_1318_, 0);
v_unconditionalBorrows_1326_ = lean_ctor_get(v_a_1318_, 1);
v_derivedValMap_1327_ = lean_ctor_get(v_a_1318_, 2);
v_varMap_1328_ = lean_ctor_get(v_a_1318_, 3);
v_jpLiveVarMap_1329_ = lean_ctor_get(v_a_1318_, 4);
v_idx_1330_ = lean_ctor_get(v_a_1318_, 5);
v___f_1337_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
lean_inc(v_discr_1315_);
lean_inc(v_varMap_1328_);
v___x_1338_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_1337_, v_varMap_1328_, v_discr_1315_);
if (!lean_is_scalar(v___x_1338_))
{
lean_object* v_val_1339_; lean_object* v___x_1341_; uint8_t v_isShared_1342_; uint8_t v_isSharedCheck_1360_; 
v_val_1339_ = lean_ctor_get(v___x_1338_, 0);
v_isSharedCheck_1360_ = !lean_is_exclusive(v___x_1338_);
if (v_isSharedCheck_1360_ == 0)
{
v___x_1341_ = v___x_1338_;
v_isShared_1342_ = v_isSharedCheck_1360_;
goto v_resetjp_1340_;
}
else
{
lean_inc(v_val_1339_);
lean_dec(v___x_1338_);
v___x_1341_ = lean_box(0);
v_isShared_1342_ = v_isSharedCheck_1360_;
goto v_resetjp_1340_;
}
v_resetjp_1340_:
{
uint8_t v_persistent_1343_; lean_object* v___x_1345_; uint8_t v_isShared_1346_; uint8_t v_isSharedCheck_1357_; 
v_persistent_1343_ = lean_ctor_get_uint8(v_val_1339_, sizeof(void*)*2 + 2);
v_isSharedCheck_1357_ = !lean_is_exclusive(v_val_1339_);
if (v_isSharedCheck_1357_ == 0)
{
lean_object* v_unused_1358_; lean_object* v_unused_1359_; 
v_unused_1358_ = lean_ctor_get(v_val_1339_, 1);
lean_dec(v_unused_1358_);
v_unused_1359_ = lean_ctor_get(v_val_1339_, 0);
lean_dec(v_unused_1359_);
v___x_1345_ = v_val_1339_;
v_isShared_1346_ = v_isSharedCheck_1357_;
goto v_resetjp_1344_;
}
else
{
lean_dec(v_val_1339_);
v___x_1345_ = lean_box(0);
v_isShared_1346_ = v_isSharedCheck_1357_;
goto v_resetjp_1344_;
}
v_resetjp_1344_:
{
uint8_t v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1351_; 
v___x_1347_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_c_1316_);
v___x_1348_ = lean_unsigned_to_nat(1u);
v___x_1349_ = lean_nat_add(v_idx_1330_, v___x_1348_);
if (v_isShared_1342_ == 0)
{
lean_ctor_set(v___x_1341_, 0, v_c_1316_);
v___x_1351_ = v___x_1341_;
goto v_reusejp_1350_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v_c_1316_);
v___x_1351_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1350_;
}
v_reusejp_1350_:
{
lean_object* v___x_1353_; 
if (v_isShared_1346_ == 0)
{
lean_ctor_set(v___x_1345_, 1, v___x_1351_);
lean_ctor_set(v___x_1345_, 0, v___x_1349_);
v___x_1353_ = v___x_1345_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v___x_1349_);
lean_ctor_set(v_reuseFailAlloc_1355_, 1, v___x_1351_);
lean_ctor_set_uint8(v_reuseFailAlloc_1355_, sizeof(void*)*2 + 2, v_persistent_1343_);
v___x_1353_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
lean_object* v___x_1354_; 
lean_ctor_set_uint8(v___x_1353_, sizeof(void*)*2, v___x_1347_);
lean_ctor_set_uint8(v___x_1353_, sizeof(void*)*2 + 1, v___x_1347_);
lean_inc(v_varMap_1328_);
v___x_1354_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_1315_, v___x_1353_, v_varMap_1328_);
v___y_1332_ = v___x_1354_;
goto v___jp_1331_;
}
}
}
}
}
else
{
lean_dec_ref(v_c_1316_);
lean_dec(v_discr_1315_);
lean_inc(v_varMap_1328_);
v___y_1332_ = v_varMap_1328_;
goto v___jp_1331_;
}
v___jp_1331_:
{
lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; 
v___x_1333_ = lean_unsigned_to_nat(1u);
v___x_1334_ = lean_nat_add(v_idx_1330_, v___x_1333_);
lean_inc(v_jpLiveVarMap_1329_);
lean_inc(v_derivedValMap_1327_);
lean_inc(v_unconditionalBorrows_1326_);
lean_inc_ref(v_resetTargets_1325_);
v___x_1335_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1335_, 0, v_resetTargets_1325_);
lean_ctor_set(v___x_1335_, 1, v_unconditionalBorrows_1326_);
lean_ctor_set(v___x_1335_, 2, v_derivedValMap_1327_);
lean_ctor_set(v___x_1335_, 3, v___y_1332_);
lean_ctor_set(v___x_1335_, 4, v_jpLiveVarMap_1329_);
lean_ctor_set(v___x_1335_, 5, v___x_1334_);
lean_inc(v_a_1323_);
lean_inc_ref(v_a_1322_);
lean_inc(v_a_1321_);
lean_inc_ref(v_a_1320_);
lean_inc(v_a_1319_);
v___x_1336_ = lean_apply_7(v_x_1317_, v___x_1335_, v_a_1319_, v_a_1320_, v_a_1321_, v_a_1322_, v_a_1323_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1336_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1336_);
lean_dec_ref(v___x_1336_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg___boxed(lean_object* v_discr_1361_, lean_object* v_c_1362_, lean_object* v_x_1363_, lean_object* v_a_1364_, lean_object* v_a_1365_, lean_object* v_a_1366_, lean_object* v_a_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_){
_start:
{
lean_object* v_res_1371_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg(v_discr_1361_, v_c_1362_, v_x_1363_, v_a_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_);
v_res_1371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1371_, 0, _res.v0);
}
lean_dec(v_a_1369_);
lean_dec_ref(v_a_1368_);
lean_dec(v_a_1367_);
lean_dec_ref(v_a_1366_);
lean_dec(v_a_1365_);
lean_dec_ref(v_a_1364_);
return v_res_1371_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt(lean_object* v_00_u03b1_1372_, lean_object* v_discr_1373_, lean_object* v_c_1374_, lean_object* v_x_1375_, lean_object* v_a_1376_, lean_object* v_a_1377_, lean_object* v_a_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_){
_start:
{
lean_object* v_resetTargets_1383_; lean_object* v_unconditionalBorrows_1384_; lean_object* v_derivedValMap_1385_; lean_object* v_varMap_1386_; lean_object* v_jpLiveVarMap_1387_; lean_object* v_idx_1388_; lean_object* v___y_1390_; lean_object* v___f_1395_; lean_object* v___x_1396_; 
v_resetTargets_1383_ = lean_ctor_get(v_a_1376_, 0);
v_unconditionalBorrows_1384_ = lean_ctor_get(v_a_1376_, 1);
v_derivedValMap_1385_ = lean_ctor_get(v_a_1376_, 2);
v_varMap_1386_ = lean_ctor_get(v_a_1376_, 3);
v_jpLiveVarMap_1387_ = lean_ctor_get(v_a_1376_, 4);
v_idx_1388_ = lean_ctor_get(v_a_1376_, 5);
v___f_1395_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
lean_inc(v_discr_1373_);
lean_inc(v_varMap_1386_);
v___x_1396_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_1395_, v_varMap_1386_, v_discr_1373_);
if (!lean_is_scalar(v___x_1396_))
{
lean_object* v_val_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1418_; 
v_val_1397_ = lean_ctor_get(v___x_1396_, 0);
v_isSharedCheck_1418_ = !lean_is_exclusive(v___x_1396_);
if (v_isSharedCheck_1418_ == 0)
{
v___x_1399_ = v___x_1396_;
v_isShared_1400_ = v_isSharedCheck_1418_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_val_1397_);
lean_dec(v___x_1396_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1418_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
uint8_t v_persistent_1401_; lean_object* v___x_1403_; uint8_t v_isShared_1404_; uint8_t v_isSharedCheck_1415_; 
v_persistent_1401_ = lean_ctor_get_uint8(v_val_1397_, sizeof(void*)*2 + 2);
v_isSharedCheck_1415_ = !lean_is_exclusive(v_val_1397_);
if (v_isSharedCheck_1415_ == 0)
{
lean_object* v_unused_1416_; lean_object* v_unused_1417_; 
v_unused_1416_ = lean_ctor_get(v_val_1397_, 1);
lean_dec(v_unused_1416_);
v_unused_1417_ = lean_ctor_get(v_val_1397_, 0);
lean_dec(v_unused_1417_);
v___x_1403_ = v_val_1397_;
v_isShared_1404_ = v_isSharedCheck_1415_;
goto v_resetjp_1402_;
}
else
{
lean_dec(v_val_1397_);
v___x_1403_ = lean_box(0);
v_isShared_1404_ = v_isSharedCheck_1415_;
goto v_resetjp_1402_;
}
v_resetjp_1402_:
{
uint8_t v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1409_; 
v___x_1405_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_c_1374_);
v___x_1406_ = lean_unsigned_to_nat(1u);
v___x_1407_ = lean_nat_add(v_idx_1388_, v___x_1406_);
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 0, v_c_1374_);
v___x_1409_ = v___x_1399_;
goto v_reusejp_1408_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v_c_1374_);
v___x_1409_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1408_;
}
v_reusejp_1408_:
{
lean_object* v___x_1411_; 
if (v_isShared_1404_ == 0)
{
lean_ctor_set(v___x_1403_, 1, v___x_1409_);
lean_ctor_set(v___x_1403_, 0, v___x_1407_);
v___x_1411_ = v___x_1403_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v___x_1407_);
lean_ctor_set(v_reuseFailAlloc_1413_, 1, v___x_1409_);
lean_ctor_set_uint8(v_reuseFailAlloc_1413_, sizeof(void*)*2 + 2, v_persistent_1401_);
v___x_1411_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1410_;
}
v_reusejp_1410_:
{
lean_object* v___x_1412_; 
lean_ctor_set_uint8(v___x_1411_, sizeof(void*)*2, v___x_1405_);
lean_ctor_set_uint8(v___x_1411_, sizeof(void*)*2 + 1, v___x_1405_);
lean_inc(v_varMap_1386_);
v___x_1412_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_1373_, v___x_1411_, v_varMap_1386_);
v___y_1390_ = v___x_1412_;
goto v___jp_1389_;
}
}
}
}
}
else
{
lean_dec_ref(v_c_1374_);
lean_dec(v_discr_1373_);
lean_inc(v_varMap_1386_);
v___y_1390_ = v_varMap_1386_;
goto v___jp_1389_;
}
v___jp_1389_:
{
lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; 
v___x_1391_ = lean_unsigned_to_nat(1u);
v___x_1392_ = lean_nat_add(v_idx_1388_, v___x_1391_);
lean_inc(v_jpLiveVarMap_1387_);
lean_inc(v_derivedValMap_1385_);
lean_inc(v_unconditionalBorrows_1384_);
lean_inc_ref(v_resetTargets_1383_);
v___x_1393_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1393_, 0, v_resetTargets_1383_);
lean_ctor_set(v___x_1393_, 1, v_unconditionalBorrows_1384_);
lean_ctor_set(v___x_1393_, 2, v_derivedValMap_1385_);
lean_ctor_set(v___x_1393_, 3, v___y_1390_);
lean_ctor_set(v___x_1393_, 4, v_jpLiveVarMap_1387_);
lean_ctor_set(v___x_1393_, 5, v___x_1392_);
lean_inc(v_a_1381_);
lean_inc_ref(v_a_1380_);
lean_inc(v_a_1379_);
lean_inc_ref(v_a_1378_);
lean_inc(v_a_1377_);
v___x_1394_ = lean_apply_7(v_x_1375_, v___x_1393_, v_a_1377_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1394_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1394_);
lean_dec_ref(v___x_1394_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___boxed(lean_object* v_00_u03b1_1419_, lean_object* v_discr_1420_, lean_object* v_c_1421_, lean_object* v_x_1422_, lean_object* v_a_1423_, lean_object* v_a_1424_, lean_object* v_a_1425_, lean_object* v_a_1426_, lean_object* v_a_1427_, lean_object* v_a_1428_, lean_object* v_a_1429_){
_start:
{
lean_object* v_res_1430_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt(v_00_u03b1_1419_, v_discr_1420_, v_c_1421_, v_x_1422_, v_a_1423_, v_a_1424_, v_a_1425_, v_a_1426_, v_a_1427_, v_a_1428_);
v_res_1430_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1430_, 0, _res.v0);
}
lean_dec(v_a_1428_);
lean_dec_ref(v_a_1427_);
lean_dec(v_a_1426_);
lean_dec_ref(v_a_1425_);
lean_dec(v_a_1424_);
lean_dec_ref(v_a_1423_);
return v_res_1430_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg(lean_object* v_x_1431_, lean_object* v_a_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_, lean_object* v_a_1436_, lean_object* v_a_1437_){
_start:
{
lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; 
v___x_1439_ = lean_st_ref_get(v_a_1433_);
v___x_1440_ = lean_st_ref_take(v_a_1433_);
lean_dec(v___x_1440_);
v___x_1441_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_1442_ = lean_st_ref_put(v_a_1433_, v___x_1441_);
lean_inc(v_a_1437_);
lean_inc_ref(v_a_1436_);
lean_inc(v_a_1435_);
lean_inc_ref(v_a_1434_);
lean_inc(v_a_1433_);
lean_inc_ref(v_a_1432_);
v___x_1443_ = lean_apply_7(v_x_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_, v_a_1437_, lean_box(0));
if (lean_ptr_tag(v___x_1443_) == 0)
{
lean_object* v_a_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; uint8_t v_tag_1449_; 
v_a_1444_ = lean_ctor_get(v___x_1443_, 0);
lean_inc(v_a_1444_);
lean_dec_ref_known(v___x_1443_, 1);
v___x_1445_ = lean_st_ref_get(v_a_1433_);
v___x_1446_ = lean_st_ref_take(v_a_1433_);
lean_dec(v___x_1446_);
v___x_1447_ = lean_st_ref_put(v_a_1433_, v___x_1439_);
v___x_1448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1448_, 0, v_a_1444_);
lean_ctor_set(v___x_1448_, 1, v___x_1445_);
v_tag_1449_ = 0;
struct lean_results_1 _res = {v___x_1448_, v_tag_1449_};
return _res;
}
else
{
lean_object* v_a_1450_; uint8_t v_tag_1451_; 
lean_dec(v___x_1439_);
v_a_1450_ = lean_ctor_get(v___x_1443_, 0);
lean_inc(v_a_1450_);
lean_dec_ref_known(v___x_1443_, 1);
v_tag_1451_ = 1;
struct lean_results_1 _res = {v_a_1450_, v_tag_1451_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg___boxed(lean_object* v_x_1452_, lean_object* v_a_1453_, lean_object* v_a_1454_, lean_object* v_a_1455_, lean_object* v_a_1456_, lean_object* v_a_1457_, lean_object* v_a_1458_, lean_object* v_a_1459_){
_start:
{
lean_object* v_res_1460_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg(v_x_1452_, v_a_1453_, v_a_1454_, v_a_1455_, v_a_1456_, v_a_1457_, v_a_1458_);
v_res_1460_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1460_, 0, _res.v0);
}
lean_dec(v_a_1458_);
lean_dec_ref(v_a_1457_);
lean_dec(v_a_1456_);
lean_dec_ref(v_a_1455_);
lean_dec(v_a_1454_);
lean_dec_ref(v_a_1453_);
return v_res_1460_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars(lean_object* v_00_u03b1_1461_, lean_object* v_x_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_, lean_object* v_a_1468_){
_start:
{
lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; 
v___x_1470_ = lean_st_ref_get(v_a_1464_);
v___x_1471_ = lean_st_ref_take(v_a_1464_);
lean_dec(v___x_1471_);
v___x_1472_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_1473_ = lean_st_ref_put(v_a_1464_, v___x_1472_);
lean_inc(v_a_1468_);
lean_inc_ref(v_a_1467_);
lean_inc(v_a_1466_);
lean_inc_ref(v_a_1465_);
lean_inc(v_a_1464_);
lean_inc_ref(v_a_1463_);
v___x_1474_ = lean_apply_7(v_x_1462_, v_a_1463_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_, v_a_1468_, lean_box(0));
if (lean_ptr_tag(v___x_1474_) == 0)
{
lean_object* v_a_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; uint8_t v_tag_1480_; 
v_a_1475_ = lean_ctor_get(v___x_1474_, 0);
lean_inc(v_a_1475_);
lean_dec_ref_known(v___x_1474_, 1);
v___x_1476_ = lean_st_ref_get(v_a_1464_);
v___x_1477_ = lean_st_ref_take(v_a_1464_);
lean_dec(v___x_1477_);
v___x_1478_ = lean_st_ref_put(v_a_1464_, v___x_1470_);
v___x_1479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1479_, 0, v_a_1475_);
lean_ctor_set(v___x_1479_, 1, v___x_1476_);
v_tag_1480_ = 0;
struct lean_results_1 _res = {v___x_1479_, v_tag_1480_};
return _res;
}
else
{
lean_object* v_a_1481_; uint8_t v_tag_1482_; 
lean_dec(v___x_1470_);
v_a_1481_ = lean_ctor_get(v___x_1474_, 0);
lean_inc(v_a_1481_);
lean_dec_ref_known(v___x_1474_, 1);
v_tag_1482_ = 1;
struct lean_results_1 _res = {v_a_1481_, v_tag_1482_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___boxed(lean_object* v_00_u03b1_1483_, lean_object* v_x_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_){
_start:
{
lean_object* v_res_1492_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars(v_00_u03b1_1483_, v_x_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_);
v_res_1492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1492_, 0, _res.v0);
}
lean_dec(v_a_1490_);
lean_dec_ref(v_a_1489_);
lean_dec(v_a_1488_);
lean_dec_ref(v_a_1487_);
lean_dec(v_a_1486_);
lean_dec_ref(v_a_1485_);
return v_res_1492_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0(lean_object* v_liveVars_1493_, lean_object* v___x_1494_, lean_object* v___x_1495_, uint8_t v___x_1496_, lean_object* v_v_1497_){
_start:
{
lean_object* v_vars_1498_; lean_object* v_borrows_1499_; uint8_t v___x_1500_; 
v_vars_1498_ = lean_ctor_get(v_liveVars_1493_, 0);
v_borrows_1499_ = lean_ctor_get(v_liveVars_1493_, 1);
lean_inc(v_v_1497_);
lean_inc_ref(v___x_1495_);
lean_inc_ref(v___x_1494_);
v___x_1500_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1494_, v___x_1495_, v_vars_1498_, v_v_1497_);
if (v___x_1500_ == 0)
{
uint8_t v___x_1501_; 
v___x_1501_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1494_, v___x_1495_, v_borrows_1499_, v_v_1497_);
if (v___x_1501_ == 0)
{
return v___x_1496_;
}
else
{
return v___x_1500_;
}
}
else
{
uint8_t v___x_1502_; 
lean_dec(v_v_1497_);
lean_dec_ref(v___x_1495_);
lean_dec_ref(v___x_1494_);
v___x_1502_ = 0;
return v___x_1502_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0___boxed(lean_object* v_liveVars_1503_, lean_object* v___x_1504_, lean_object* v___x_1505_, lean_object* v___x_1506_, lean_object* v_v_1507_){
_start:
{
uint8_t v___x_367__boxed_1508_; uint8_t v_res_1509_; lean_object* v_r_1510_; 
v___x_367__boxed_1508_ = lean_unbox(v___x_1506_);
v_res_1509_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0(v_liveVars_1503_, v___x_1504_, v___x_1505_, v___x_367__boxed_1508_, v_v_1507_);
lean_dec_ref(v_liveVars_1503_);
v_r_1510_ = lean_box(v_res_1509_);
return v_r_1510_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1(lean_object* v___f_1511_, lean_object* v___x_1512_, lean_object* v_derivedValMap_1513_, lean_object* v_shouldAdd_1514_, lean_object* v___x_1515_, lean_object* v___x_1516_, lean_object* v_liveVars_1517_, lean_object* v_child_1518_){
_start:
{
lean_object* v_cinfo_1535_; lean_object* v_parents_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; uint8_t v___x_1540_; 
lean_inc(v_child_1518_);
lean_inc(v_derivedValMap_1513_);
v_cinfo_1535_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_1511_, v___x_1512_, v_derivedValMap_1513_, v_child_1518_);
v_parents_1536_ = lean_ctor_get(v_cinfo_1535_, 0);
lean_inc_ref(v_parents_1536_);
lean_dec(v_cinfo_1535_);
v___x_1537_ = lean_unsigned_to_nat(0u);
v___x_1538_ = lean_array_get_size(v_parents_1536_);
v___x_1539_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v___x_1540_ = lean_nat_dec_lt(v___x_1537_, v___x_1538_);
if (v___x_1540_ == 0)
{
lean_dec_ref(v_parents_1536_);
goto v___jp_1519_;
}
else
{
if (v___x_1540_ == 0)
{
lean_dec_ref(v_parents_1536_);
goto v___jp_1519_;
}
else
{
lean_object* v___x_1541_; lean_object* v___f_1542_; size_t v___x_1543_; size_t v___x_1544_; lean_object* v___x_1545_; uint8_t v___x_1546_; 
v___x_1541_ = lean_box(v___x_1540_);
lean_inc_ref(v___x_1516_);
lean_inc_ref(v___x_1515_);
lean_inc_ref(v_liveVars_1517_);
v___f_1542_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1542_, 0, v_liveVars_1517_);
lean_closure_set(v___f_1542_, 1, v___x_1515_);
lean_closure_set(v___f_1542_, 2, v___x_1516_);
lean_closure_set(v___f_1542_, 3, v___x_1541_);
v___x_1543_ = ((size_t)0ULL);
v___x_1544_ = lean_usize_of_nat(v___x_1538_);
v___x_1545_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_1539_, v___f_1542_, v_parents_1536_, v___x_1543_, v___x_1544_);
v___x_1546_ = lean_unbox(v___x_1545_);
lean_dec(v___x_1545_);
if (v___x_1546_ == 0)
{
goto v___jp_1519_;
}
else
{
lean_object* v___x_1547_; 
lean_dec_ref(v___x_1516_);
lean_dec_ref(v___x_1515_);
v___x_1547_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_child_1518_, v_derivedValMap_1513_, v_liveVars_1517_, v_shouldAdd_1514_);
return v___x_1547_;
}
}
}
v___jp_1519_:
{
lean_object* v___x_1520_; uint8_t v___x_1521_; 
lean_inc_ref(v_shouldAdd_1514_);
lean_inc(v_child_1518_);
v___x_1520_ = lean_apply_1(v_shouldAdd_1514_, v_child_1518_);
v___x_1521_ = lean_unbox(v___x_1520_);
if (v___x_1521_ == 0)
{
lean_object* v___x_1522_; 
lean_dec_ref(v___x_1516_);
lean_dec_ref(v___x_1515_);
v___x_1522_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_child_1518_, v_derivedValMap_1513_, v_liveVars_1517_, v_shouldAdd_1514_);
return v___x_1522_;
}
else
{
lean_object* v_vars_1523_; lean_object* v_borrows_1524_; lean_object* v___x_1526_; uint8_t v_isShared_1527_; uint8_t v_isSharedCheck_1534_; 
v_vars_1523_ = lean_ctor_get(v_liveVars_1517_, 0);
v_borrows_1524_ = lean_ctor_get(v_liveVars_1517_, 1);
v_isSharedCheck_1534_ = !lean_is_exclusive(v_liveVars_1517_);
if (v_isSharedCheck_1534_ == 0)
{
v___x_1526_ = v_liveVars_1517_;
v_isShared_1527_ = v_isSharedCheck_1534_;
goto v_resetjp_1525_;
}
else
{
lean_inc(v_borrows_1524_);
lean_inc(v_vars_1523_);
lean_dec(v_liveVars_1517_);
v___x_1526_ = lean_box(0);
v_isShared_1527_ = v_isSharedCheck_1534_;
goto v_resetjp_1525_;
}
v_resetjp_1525_:
{
lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1531_; 
v___x_1528_ = lean_box(0);
lean_inc(v_child_1518_);
v___x_1529_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_1515_, v___x_1516_, v_borrows_1524_, v_child_1518_, v___x_1528_);
if (v_isShared_1527_ == 0)
{
lean_ctor_set(v___x_1526_, 1, v___x_1529_);
v___x_1531_ = v___x_1526_;
goto v_reusejp_1530_;
}
else
{
lean_object* v_reuseFailAlloc_1533_; 
v_reuseFailAlloc_1533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1533_, 0, v_vars_1523_);
lean_ctor_set(v_reuseFailAlloc_1533_, 1, v___x_1529_);
v___x_1531_ = v_reuseFailAlloc_1533_;
goto v_reusejp_1530_;
}
v_reusejp_1530_:
{
lean_object* v___x_1532_; 
v___x_1532_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_child_1518_, v_derivedValMap_1513_, v___x_1531_, v_shouldAdd_1514_);
return v___x_1532_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1___boxed(lean_object* v___f_1548_, lean_object* v___x_1549_, lean_object* v_derivedValMap_1550_, lean_object* v_shouldAdd_1551_, lean_object* v___x_1552_, lean_object* v___x_1553_, lean_object* v_liveVars_1554_, lean_object* v_child_1555_){
_start:
{
lean_object* v_res_1556_; 
v_res_1556_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1(v___f_1548_, v___x_1549_, v_derivedValMap_1550_, v_shouldAdd_1551_, v___x_1552_, v___x_1553_, v_liveVars_1554_, v_child_1555_);
lean_dec_ref(v___x_1549_);
return v_res_1556_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(lean_object* v_fvarId_1557_, lean_object* v_derivedValMap_1558_, lean_object* v_liveVars_1559_, lean_object* v_shouldAdd_1560_){
_start:
{
lean_object* v___f_1561_; lean_object* v___x_1562_; 
v___f_1561_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
lean_inc(v_derivedValMap_1558_);
v___x_1562_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_1561_, v_derivedValMap_1558_, v_fvarId_1557_);
if (lean_obj_tag(v___x_1562_) == 1)
{
lean_object* v_val_1563_; lean_object* v_children_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___f_1568_; lean_object* v___x_1569_; 
v_val_1563_ = lean_ctor_get(v___x_1562_, 0);
lean_inc(v_val_1563_);
lean_dec_ref_known(v___x_1562_, 1);
v_children_1564_ = lean_ctor_get(v_val_1563_, 1);
lean_inc(v_children_1564_);
lean_dec(v_val_1563_);
v___x_1565_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default));
v___x_1566_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_1567_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___f_1568_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1___boxed), 8, 6);
lean_closure_set(v___f_1568_, 0, v___f_1561_);
lean_closure_set(v___f_1568_, 1, v___x_1565_);
lean_closure_set(v___f_1568_, 2, v_derivedValMap_1558_);
lean_closure_set(v___f_1568_, 3, v_shouldAdd_1560_);
lean_closure_set(v___f_1568_, 4, v___x_1566_);
lean_closure_set(v___f_1568_, 5, v___x_1567_);
v___x_1569_ = l_List_foldl___redArg(v___f_1568_, v_liveVars_1559_, v_children_1564_);
return v___x_1569_;
}
else
{
lean_dec(v___x_1562_);
lean_dec_ref(v_shouldAdd_1560_);
lean_dec(v_derivedValMap_1558_);
return v_liveVars_1559_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0(lean_object* v_val_1570_, lean_object* v___x_1571_, lean_object* v___x_1572_, lean_object* v_shouldBorrow_1573_, uint8_t v___x_1574_, lean_object* v_y_1575_){
_start:
{
lean_object* v_vars_1576_; uint8_t v___x_1577_; 
v_vars_1576_ = lean_ctor_get(v_val_1570_, 0);
lean_inc(v_y_1575_);
v___x_1577_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1571_, v___x_1572_, v_vars_1576_, v_y_1575_);
if (v___x_1577_ == 0)
{
lean_object* v___x_1578_; uint8_t v___x_1579_; 
v___x_1578_ = lean_apply_1(v_shouldBorrow_1573_, v_y_1575_);
v___x_1579_ = lean_unbox(v___x_1578_);
return v___x_1579_;
}
else
{
lean_dec(v_y_1575_);
lean_dec_ref(v_shouldBorrow_1573_);
return v___x_1574_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0___boxed(lean_object* v_val_1580_, lean_object* v___x_1581_, lean_object* v___x_1582_, lean_object* v_shouldBorrow_1583_, lean_object* v___x_1584_, lean_object* v_y_1585_){
_start:
{
uint8_t v___x_1760__boxed_1586_; uint8_t v_res_1587_; lean_object* v_r_1588_; 
v___x_1760__boxed_1586_ = lean_unbox(v___x_1584_);
v_res_1587_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0(v_val_1580_, v___x_1581_, v___x_1582_, v_shouldBorrow_1583_, v___x_1760__boxed_1586_, v_y_1585_);
lean_dec_ref(v_val_1580_);
v_r_1588_ = lean_box(v_res_1587_);
return v_r_1588_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg(lean_object* v_fvarId_1589_, lean_object* v_shouldBorrow_1590_, lean_object* v_a_1591_, lean_object* v_a_1592_){
_start:
{
lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v_vars_1597_; uint8_t v___x_1598_; 
v___x_1594_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_1595_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_1596_ = lean_st_ref_get(v_a_1592_);
v_vars_1597_ = lean_ctor_get(v___x_1596_, 0);
lean_inc_ref(v_vars_1597_);
lean_dec(v___x_1596_);
lean_inc(v_fvarId_1589_);
v___x_1598_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1594_, v___x_1595_, v_vars_1597_, v_fvarId_1589_);
lean_dec_ref(v_vars_1597_);
if (v___x_1598_ == 0)
{
lean_object* v_derivedValMap_1599_; lean_object* v___x_1600_; lean_object* v_vars_1601_; lean_object* v_borrows_1602_; lean_object* v___x_1604_; uint8_t v_isShared_1605_; uint8_t v_isSharedCheck_1618_; 
v_derivedValMap_1599_ = lean_ctor_get(v_a_1591_, 2);
v___x_1600_ = lean_st_ref_take(v_a_1592_);
v_vars_1601_ = lean_ctor_get(v___x_1600_, 0);
v_borrows_1602_ = lean_ctor_get(v___x_1600_, 1);
v_isSharedCheck_1618_ = !lean_is_exclusive(v___x_1600_);
if (v_isSharedCheck_1618_ == 0)
{
v___x_1604_ = v___x_1600_;
v_isShared_1605_ = v_isSharedCheck_1618_;
goto v_resetjp_1603_;
}
else
{
lean_inc(v_borrows_1602_);
lean_inc(v_vars_1601_);
lean_dec(v___x_1600_);
v___x_1604_ = lean_box(0);
v_isShared_1605_ = v_isSharedCheck_1618_;
goto v_resetjp_1603_;
}
v_resetjp_1603_:
{
lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1609_; 
v___x_1606_ = lean_box(0);
lean_inc(v_fvarId_1589_);
v___x_1607_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_1594_, v___x_1595_, v_vars_1601_, v_fvarId_1589_, v___x_1606_);
if (v_isShared_1605_ == 0)
{
lean_ctor_set(v___x_1604_, 0, v___x_1607_);
v___x_1609_ = v___x_1604_;
goto v_reusejp_1608_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v___x_1607_);
lean_ctor_set(v_reuseFailAlloc_1617_, 1, v_borrows_1602_);
v___x_1609_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1608_;
}
v_reusejp_1608_:
{
lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___f_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; uint8_t v_tag_1616_; 
v___x_1610_ = lean_st_ref_put(v_a_1592_, v___x_1609_);
v___x_1611_ = lean_st_ref_take(v_a_1592_);
v___x_1612_ = lean_box(v___x_1598_);
lean_inc(v___x_1611_);
v___f_1613_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1613_, 0, v___x_1611_);
lean_closure_set(v___f_1613_, 1, v___x_1594_);
lean_closure_set(v___f_1613_, 2, v___x_1595_);
lean_closure_set(v___f_1613_, 3, v_shouldBorrow_1590_);
lean_closure_set(v___f_1613_, 4, v___x_1612_);
lean_inc(v_derivedValMap_1599_);
v___x_1614_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_fvarId_1589_, v_derivedValMap_1599_, v___x_1611_, v___f_1613_);
v___x_1615_ = lean_st_ref_put(v_a_1592_, v___x_1614_);
v_tag_1616_ = 0;
struct lean_results_1 _res = {v___x_1606_, v_tag_1616_};
return _res;
}
}
}
else
{
lean_object* v___x_1619_; uint8_t v_tag_1620_; 
lean_dec_ref(v_shouldBorrow_1590_);
lean_dec(v_fvarId_1589_);
v___x_1619_ = lean_box(0);
v_tag_1620_ = 0;
struct lean_results_1 _res = {v___x_1619_, v_tag_1620_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___boxed(lean_object* v_fvarId_1621_, lean_object* v_shouldBorrow_1622_, lean_object* v_a_1623_, lean_object* v_a_1624_, lean_object* v_a_1625_){
_start:
{
lean_object* v_res_1626_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg(v_fvarId_1621_, v_shouldBorrow_1622_, v_a_1623_, v_a_1624_);
v_res_1626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1626_, 0, _res.v0);
}
lean_dec(v_a_1624_);
lean_dec_ref(v_a_1623_);
return v_res_1626_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar(lean_object* v_fvarId_1627_, lean_object* v_shouldBorrow_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_, lean_object* v_a_1632_, lean_object* v_a_1633_, lean_object* v_a_1634_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg(v_fvarId_1627_, v_shouldBorrow_1628_, v_a_1629_, v_a_1630_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___boxed(lean_object* v_fvarId_1638_, lean_object* v_shouldBorrow_1639_, lean_object* v_a_1640_, lean_object* v_a_1641_, lean_object* v_a_1642_, lean_object* v_a_1643_, lean_object* v_a_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_){
_start:
{
lean_object* v_res_1647_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar(v_fvarId_1638_, v_shouldBorrow_1639_, v_a_1640_, v_a_1641_, v_a_1642_, v_a_1643_, v_a_1644_, v_a_1645_);
v_res_1647_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1647_, 0, _res.v0);
}
lean_dec(v_a_1645_);
lean_dec_ref(v_a_1644_);
lean_dec(v_a_1643_);
lean_dec_ref(v_a_1642_);
lean_dec(v_a_1641_);
lean_dec_ref(v_a_1640_);
return v_res_1647_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(lean_object* v_liveVars_1648_, lean_object* v_as_1649_, size_t v_i_1650_, size_t v_stop_1651_){
_start:
{
uint8_t v___x_1656_; 
v___x_1656_ = lean_usize_dec_eq(v_i_1650_, v_stop_1651_);
if (v___x_1656_ == 0)
{
lean_object* v_vars_1657_; lean_object* v_borrows_1658_; lean_object* v___x_1659_; uint8_t v___x_1660_; 
v_vars_1657_ = lean_ctor_get(v_liveVars_1648_, 0);
v_borrows_1658_ = lean_ctor_get(v_liveVars_1648_, 1);
v___x_1659_ = lean_array_uget_borrowed(v_as_1649_, v_i_1650_);
v___x_1660_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1657_, v___x_1659_);
if (v___x_1660_ == 0)
{
uint8_t v___x_1661_; 
v___x_1661_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_1658_, v___x_1659_);
if (v___x_1661_ == 0)
{
uint8_t v___x_1662_; 
v___x_1662_ = 1;
return v___x_1662_;
}
else
{
goto v___jp_1652_;
}
}
else
{
goto v___jp_1652_;
}
}
else
{
uint8_t v___x_1663_; 
v___x_1663_ = 0;
return v___x_1663_;
}
v___jp_1652_:
{
size_t v___x_1653_; size_t v___x_1654_; 
v___x_1653_ = ((size_t)1ULL);
v___x_1654_ = lean_usize_add(v_i_1650_, v___x_1653_);
v_i_1650_ = v___x_1654_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3___boxed(lean_object* v_liveVars_1664_, lean_object* v_as_1665_, lean_object* v_i_1666_, lean_object* v_stop_1667_){
_start:
{
size_t v_i_boxed_1668_; size_t v_stop_boxed_1669_; uint8_t v_res_1670_; lean_object* v_r_1671_; 
v_i_boxed_1668_ = lean_unbox_usize(v_i_1666_);
lean_dec(v_i_1666_);
v_stop_boxed_1669_ = lean_unbox_usize(v_stop_1667_);
lean_dec(v_stop_1667_);
v_res_1670_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_liveVars_1664_, v_as_1665_, v_i_boxed_1668_, v_stop_boxed_1669_);
lean_dec_ref(v_as_1665_);
lean_dec_ref(v_liveVars_1664_);
v_r_1671_ = lean_box(v_res_1670_);
return v_r_1671_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(lean_object* v_y_1672_, lean_object* v_as_1673_, size_t v_i_1674_, size_t v_stop_1675_){
_start:
{
uint8_t v___x_1680_; 
v___x_1680_ = lean_usize_dec_eq(v_i_1674_, v_stop_1675_);
if (v___x_1680_ == 0)
{
lean_object* v___x_1681_; 
v___x_1681_ = lean_array_uget_borrowed(v_as_1673_, v_i_1674_);
if (!lean_is_scalar(v___x_1681_))
{
lean_object* v_fvarId_1682_; uint8_t v___x_1683_; 
v_fvarId_1682_ = lean_ctor_get(v___x_1681_, 0);
v___x_1683_ = l_Lean_instBEqFVarId_beq(v_y_1672_, v_fvarId_1682_);
if (v___x_1683_ == 0)
{
goto v___jp_1676_;
}
else
{
return v___x_1683_;
}
}
else
{
goto v___jp_1676_;
}
}
else
{
uint8_t v___x_1684_; 
v___x_1684_ = 0;
return v___x_1684_;
}
v___jp_1676_:
{
size_t v___x_1677_; size_t v___x_1678_; 
v___x_1677_ = ((size_t)1ULL);
v___x_1678_ = lean_usize_add(v_i_1674_, v___x_1677_);
v_i_1674_ = v___x_1678_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0___boxed(lean_object* v_y_1685_, lean_object* v_as_1686_, lean_object* v_i_1687_, lean_object* v_stop_1688_){
_start:
{
size_t v_i_boxed_1689_; size_t v_stop_boxed_1690_; uint8_t v_res_1691_; lean_object* v_r_1692_; 
v_i_boxed_1689_ = lean_unbox_usize(v_i_1687_);
lean_dec(v_i_1687_);
v_stop_boxed_1690_ = lean_unbox_usize(v_stop_1688_);
lean_dec(v_stop_1688_);
v_res_1691_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(v_y_1685_, v_as_1686_, v_i_boxed_1689_, v_stop_boxed_1690_);
lean_dec_ref(v_as_1686_);
lean_dec(v_y_1685_);
v_r_1692_ = lean_box(v_res_1691_);
return v_r_1692_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2_spec__4(lean_object* v_msg_1693_){
_start:
{
lean_object* v___x_1694_; lean_object* v___x_1695_; 
v___x_1694_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default));
v___x_1695_ = lean_panic_fn_borrowed(v___x_1694_, v_msg_1693_);
return v___x_1695_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; 
v___x_1699_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__2));
v___x_1700_ = lean_unsigned_to_nat(13u);
v___x_1701_ = lean_unsigned_to_nat(227u);
v___x_1702_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__1));
v___x_1703_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__0));
v___x_1704_ = l_mkPanicMessageWithDecl(v___x_1703_, v___x_1702_, v___x_1701_, v___x_1700_, v___x_1699_);
return v___x_1704_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(lean_object* v_t_1705_, lean_object* v_k_1706_){
_start:
{
if (!lean_is_scalar(v_t_1705_))
{
lean_object* v_k_1707_; lean_object* v_v_1708_; lean_object* v_l_1709_; lean_object* v_r_1710_; uint8_t v___x_1711_; 
v_k_1707_ = lean_ctor_get(v_t_1705_, 1);
v_v_1708_ = lean_ctor_get(v_t_1705_, 2);
v_l_1709_ = lean_ctor_get(v_t_1705_, 3);
v_r_1710_ = lean_ctor_get(v_t_1705_, 4);
v___x_1711_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1706_, v_k_1707_);
switch(v___x_1711_)
{
case 0:
{
v_t_1705_ = v_l_1709_;
goto _start;
}
case 1:
{
lean_inc(v_v_1708_);
return v_v_1708_;
}
case 2:
{
v_t_1705_ = v_r_1710_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_1714_; lean_object* v___x_1715_; 
v___x_1714_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3);
v___x_1715_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2_spec__4(v___x_1714_);
return v___x_1715_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___boxed(lean_object* v_t_1716_, lean_object* v_k_1717_){
_start:
{
lean_object* v_res_1718_; 
v_res_1718_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_t_1716_, v_k_1717_);
lean_dec(v_k_1717_);
lean_dec(v_t_1716_);
return v_res_1718_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(lean_object* v___x_1719_, lean_object* v_args_1720_, uint8_t v___x_1721_, lean_object* v_derivedValMap_1722_, lean_object* v_x_1723_, lean_object* v_x_1724_){
_start:
{
if (!lean_is_scalar(v_x_1724_))
{
lean_object* v_head_1725_; lean_object* v_tail_1726_; lean_object* v_cinfo_1754_; lean_object* v_parents_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; uint8_t v___x_1758_; 
v_head_1725_ = lean_ctor_get(v_x_1724_, 0);
lean_inc(v_head_1725_);
v_tail_1726_ = lean_ctor_get(v_x_1724_, 1);
lean_inc(v_tail_1726_);
lean_dec_ref_known(v_x_1724_, 2);
v_cinfo_1754_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_1722_, v_head_1725_);
v_parents_1755_ = lean_ctor_get(v_cinfo_1754_, 0);
lean_inc_ref(v_parents_1755_);
lean_dec_ref(v_cinfo_1754_);
v___x_1756_ = lean_unsigned_to_nat(0u);
v___x_1757_ = lean_array_get_size(v_parents_1755_);
v___x_1758_ = lean_nat_dec_lt(v___x_1756_, v___x_1757_);
if (v___x_1758_ == 0)
{
lean_dec_ref(v_parents_1755_);
goto v___jp_1741_;
}
else
{
size_t v___x_1759_; size_t v___x_1760_; uint8_t v___x_1761_; 
v___x_1759_ = ((size_t)0ULL);
v___x_1760_ = lean_usize_of_nat(v___x_1757_);
v___x_1761_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_1723_, v_parents_1755_, v___x_1759_, v___x_1760_);
lean_dec_ref(v_parents_1755_);
if (v___x_1761_ == 0)
{
goto v___jp_1741_;
}
else
{
lean_object* v___x_1762_; 
v___x_1762_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1719_, v_args_1720_, v___x_1721_, v_head_1725_, v_derivedValMap_1722_, v_x_1723_);
lean_dec(v_head_1725_);
v_x_1723_ = v___x_1762_;
v_x_1724_ = v_tail_1726_;
goto _start;
}
}
v___jp_1727_:
{
lean_object* v_vars_1728_; lean_object* v_borrows_1729_; lean_object* v___x_1731_; uint8_t v_isShared_1732_; uint8_t v_isSharedCheck_1740_; 
v_vars_1728_ = lean_ctor_get(v_x_1723_, 0);
v_borrows_1729_ = lean_ctor_get(v_x_1723_, 1);
v_isSharedCheck_1740_ = !lean_is_exclusive(v_x_1723_);
if (v_isSharedCheck_1740_ == 0)
{
v___x_1731_ = v_x_1723_;
v_isShared_1732_ = v_isSharedCheck_1740_;
goto v_resetjp_1730_;
}
else
{
lean_inc(v_borrows_1729_);
lean_inc(v_vars_1728_);
lean_dec(v_x_1723_);
v___x_1731_ = lean_box(0);
v_isShared_1732_ = v_isSharedCheck_1740_;
goto v_resetjp_1730_;
}
v_resetjp_1730_:
{
lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1736_; 
v___x_1733_ = lean_box(0);
lean_inc(v_head_1725_);
v___x_1734_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_1729_, v_head_1725_, v___x_1733_);
if (v_isShared_1732_ == 0)
{
lean_ctor_set(v___x_1731_, 1, v___x_1734_);
v___x_1736_ = v___x_1731_;
goto v_reusejp_1735_;
}
else
{
lean_object* v_reuseFailAlloc_1739_; 
v_reuseFailAlloc_1739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1739_, 0, v_vars_1728_);
lean_ctor_set(v_reuseFailAlloc_1739_, 1, v___x_1734_);
v___x_1736_ = v_reuseFailAlloc_1739_;
goto v_reusejp_1735_;
}
v_reusejp_1735_:
{
lean_object* v___x_1737_; 
v___x_1737_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1719_, v_args_1720_, v___x_1721_, v_head_1725_, v_derivedValMap_1722_, v___x_1736_);
lean_dec(v_head_1725_);
v_x_1723_ = v___x_1737_;
v_x_1724_ = v_tail_1726_;
goto _start;
}
}
}
v___jp_1741_:
{
lean_object* v_vars_1742_; uint8_t v___x_1743_; 
v_vars_1742_ = lean_ctor_get(v___x_1719_, 0);
v___x_1743_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1742_, v_head_1725_);
if (v___x_1743_ == 0)
{
lean_object* v___x_1744_; lean_object* v___x_1745_; uint8_t v___x_1746_; 
v___x_1744_ = lean_unsigned_to_nat(0u);
v___x_1745_ = lean_array_get_size(v_args_1720_);
v___x_1746_ = lean_nat_dec_lt(v___x_1744_, v___x_1745_);
if (v___x_1746_ == 0)
{
goto v___jp_1727_;
}
else
{
if (v___x_1746_ == 0)
{
goto v___jp_1727_;
}
else
{
size_t v___x_1747_; size_t v___x_1748_; uint8_t v___x_1749_; 
v___x_1747_ = ((size_t)0ULL);
v___x_1748_ = lean_usize_of_nat(v___x_1745_);
v___x_1749_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(v_head_1725_, v_args_1720_, v___x_1747_, v___x_1748_);
if (v___x_1749_ == 0)
{
goto v___jp_1727_;
}
else
{
lean_object* v___x_1750_; 
v___x_1750_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1719_, v_args_1720_, v___x_1721_, v_head_1725_, v_derivedValMap_1722_, v_x_1723_);
lean_dec(v_head_1725_);
v_x_1723_ = v___x_1750_;
v_x_1724_ = v_tail_1726_;
goto _start;
}
}
}
}
else
{
if (v___x_1721_ == 0)
{
lean_object* v___x_1752_; 
v___x_1752_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1719_, v_args_1720_, v___x_1721_, v_head_1725_, v_derivedValMap_1722_, v_x_1723_);
lean_dec(v_head_1725_);
v_x_1723_ = v___x_1752_;
v_x_1724_ = v_tail_1726_;
goto _start;
}
else
{
goto v___jp_1727_;
}
}
}
}
else
{
return v_x_1723_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4(lean_object* v___x_1764_, lean_object* v_args_1765_, uint8_t v___x_1766_, lean_object* v_derivedValMap_1767_, lean_object* v_x_1768_, lean_object* v_x_1769_){
_start:
{
if (!lean_is_scalar(v_x_1769_))
{
lean_object* v_head_1770_; lean_object* v_tail_1771_; lean_object* v_cinfo_1799_; lean_object* v_parents_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; uint8_t v___x_1803_; 
v_head_1770_ = lean_ctor_get(v_x_1769_, 0);
lean_inc(v_head_1770_);
v_tail_1771_ = lean_ctor_get(v_x_1769_, 1);
lean_inc(v_tail_1771_);
lean_dec_ref_known(v_x_1769_, 2);
v_cinfo_1799_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_1767_, v_head_1770_);
v_parents_1800_ = lean_ctor_get(v_cinfo_1799_, 0);
lean_inc_ref(v_parents_1800_);
lean_dec_ref(v_cinfo_1799_);
v___x_1801_ = lean_unsigned_to_nat(0u);
v___x_1802_ = lean_array_get_size(v_parents_1800_);
v___x_1803_ = lean_nat_dec_lt(v___x_1801_, v___x_1802_);
if (v___x_1803_ == 0)
{
lean_dec_ref(v_parents_1800_);
goto v___jp_1786_;
}
else
{
size_t v___x_1804_; size_t v___x_1805_; uint8_t v___x_1806_; 
v___x_1804_ = ((size_t)0ULL);
v___x_1805_ = lean_usize_of_nat(v___x_1802_);
v___x_1806_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_1768_, v_parents_1800_, v___x_1804_, v___x_1805_);
lean_dec_ref(v_parents_1800_);
if (v___x_1806_ == 0)
{
goto v___jp_1786_;
}
else
{
lean_object* v___x_1807_; lean_object* v___x_1808_; 
v___x_1807_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1764_, v_args_1765_, v___x_1766_, v_head_1770_, v_derivedValMap_1767_, v_x_1768_);
lean_dec(v_head_1770_);
v___x_1808_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1764_, v_args_1765_, v___x_1766_, v_derivedValMap_1767_, v___x_1807_, v_tail_1771_);
return v___x_1808_;
}
}
v___jp_1772_:
{
lean_object* v_vars_1773_; lean_object* v_borrows_1774_; lean_object* v___x_1776_; uint8_t v_isShared_1777_; uint8_t v_isSharedCheck_1785_; 
v_vars_1773_ = lean_ctor_get(v_x_1768_, 0);
v_borrows_1774_ = lean_ctor_get(v_x_1768_, 1);
v_isSharedCheck_1785_ = !lean_is_exclusive(v_x_1768_);
if (v_isSharedCheck_1785_ == 0)
{
v___x_1776_ = v_x_1768_;
v_isShared_1777_ = v_isSharedCheck_1785_;
goto v_resetjp_1775_;
}
else
{
lean_inc(v_borrows_1774_);
lean_inc(v_vars_1773_);
lean_dec(v_x_1768_);
v___x_1776_ = lean_box(0);
v_isShared_1777_ = v_isSharedCheck_1785_;
goto v_resetjp_1775_;
}
v_resetjp_1775_:
{
lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1781_; 
v___x_1778_ = lean_box(0);
lean_inc(v_head_1770_);
v___x_1779_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_1774_, v_head_1770_, v___x_1778_);
if (v_isShared_1777_ == 0)
{
lean_ctor_set(v___x_1776_, 1, v___x_1779_);
v___x_1781_ = v___x_1776_;
goto v_reusejp_1780_;
}
else
{
lean_object* v_reuseFailAlloc_1784_; 
v_reuseFailAlloc_1784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1784_, 0, v_vars_1773_);
lean_ctor_set(v_reuseFailAlloc_1784_, 1, v___x_1779_);
v___x_1781_ = v_reuseFailAlloc_1784_;
goto v_reusejp_1780_;
}
v_reusejp_1780_:
{
lean_object* v___x_1782_; lean_object* v___x_1783_; 
v___x_1782_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1764_, v_args_1765_, v___x_1766_, v_head_1770_, v_derivedValMap_1767_, v___x_1781_);
lean_dec(v_head_1770_);
v___x_1783_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1764_, v_args_1765_, v___x_1766_, v_derivedValMap_1767_, v___x_1782_, v_tail_1771_);
return v___x_1783_;
}
}
}
v___jp_1786_:
{
lean_object* v_vars_1787_; uint8_t v___x_1788_; 
v_vars_1787_ = lean_ctor_get(v___x_1764_, 0);
v___x_1788_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1787_, v_head_1770_);
if (v___x_1788_ == 0)
{
lean_object* v___x_1789_; lean_object* v___x_1790_; uint8_t v___x_1791_; 
v___x_1789_ = lean_unsigned_to_nat(0u);
v___x_1790_ = lean_array_get_size(v_args_1765_);
v___x_1791_ = lean_nat_dec_lt(v___x_1789_, v___x_1790_);
if (v___x_1791_ == 0)
{
goto v___jp_1772_;
}
else
{
if (v___x_1791_ == 0)
{
goto v___jp_1772_;
}
else
{
size_t v___x_1792_; size_t v___x_1793_; uint8_t v___x_1794_; 
v___x_1792_ = ((size_t)0ULL);
v___x_1793_ = lean_usize_of_nat(v___x_1790_);
v___x_1794_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(v_head_1770_, v_args_1765_, v___x_1792_, v___x_1793_);
if (v___x_1794_ == 0)
{
goto v___jp_1772_;
}
else
{
lean_object* v___x_1795_; lean_object* v___x_1796_; 
v___x_1795_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1764_, v_args_1765_, v___x_1766_, v_head_1770_, v_derivedValMap_1767_, v_x_1768_);
lean_dec(v_head_1770_);
v___x_1796_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1764_, v_args_1765_, v___x_1766_, v_derivedValMap_1767_, v___x_1795_, v_tail_1771_);
return v___x_1796_;
}
}
}
}
else
{
if (v___x_1766_ == 0)
{
lean_object* v___x_1797_; lean_object* v___x_1798_; 
v___x_1797_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1764_, v_args_1765_, v___x_1766_, v_head_1770_, v_derivedValMap_1767_, v_x_1768_);
lean_dec(v_head_1770_);
v___x_1798_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1764_, v_args_1765_, v___x_1766_, v_derivedValMap_1767_, v___x_1797_, v_tail_1771_);
return v___x_1798_;
}
else
{
goto v___jp_1772_;
}
}
}
}
else
{
return v_x_1768_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(lean_object* v___x_1809_, lean_object* v_args_1810_, uint8_t v___x_1811_, lean_object* v_fvarId_1812_, lean_object* v_derivedValMap_1813_, lean_object* v_liveVars_1814_){
_start:
{
lean_object* v___x_1815_; 
v___x_1815_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_derivedValMap_1813_, v_fvarId_1812_);
if (lean_obj_tag(v___x_1815_) == 1)
{
lean_object* v_val_1816_; lean_object* v_children_1817_; lean_object* v___x_1818_; 
v_val_1816_ = lean_ctor_get(v___x_1815_, 0);
lean_inc(v_val_1816_);
lean_dec_ref_known(v___x_1815_, 1);
v_children_1817_ = lean_ctor_get(v_val_1816_, 1);
lean_inc(v_children_1817_);
lean_dec(v_val_1816_);
v___x_1818_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4(v___x_1809_, v_args_1810_, v___x_1811_, v_derivedValMap_1813_, v_liveVars_1814_, v_children_1817_);
return v___x_1818_;
}
else
{
lean_dec(v___x_1815_);
return v_liveVars_1814_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1___boxed(lean_object* v___x_1819_, lean_object* v_args_1820_, lean_object* v___x_1821_, lean_object* v_fvarId_1822_, lean_object* v_derivedValMap_1823_, lean_object* v_liveVars_1824_){
_start:
{
uint8_t v___x_1738__boxed_1825_; lean_object* v_res_1826_; 
v___x_1738__boxed_1825_ = lean_unbox(v___x_1821_);
v_res_1826_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1819_, v_args_1820_, v___x_1738__boxed_1825_, v_fvarId_1822_, v_derivedValMap_1823_, v_liveVars_1824_);
lean_dec(v_derivedValMap_1823_);
lean_dec(v_fvarId_1822_);
lean_dec_ref(v_args_1820_);
lean_dec_ref(v___x_1819_);
return v_res_1826_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7___boxed(lean_object* v___x_1827_, lean_object* v_args_1828_, lean_object* v___x_1829_, lean_object* v_derivedValMap_1830_, lean_object* v_x_1831_, lean_object* v_x_1832_){
_start:
{
uint8_t v___x_1743__boxed_1833_; lean_object* v_res_1834_; 
v___x_1743__boxed_1833_ = lean_unbox(v___x_1829_);
v_res_1834_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1827_, v_args_1828_, v___x_1743__boxed_1833_, v_derivedValMap_1830_, v_x_1831_, v_x_1832_);
lean_dec(v_derivedValMap_1830_);
lean_dec_ref(v_args_1828_);
lean_dec_ref(v___x_1827_);
return v_res_1834_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4___boxed(lean_object* v___x_1835_, lean_object* v_args_1836_, lean_object* v___x_1837_, lean_object* v_derivedValMap_1838_, lean_object* v_x_1839_, lean_object* v_x_1840_){
_start:
{
uint8_t v___x_1775__boxed_1841_; lean_object* v_res_1842_; 
v___x_1775__boxed_1841_ = lean_unbox(v___x_1837_);
v_res_1842_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4(v___x_1835_, v_args_1836_, v___x_1775__boxed_1841_, v_derivedValMap_1838_, v_x_1839_, v_x_1840_);
lean_dec(v_derivedValMap_1838_);
lean_dec_ref(v_args_1836_);
lean_dec_ref(v___x_1835_);
return v_res_1842_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(lean_object* v_args_1843_, lean_object* v_fvarId_1844_, lean_object* v_a_1845_, lean_object* v_a_1846_){
_start:
{
lean_object* v___x_1848_; lean_object* v_vars_1849_; uint8_t v___x_1850_; 
v___x_1848_ = lean_st_ref_get(v_a_1846_);
v_vars_1849_ = lean_ctor_get(v___x_1848_, 0);
lean_inc_ref(v_vars_1849_);
lean_dec(v___x_1848_);
v___x_1850_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1849_, v_fvarId_1844_);
lean_dec_ref(v_vars_1849_);
if (v___x_1850_ == 0)
{
lean_object* v_derivedValMap_1851_; lean_object* v___x_1852_; lean_object* v_vars_1853_; lean_object* v_borrows_1854_; lean_object* v___x_1856_; uint8_t v_isShared_1857_; uint8_t v_isSharedCheck_1868_; 
v_derivedValMap_1851_ = lean_ctor_get(v_a_1845_, 2);
v___x_1852_ = lean_st_ref_take(v_a_1846_);
v_vars_1853_ = lean_ctor_get(v___x_1852_, 0);
v_borrows_1854_ = lean_ctor_get(v___x_1852_, 1);
v_isSharedCheck_1868_ = !lean_is_exclusive(v___x_1852_);
if (v_isSharedCheck_1868_ == 0)
{
v___x_1856_ = v___x_1852_;
v_isShared_1857_ = v_isSharedCheck_1868_;
goto v_resetjp_1855_;
}
else
{
lean_inc(v_borrows_1854_);
lean_inc(v_vars_1853_);
lean_dec(v___x_1852_);
v___x_1856_ = lean_box(0);
v_isShared_1857_ = v_isSharedCheck_1868_;
goto v_resetjp_1855_;
}
v_resetjp_1855_:
{
lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1861_; 
v___x_1858_ = lean_box(0);
lean_inc(v_fvarId_1844_);
v___x_1859_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_vars_1853_, v_fvarId_1844_, v___x_1858_);
if (v_isShared_1857_ == 0)
{
lean_ctor_set(v___x_1856_, 0, v___x_1859_);
v___x_1861_ = v___x_1856_;
goto v_reusejp_1860_;
}
else
{
lean_object* v_reuseFailAlloc_1867_; 
v_reuseFailAlloc_1867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1867_, 0, v___x_1859_);
lean_ctor_set(v_reuseFailAlloc_1867_, 1, v_borrows_1854_);
v___x_1861_ = v_reuseFailAlloc_1867_;
goto v_reusejp_1860_;
}
v_reusejp_1860_:
{
lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; uint8_t v_tag_1866_; 
v___x_1862_ = lean_st_ref_put(v_a_1846_, v___x_1861_);
v___x_1863_ = lean_st_ref_take(v_a_1846_);
lean_inc(v___x_1863_);
v___x_1864_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1863_, v_args_1843_, v___x_1850_, v_fvarId_1844_, v_derivedValMap_1851_, v___x_1863_);
lean_dec(v_fvarId_1844_);
lean_dec(v___x_1863_);
v___x_1865_ = lean_st_ref_put(v_a_1846_, v___x_1864_);
v_tag_1866_ = 0;
struct lean_results_1 _res = {v___x_1858_, v_tag_1866_};
return _res;
}
}
}
else
{
lean_object* v___x_1869_; uint8_t v_tag_1870_; 
lean_dec(v_fvarId_1844_);
v___x_1869_ = lean_box(0);
v_tag_1870_ = 0;
struct lean_results_1 _res = {v___x_1869_, v_tag_1870_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg___boxed(lean_object* v_args_1871_, lean_object* v_fvarId_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_){
_start:
{
lean_object* v_res_1876_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(v_args_1871_, v_fvarId_1872_, v_a_1873_, v_a_1874_);
v_res_1876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1876_, 0, _res.v0);
}
lean_dec(v_a_1874_);
lean_dec_ref(v_a_1873_);
lean_dec_ref(v_args_1871_);
return v_res_1876_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2(lean_object* v_args_1877_, lean_object* v_as_1878_, size_t v_i_1879_, size_t v_stop_1880_, lean_object* v_b_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_){
_start:
{
lean_object* v_a_1890_; uint8_t v___x_1895_; 
v___x_1895_ = lean_usize_dec_eq(v_i_1879_, v_stop_1880_);
if (v___x_1895_ == 0)
{
lean_object* v___x_1896_; 
v___x_1896_ = lean_array_uget_borrowed(v_as_1878_, v_i_1879_);
if (!lean_is_scalar(v___x_1896_))
{
lean_object* v_fvarId_1898_; lean_object* v___y_1899_; uint8_t v___y_1900_; 
v_fvarId_1898_ = lean_ctor_get(v___x_1896_, 0);
lean_inc(v_fvarId_1898_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(v_args_1877_, v_fvarId_1898_, v___y_1882_, v___y_1883_);
v___y_1899_ = _res.v0;
v___y_1900_ = _res.v1;
}
if (v___y_1900_ == 0)
{
v_a_1890_ = v___y_1899_;
goto v___jp_1889_;
}
else
{
struct lean_results_1 _res = {v___y_1899_, v___y_1900_};
return _res;
}
}
else
{
lean_object* v___x_1897_; 
v___x_1897_ = lean_box(0);
v_a_1890_ = v___x_1897_;
goto v___jp_1889_;
}
}
else
{
uint8_t v_tag_1901_; 
v_tag_1901_ = 0;
struct lean_results_1 _res = {v_b_1881_, v_tag_1901_};
return _res;
}
v___jp_1889_:
{
size_t v___x_1891_; size_t v___x_1892_; 
v___x_1891_ = ((size_t)1ULL);
v___x_1892_ = lean_usize_add(v_i_1879_, v___x_1891_);
v_i_1879_ = v___x_1892_;
v_b_1881_ = v_a_1890_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2___boxed(lean_object* v_args_1902_, lean_object* v_as_1903_, lean_object* v_i_1904_, lean_object* v_stop_1905_, lean_object* v_b_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_){
_start:
{
size_t v_i_boxed_1914_; size_t v_stop_boxed_1915_; lean_object* v_res_1916_; 
v_i_boxed_1914_ = lean_unbox_usize(v_i_1904_);
lean_dec(v_i_1904_);
v_stop_boxed_1915_ = lean_unbox_usize(v_stop_1905_);
lean_dec(v_stop_1905_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2(v_args_1902_, v_as_1903_, v_i_boxed_1914_, v_stop_boxed_1915_, v_b_1906_, v___y_1907_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_, v___y_1912_);
v_res_1916_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1916_, 0, _res.v0);
}
lean_dec(v___y_1912_);
lean_dec_ref(v___y_1911_);
lean_dec(v___y_1910_);
lean_dec_ref(v___y_1909_);
lean_dec(v___y_1908_);
lean_dec_ref(v___y_1907_);
lean_dec_ref(v_as_1903_);
lean_dec_ref(v_args_1902_);
return v_res_1916_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(lean_object* v_args_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_){
_start:
{
lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; uint8_t v___x_1928_; 
v___x_1925_ = lean_unsigned_to_nat(0u);
v___x_1926_ = lean_array_get_size(v_args_1917_);
v___x_1927_ = lean_box(0);
v___x_1928_ = lean_nat_dec_lt(v___x_1925_, v___x_1926_);
if (v___x_1928_ == 0)
{
uint8_t v_tag_1929_; 
v_tag_1929_ = 0;
struct lean_results_1 _res = {v___x_1927_, v_tag_1929_};
return _res;
}
else
{
size_t v___x_1930_; size_t v___x_1931_; 
v___x_1930_ = ((size_t)0ULL);
v___x_1931_ = lean_usize_of_nat(v___x_1926_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2(v_args_1917_, v_args_1917_, v___x_1930_, v___x_1931_, v___x_1927_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_, v_a_1923_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs___boxed(lean_object* v_args_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_, lean_object* v_a_1939_, lean_object* v_a_1940_, lean_object* v_a_1941_){
_start:
{
lean_object* v_res_1942_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_, v_a_1940_);
v_res_1942_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1942_, 0, _res.v0);
}
lean_dec(v_a_1940_);
lean_dec_ref(v_a_1939_);
lean_dec(v_a_1938_);
lean_dec_ref(v_a_1937_);
lean_dec(v_a_1936_);
lean_dec_ref(v_a_1935_);
lean_dec_ref(v_args_1934_);
return v_res_1942_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1(lean_object* v_args_1943_, lean_object* v_fvarId_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(v_args_1943_, v_fvarId_1944_, v_a_1945_, v_a_1946_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___boxed(lean_object* v_args_1954_, lean_object* v_fvarId_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_){
_start:
{
lean_object* v_res_1963_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1(v_args_1954_, v_fvarId_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_);
v_res_1963_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1963_, 0, _res.v0);
}
lean_dec(v_a_1961_);
lean_dec_ref(v_a_1960_);
lean_dec(v_a_1959_);
lean_dec_ref(v_a_1958_);
lean_dec(v_a_1957_);
lean_dec_ref(v_a_1956_);
lean_dec_ref(v_args_1954_);
return v_res_1963_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1964_; 
v___x_1964_ = l_instMonadEIO___redArg();
return v___x_1964_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1(lean_object* v_msg_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_){
_start:
{
lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v_toApplicative_1979_; lean_object* v___x_1981_; uint8_t v_isShared_1982_; uint8_t v_isSharedCheck_2042_; 
v___x_1977_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0);
v___x_1978_ = l_StateRefT_x27_instMonad___redArg(v___x_1977_);
v_toApplicative_1979_ = lean_ctor_get(v___x_1978_, 0);
v_isSharedCheck_2042_ = !lean_is_exclusive(v___x_1978_);
if (v_isSharedCheck_2042_ == 0)
{
lean_object* v_unused_2043_; 
v_unused_2043_ = lean_ctor_get(v___x_1978_, 1);
lean_dec(v_unused_2043_);
v___x_1981_ = v___x_1978_;
v_isShared_1982_ = v_isSharedCheck_2042_;
goto v_resetjp_1980_;
}
else
{
lean_inc(v_toApplicative_1979_);
lean_dec(v___x_1978_);
v___x_1981_ = lean_box(0);
v_isShared_1982_ = v_isSharedCheck_2042_;
goto v_resetjp_1980_;
}
v_resetjp_1980_:
{
lean_object* v_toFunctor_1983_; lean_object* v_toSeq_1984_; lean_object* v_toSeqLeft_1985_; lean_object* v_toSeqRight_1986_; lean_object* v___x_1988_; uint8_t v_isShared_1989_; uint8_t v_isSharedCheck_2040_; 
v_toFunctor_1983_ = lean_ctor_get(v_toApplicative_1979_, 0);
v_toSeq_1984_ = lean_ctor_get(v_toApplicative_1979_, 2);
v_toSeqLeft_1985_ = lean_ctor_get(v_toApplicative_1979_, 3);
v_toSeqRight_1986_ = lean_ctor_get(v_toApplicative_1979_, 4);
v_isSharedCheck_2040_ = !lean_is_exclusive(v_toApplicative_1979_);
if (v_isSharedCheck_2040_ == 0)
{
lean_object* v_unused_2041_; 
v_unused_2041_ = lean_ctor_get(v_toApplicative_1979_, 1);
lean_dec(v_unused_2041_);
v___x_1988_ = v_toApplicative_1979_;
v_isShared_1989_ = v_isSharedCheck_2040_;
goto v_resetjp_1987_;
}
else
{
lean_inc(v_toSeqRight_1986_);
lean_inc(v_toSeqLeft_1985_);
lean_inc(v_toSeq_1984_);
lean_inc(v_toFunctor_1983_);
lean_dec(v_toApplicative_1979_);
v___x_1988_ = lean_box(0);
v_isShared_1989_ = v_isSharedCheck_2040_;
goto v_resetjp_1987_;
}
v_resetjp_1987_:
{
lean_object* v___f_1990_; lean_object* v___f_1991_; lean_object* v___f_1992_; lean_object* v___f_1993_; lean_object* v___x_1994_; lean_object* v___f_1995_; lean_object* v___f_1996_; lean_object* v___f_1997_; lean_object* v___x_1999_; 
v___f_1990_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__1));
v___f_1991_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__2));
lean_inc_ref(v_toFunctor_1983_);
v___f_1992_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1992_, 0, v_toFunctor_1983_);
v___f_1993_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1993_, 0, v_toFunctor_1983_);
v___x_1994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1994_, 0, v___f_1992_);
lean_ctor_set(v___x_1994_, 1, v___f_1993_);
v___f_1995_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1995_, 0, v_toSeqRight_1986_);
v___f_1996_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1996_, 0, v_toSeqLeft_1985_);
v___f_1997_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1997_, 0, v_toSeq_1984_);
if (v_isShared_1989_ == 0)
{
lean_ctor_set(v___x_1988_, 4, v___f_1995_);
lean_ctor_set(v___x_1988_, 3, v___f_1996_);
lean_ctor_set(v___x_1988_, 2, v___f_1997_);
lean_ctor_set(v___x_1988_, 1, v___f_1990_);
lean_ctor_set(v___x_1988_, 0, v___x_1994_);
v___x_1999_ = v___x_1988_;
goto v_reusejp_1998_;
}
else
{
lean_object* v_reuseFailAlloc_2039_; 
v_reuseFailAlloc_2039_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2039_, 0, v___x_1994_);
lean_ctor_set(v_reuseFailAlloc_2039_, 1, v___f_1990_);
lean_ctor_set(v_reuseFailAlloc_2039_, 2, v___f_1997_);
lean_ctor_set(v_reuseFailAlloc_2039_, 3, v___f_1996_);
lean_ctor_set(v_reuseFailAlloc_2039_, 4, v___f_1995_);
v___x_1999_ = v_reuseFailAlloc_2039_;
goto v_reusejp_1998_;
}
v_reusejp_1998_:
{
lean_object* v___x_2001_; 
if (v_isShared_1982_ == 0)
{
lean_ctor_set(v___x_1981_, 1, v___f_1991_);
lean_ctor_set(v___x_1981_, 0, v___x_1999_);
v___x_2001_ = v___x_1981_;
goto v_reusejp_2000_;
}
else
{
lean_object* v_reuseFailAlloc_2038_; 
v_reuseFailAlloc_2038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2038_, 0, v___x_1999_);
lean_ctor_set(v_reuseFailAlloc_2038_, 1, v___f_1991_);
v___x_2001_ = v_reuseFailAlloc_2038_;
goto v_reusejp_2000_;
}
v_reusejp_2000_:
{
lean_object* v___x_2002_; lean_object* v_toApplicative_2003_; lean_object* v___x_2005_; uint8_t v_isShared_2006_; uint8_t v_isSharedCheck_2036_; 
v___x_2002_ = l_StateRefT_x27_instMonad___redArg(v___x_2001_);
v_toApplicative_2003_ = lean_ctor_get(v___x_2002_, 0);
v_isSharedCheck_2036_ = !lean_is_exclusive(v___x_2002_);
if (v_isSharedCheck_2036_ == 0)
{
lean_object* v_unused_2037_; 
v_unused_2037_ = lean_ctor_get(v___x_2002_, 1);
lean_dec(v_unused_2037_);
v___x_2005_ = v___x_2002_;
v_isShared_2006_ = v_isSharedCheck_2036_;
goto v_resetjp_2004_;
}
else
{
lean_inc(v_toApplicative_2003_);
lean_dec(v___x_2002_);
v___x_2005_ = lean_box(0);
v_isShared_2006_ = v_isSharedCheck_2036_;
goto v_resetjp_2004_;
}
v_resetjp_2004_:
{
lean_object* v_toFunctor_2007_; lean_object* v_toSeq_2008_; lean_object* v_toSeqLeft_2009_; lean_object* v_toSeqRight_2010_; lean_object* v___x_2012_; uint8_t v_isShared_2013_; uint8_t v_isSharedCheck_2034_; 
v_toFunctor_2007_ = lean_ctor_get(v_toApplicative_2003_, 0);
v_toSeq_2008_ = lean_ctor_get(v_toApplicative_2003_, 2);
v_toSeqLeft_2009_ = lean_ctor_get(v_toApplicative_2003_, 3);
v_toSeqRight_2010_ = lean_ctor_get(v_toApplicative_2003_, 4);
v_isSharedCheck_2034_ = !lean_is_exclusive(v_toApplicative_2003_);
if (v_isSharedCheck_2034_ == 0)
{
lean_object* v_unused_2035_; 
v_unused_2035_ = lean_ctor_get(v_toApplicative_2003_, 1);
lean_dec(v_unused_2035_);
v___x_2012_ = v_toApplicative_2003_;
v_isShared_2013_ = v_isSharedCheck_2034_;
goto v_resetjp_2011_;
}
else
{
lean_inc(v_toSeqRight_2010_);
lean_inc(v_toSeqLeft_2009_);
lean_inc(v_toSeq_2008_);
lean_inc(v_toFunctor_2007_);
lean_dec(v_toApplicative_2003_);
v___x_2012_ = lean_box(0);
v_isShared_2013_ = v_isSharedCheck_2034_;
goto v_resetjp_2011_;
}
v_resetjp_2011_:
{
lean_object* v___f_2014_; lean_object* v___f_2015_; lean_object* v___f_2016_; lean_object* v___f_2017_; lean_object* v___x_2018_; lean_object* v___f_2019_; lean_object* v___f_2020_; lean_object* v___f_2021_; lean_object* v___x_2023_; 
v___f_2014_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__3));
v___f_2015_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__4));
lean_inc_ref(v_toFunctor_2007_);
v___f_2016_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2016_, 0, v_toFunctor_2007_);
v___f_2017_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2017_, 0, v_toFunctor_2007_);
v___x_2018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2018_, 0, v___f_2016_);
lean_ctor_set(v___x_2018_, 1, v___f_2017_);
v___f_2019_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2019_, 0, v_toSeqRight_2010_);
v___f_2020_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2020_, 0, v_toSeqLeft_2009_);
v___f_2021_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2021_, 0, v_toSeq_2008_);
if (v_isShared_2013_ == 0)
{
lean_ctor_set(v___x_2012_, 4, v___f_2019_);
lean_ctor_set(v___x_2012_, 3, v___f_2020_);
lean_ctor_set(v___x_2012_, 2, v___f_2021_);
lean_ctor_set(v___x_2012_, 1, v___f_2014_);
lean_ctor_set(v___x_2012_, 0, v___x_2018_);
v___x_2023_ = v___x_2012_;
goto v_reusejp_2022_;
}
else
{
lean_object* v_reuseFailAlloc_2033_; 
v_reuseFailAlloc_2033_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2033_, 0, v___x_2018_);
lean_ctor_set(v_reuseFailAlloc_2033_, 1, v___f_2014_);
lean_ctor_set(v_reuseFailAlloc_2033_, 2, v___f_2021_);
lean_ctor_set(v_reuseFailAlloc_2033_, 3, v___f_2020_);
lean_ctor_set(v_reuseFailAlloc_2033_, 4, v___f_2019_);
v___x_2023_ = v_reuseFailAlloc_2033_;
goto v_reusejp_2022_;
}
v_reusejp_2022_:
{
lean_object* v___x_2025_; 
if (v_isShared_2006_ == 0)
{
lean_ctor_set(v___x_2005_, 1, v___f_2015_);
lean_ctor_set(v___x_2005_, 0, v___x_2023_);
v___x_2025_ = v___x_2005_;
goto v_reusejp_2024_;
}
else
{
lean_object* v_reuseFailAlloc_2032_; 
v_reuseFailAlloc_2032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2032_, 0, v___x_2023_);
lean_ctor_set(v_reuseFailAlloc_2032_, 1, v___f_2015_);
v___x_2025_ = v_reuseFailAlloc_2032_;
goto v_reusejp_2024_;
}
v_reusejp_2024_:
{
lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___f_2029_; lean_object* v___x_900__overap_2030_; lean_object* v___x_2031_; 
v___x_2026_ = l_StateRefT_x27_instMonad___redArg(v___x_2025_);
v___x_2027_ = lean_box(0);
v___x_2028_ = l_instInhabitedOfMonad___redArg(v___x_2026_, v___x_2027_);
v___f_2029_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2029_, 0, v___x_2028_);
v___x_900__overap_2030_ = lean_panic_fn_borrowed(v___f_2029_, v_msg_1969_);
lean_dec_ref(v___f_2029_);
lean_inc(v___y_1975_);
lean_inc_ref(v___y_1974_);
lean_inc(v___y_1973_);
lean_inc_ref(v___y_1972_);
lean_inc(v___y_1971_);
lean_inc_ref(v___y_1970_);
v___x_2031_ = lean_apply_7(v___x_900__overap_2030_, v___y_1970_, v___y_1971_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2031_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2031_);
lean_dec_ref(v___x_2031_);
return _res;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___boxed(lean_object* v_msg_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_){
_start:
{
lean_object* v_res_2052_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1(v_msg_2044_, v___y_2045_, v___y_2046_, v___y_2047_, v___y_2048_, v___y_2049_, v___y_2050_);
v_res_2052_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2052_, 0, _res.v0);
}
lean_dec(v___y_2050_);
lean_dec_ref(v___y_2049_);
lean_dec(v___y_2048_);
lean_dec_ref(v___y_2047_);
lean_dec(v___y_2046_);
lean_dec_ref(v___y_2045_);
return v_res_2052_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(lean_object* v___x_2053_, uint8_t v___x_2054_, lean_object* v_derivedValMap_2055_, lean_object* v_x_2056_, lean_object* v_x_2057_){
_start:
{
if (!lean_is_scalar(v_x_2057_))
{
lean_object* v_head_2058_; lean_object* v_tail_2059_; lean_object* v_cinfo_2079_; lean_object* v_parents_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; uint8_t v___x_2083_; 
v_head_2058_ = lean_ctor_get(v_x_2057_, 0);
lean_inc(v_head_2058_);
v_tail_2059_ = lean_ctor_get(v_x_2057_, 1);
lean_inc(v_tail_2059_);
lean_dec_ref_known(v_x_2057_, 2);
v_cinfo_2079_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2055_, v_head_2058_);
v_parents_2080_ = lean_ctor_get(v_cinfo_2079_, 0);
lean_inc_ref(v_parents_2080_);
lean_dec_ref(v_cinfo_2079_);
v___x_2081_ = lean_unsigned_to_nat(0u);
v___x_2082_ = lean_array_get_size(v_parents_2080_);
v___x_2083_ = lean_nat_dec_lt(v___x_2081_, v___x_2082_);
if (v___x_2083_ == 0)
{
lean_dec_ref(v_parents_2080_);
goto v___jp_2074_;
}
else
{
size_t v___x_2084_; size_t v___x_2085_; uint8_t v___x_2086_; 
v___x_2084_ = ((size_t)0ULL);
v___x_2085_ = lean_usize_of_nat(v___x_2082_);
v___x_2086_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2056_, v_parents_2080_, v___x_2084_, v___x_2085_);
lean_dec_ref(v_parents_2080_);
if (v___x_2086_ == 0)
{
goto v___jp_2074_;
}
else
{
lean_object* v___x_2087_; 
v___x_2087_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2053_, v___x_2054_, v_head_2058_, v_derivedValMap_2055_, v_x_2056_);
lean_dec(v_head_2058_);
v_x_2056_ = v___x_2087_;
v_x_2057_ = v_tail_2059_;
goto _start;
}
}
v___jp_2060_:
{
lean_object* v_vars_2061_; lean_object* v_borrows_2062_; lean_object* v___x_2064_; uint8_t v_isShared_2065_; uint8_t v_isSharedCheck_2073_; 
v_vars_2061_ = lean_ctor_get(v_x_2056_, 0);
v_borrows_2062_ = lean_ctor_get(v_x_2056_, 1);
v_isSharedCheck_2073_ = !lean_is_exclusive(v_x_2056_);
if (v_isSharedCheck_2073_ == 0)
{
v___x_2064_ = v_x_2056_;
v_isShared_2065_ = v_isSharedCheck_2073_;
goto v_resetjp_2063_;
}
else
{
lean_inc(v_borrows_2062_);
lean_inc(v_vars_2061_);
lean_dec(v_x_2056_);
v___x_2064_ = lean_box(0);
v_isShared_2065_ = v_isSharedCheck_2073_;
goto v_resetjp_2063_;
}
v_resetjp_2063_:
{
lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___x_2069_; 
v___x_2066_ = lean_box(0);
lean_inc(v_head_2058_);
v___x_2067_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2062_, v_head_2058_, v___x_2066_);
if (v_isShared_2065_ == 0)
{
lean_ctor_set(v___x_2064_, 1, v___x_2067_);
v___x_2069_ = v___x_2064_;
goto v_reusejp_2068_;
}
else
{
lean_object* v_reuseFailAlloc_2072_; 
v_reuseFailAlloc_2072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2072_, 0, v_vars_2061_);
lean_ctor_set(v_reuseFailAlloc_2072_, 1, v___x_2067_);
v___x_2069_ = v_reuseFailAlloc_2072_;
goto v_reusejp_2068_;
}
v_reusejp_2068_:
{
lean_object* v___x_2070_; 
v___x_2070_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2053_, v___x_2054_, v_head_2058_, v_derivedValMap_2055_, v___x_2069_);
lean_dec(v_head_2058_);
v_x_2056_ = v___x_2070_;
v_x_2057_ = v_tail_2059_;
goto _start;
}
}
}
v___jp_2074_:
{
lean_object* v_vars_2075_; uint8_t v___x_2076_; 
v_vars_2075_ = lean_ctor_get(v___x_2053_, 0);
v___x_2076_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2075_, v_head_2058_);
if (v___x_2076_ == 0)
{
goto v___jp_2060_;
}
else
{
if (v___x_2054_ == 0)
{
lean_object* v___x_2077_; 
v___x_2077_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2053_, v___x_2054_, v_head_2058_, v_derivedValMap_2055_, v_x_2056_);
lean_dec(v_head_2058_);
v_x_2056_ = v___x_2077_;
v_x_2057_ = v_tail_2059_;
goto _start;
}
else
{
goto v___jp_2060_;
}
}
}
}
else
{
return v_x_2056_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2(lean_object* v___x_2089_, uint8_t v___x_2090_, lean_object* v_derivedValMap_2091_, lean_object* v_x_2092_, lean_object* v_x_2093_){
_start:
{
if (!lean_is_scalar(v_x_2093_))
{
lean_object* v_head_2094_; lean_object* v_tail_2095_; lean_object* v_cinfo_2115_; lean_object* v_parents_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; uint8_t v___x_2119_; 
v_head_2094_ = lean_ctor_get(v_x_2093_, 0);
lean_inc(v_head_2094_);
v_tail_2095_ = lean_ctor_get(v_x_2093_, 1);
lean_inc(v_tail_2095_);
lean_dec_ref_known(v_x_2093_, 2);
v_cinfo_2115_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2091_, v_head_2094_);
v_parents_2116_ = lean_ctor_get(v_cinfo_2115_, 0);
lean_inc_ref(v_parents_2116_);
lean_dec_ref(v_cinfo_2115_);
v___x_2117_ = lean_unsigned_to_nat(0u);
v___x_2118_ = lean_array_get_size(v_parents_2116_);
v___x_2119_ = lean_nat_dec_lt(v___x_2117_, v___x_2118_);
if (v___x_2119_ == 0)
{
lean_dec_ref(v_parents_2116_);
goto v___jp_2110_;
}
else
{
size_t v___x_2120_; size_t v___x_2121_; uint8_t v___x_2122_; 
v___x_2120_ = ((size_t)0ULL);
v___x_2121_ = lean_usize_of_nat(v___x_2118_);
v___x_2122_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2092_, v_parents_2116_, v___x_2120_, v___x_2121_);
lean_dec_ref(v_parents_2116_);
if (v___x_2122_ == 0)
{
goto v___jp_2110_;
}
else
{
lean_object* v___x_2123_; lean_object* v___x_2124_; 
v___x_2123_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2089_, v___x_2090_, v_head_2094_, v_derivedValMap_2091_, v_x_2092_);
lean_dec(v_head_2094_);
v___x_2124_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2089_, v___x_2090_, v_derivedValMap_2091_, v___x_2123_, v_tail_2095_);
return v___x_2124_;
}
}
v___jp_2096_:
{
lean_object* v_vars_2097_; lean_object* v_borrows_2098_; lean_object* v___x_2100_; uint8_t v_isShared_2101_; uint8_t v_isSharedCheck_2109_; 
v_vars_2097_ = lean_ctor_get(v_x_2092_, 0);
v_borrows_2098_ = lean_ctor_get(v_x_2092_, 1);
v_isSharedCheck_2109_ = !lean_is_exclusive(v_x_2092_);
if (v_isSharedCheck_2109_ == 0)
{
v___x_2100_ = v_x_2092_;
v_isShared_2101_ = v_isSharedCheck_2109_;
goto v_resetjp_2099_;
}
else
{
lean_inc(v_borrows_2098_);
lean_inc(v_vars_2097_);
lean_dec(v_x_2092_);
v___x_2100_ = lean_box(0);
v_isShared_2101_ = v_isSharedCheck_2109_;
goto v_resetjp_2099_;
}
v_resetjp_2099_:
{
lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2105_; 
v___x_2102_ = lean_box(0);
lean_inc(v_head_2094_);
v___x_2103_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2098_, v_head_2094_, v___x_2102_);
if (v_isShared_2101_ == 0)
{
lean_ctor_set(v___x_2100_, 1, v___x_2103_);
v___x_2105_ = v___x_2100_;
goto v_reusejp_2104_;
}
else
{
lean_object* v_reuseFailAlloc_2108_; 
v_reuseFailAlloc_2108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2108_, 0, v_vars_2097_);
lean_ctor_set(v_reuseFailAlloc_2108_, 1, v___x_2103_);
v___x_2105_ = v_reuseFailAlloc_2108_;
goto v_reusejp_2104_;
}
v_reusejp_2104_:
{
lean_object* v___x_2106_; lean_object* v___x_2107_; 
v___x_2106_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2089_, v___x_2090_, v_head_2094_, v_derivedValMap_2091_, v___x_2105_);
lean_dec(v_head_2094_);
v___x_2107_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2089_, v___x_2090_, v_derivedValMap_2091_, v___x_2106_, v_tail_2095_);
return v___x_2107_;
}
}
}
v___jp_2110_:
{
lean_object* v_vars_2111_; uint8_t v___x_2112_; 
v_vars_2111_ = lean_ctor_get(v___x_2089_, 0);
v___x_2112_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2111_, v_head_2094_);
if (v___x_2112_ == 0)
{
goto v___jp_2096_;
}
else
{
if (v___x_2090_ == 0)
{
lean_object* v___x_2113_; lean_object* v___x_2114_; 
v___x_2113_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2089_, v___x_2090_, v_head_2094_, v_derivedValMap_2091_, v_x_2092_);
lean_dec(v_head_2094_);
v___x_2114_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2089_, v___x_2090_, v_derivedValMap_2091_, v___x_2113_, v_tail_2095_);
return v___x_2114_;
}
else
{
goto v___jp_2096_;
}
}
}
}
else
{
return v_x_2092_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(lean_object* v___x_2125_, uint8_t v___x_2126_, lean_object* v_fvarId_2127_, lean_object* v_derivedValMap_2128_, lean_object* v_liveVars_2129_){
_start:
{
lean_object* v___x_2130_; 
v___x_2130_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_derivedValMap_2128_, v_fvarId_2127_);
if (lean_obj_tag(v___x_2130_) == 1)
{
lean_object* v_val_2131_; lean_object* v_children_2132_; lean_object* v___x_2133_; 
v_val_2131_ = lean_ctor_get(v___x_2130_, 0);
lean_inc(v_val_2131_);
lean_dec_ref_known(v___x_2130_, 1);
v_children_2132_ = lean_ctor_get(v_val_2131_, 1);
lean_inc(v_children_2132_);
lean_dec(v_val_2131_);
v___x_2133_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2(v___x_2125_, v___x_2126_, v_derivedValMap_2128_, v_liveVars_2129_, v_children_2132_);
return v___x_2133_;
}
else
{
lean_dec(v___x_2130_);
return v_liveVars_2129_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0___boxed(lean_object* v___x_2134_, lean_object* v___x_2135_, lean_object* v_fvarId_2136_, lean_object* v_derivedValMap_2137_, lean_object* v_liveVars_2138_){
_start:
{
uint8_t v___x_1511__boxed_2139_; lean_object* v_res_2140_; 
v___x_1511__boxed_2139_ = lean_unbox(v___x_2135_);
v_res_2140_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2134_, v___x_1511__boxed_2139_, v_fvarId_2136_, v_derivedValMap_2137_, v_liveVars_2138_);
lean_dec(v_derivedValMap_2137_);
lean_dec(v_fvarId_2136_);
lean_dec_ref(v___x_2134_);
return v_res_2140_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v___x_2141_, lean_object* v___x_2142_, lean_object* v_derivedValMap_2143_, lean_object* v_x_2144_, lean_object* v_x_2145_){
_start:
{
uint8_t v___x_1516__boxed_2146_; lean_object* v_res_2147_; 
v___x_1516__boxed_2146_ = lean_unbox(v___x_2142_);
v_res_2147_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2141_, v___x_1516__boxed_2146_, v_derivedValMap_2143_, v_x_2144_, v_x_2145_);
lean_dec(v_derivedValMap_2143_);
lean_dec_ref(v___x_2141_);
return v_res_2147_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2___boxed(lean_object* v___x_2148_, lean_object* v___x_2149_, lean_object* v_derivedValMap_2150_, lean_object* v_x_2151_, lean_object* v_x_2152_){
_start:
{
uint8_t v___x_1540__boxed_2153_; lean_object* v_res_2154_; 
v___x_1540__boxed_2153_ = lean_unbox(v___x_2149_);
v_res_2154_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2(v___x_2148_, v___x_1540__boxed_2153_, v_derivedValMap_2150_, v_x_2151_, v_x_2152_);
lean_dec(v_derivedValMap_2150_);
lean_dec_ref(v___x_2148_);
return v_res_2154_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(lean_object* v_fvarId_2155_, lean_object* v_a_2156_, lean_object* v_a_2157_){
_start:
{
lean_object* v___x_2159_; lean_object* v_vars_2160_; uint8_t v___x_2161_; 
v___x_2159_ = lean_st_ref_get(v_a_2157_);
v_vars_2160_ = lean_ctor_get(v___x_2159_, 0);
lean_inc_ref(v_vars_2160_);
lean_dec(v___x_2159_);
v___x_2161_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2160_, v_fvarId_2155_);
lean_dec_ref(v_vars_2160_);
if (v___x_2161_ == 0)
{
lean_object* v_derivedValMap_2162_; lean_object* v___x_2163_; lean_object* v_vars_2164_; lean_object* v_borrows_2165_; lean_object* v___x_2167_; uint8_t v_isShared_2168_; uint8_t v_isSharedCheck_2179_; 
v_derivedValMap_2162_ = lean_ctor_get(v_a_2156_, 2);
v___x_2163_ = lean_st_ref_take(v_a_2157_);
v_vars_2164_ = lean_ctor_get(v___x_2163_, 0);
v_borrows_2165_ = lean_ctor_get(v___x_2163_, 1);
v_isSharedCheck_2179_ = !lean_is_exclusive(v___x_2163_);
if (v_isSharedCheck_2179_ == 0)
{
v___x_2167_ = v___x_2163_;
v_isShared_2168_ = v_isSharedCheck_2179_;
goto v_resetjp_2166_;
}
else
{
lean_inc(v_borrows_2165_);
lean_inc(v_vars_2164_);
lean_dec(v___x_2163_);
v___x_2167_ = lean_box(0);
v_isShared_2168_ = v_isSharedCheck_2179_;
goto v_resetjp_2166_;
}
v_resetjp_2166_:
{
lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2172_; 
v___x_2169_ = lean_box(0);
lean_inc(v_fvarId_2155_);
v___x_2170_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_vars_2164_, v_fvarId_2155_, v___x_2169_);
if (v_isShared_2168_ == 0)
{
lean_ctor_set(v___x_2167_, 0, v___x_2170_);
v___x_2172_ = v___x_2167_;
goto v_reusejp_2171_;
}
else
{
lean_object* v_reuseFailAlloc_2178_; 
v_reuseFailAlloc_2178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2178_, 0, v___x_2170_);
lean_ctor_set(v_reuseFailAlloc_2178_, 1, v_borrows_2165_);
v___x_2172_ = v_reuseFailAlloc_2178_;
goto v_reusejp_2171_;
}
v_reusejp_2171_:
{
lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; uint8_t v_tag_2177_; 
v___x_2173_ = lean_st_ref_put(v_a_2157_, v___x_2172_);
v___x_2174_ = lean_st_ref_take(v_a_2157_);
lean_inc(v___x_2174_);
v___x_2175_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2174_, v___x_2161_, v_fvarId_2155_, v_derivedValMap_2162_, v___x_2174_);
lean_dec(v_fvarId_2155_);
lean_dec(v___x_2174_);
v___x_2176_ = lean_st_ref_put(v_a_2157_, v___x_2175_);
v_tag_2177_ = 0;
struct lean_results_1 _res = {v___x_2169_, v_tag_2177_};
return _res;
}
}
}
else
{
lean_object* v___x_2180_; uint8_t v_tag_2181_; 
lean_dec(v_fvarId_2155_);
v___x_2180_ = lean_box(0);
v_tag_2181_ = 0;
struct lean_results_1 _res = {v___x_2180_, v_tag_2181_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg___boxed(lean_object* v_fvarId_2182_, lean_object* v_a_2183_, lean_object* v_a_2184_, lean_object* v_a_2185_){
_start:
{
lean_object* v_res_2186_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2182_, v_a_2183_, v_a_2184_);
v_res_2186_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2186_, 0, _res.v0);
}
lean_dec(v_a_2184_);
lean_dec_ref(v_a_2183_);
return v_res_2186_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1(void){
_start:
{
lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; 
v___x_2188_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_2189_ = lean_unsigned_to_nat(20u);
v___x_2190_ = lean_unsigned_to_nat(343u);
v___x_2191_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__0));
v___x_2192_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_2193_ = l_mkPanicMessageWithDecl(v___x_2192_, v___x_2191_, v___x_2190_, v___x_2189_, v___x_2188_);
return v___x_2193_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue(lean_object* v_value_2194_, lean_object* v_a_2195_, lean_object* v_a_2196_, lean_object* v_a_2197_, lean_object* v_a_2198_, lean_object* v_a_2199_, lean_object* v_a_2200_){
_start:
{
switch(lean_obj_tag(v_value_2194_))
{
case 4:
{
lean_object* v_fvarId_2202_; lean_object* v_args_2203_; lean_object* v___y_2204_; uint8_t v___y_2205_; lean_object* v___y_2206_; uint8_t v___y_2207_; 
v_fvarId_2202_ = lean_ctor_get(v_value_2194_, 0);
lean_inc(v_fvarId_2202_);
v_args_2203_ = lean_ctor_get(v_value_2194_, 1);
lean_inc_ref(v_args_2203_);
lean_dec_ref_known(v_value_2194_, 2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2202_, v_a_2195_, v_a_2196_);
v___y_2204_ = _res.v0;
v___y_2205_ = _res.v1;
}
lean_dec(v___y_2204_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2203_, v_a_2195_, v_a_2196_, v_a_2197_, v_a_2198_, v_a_2199_, v_a_2200_);
v___y_2206_ = _res.v0;
v___y_2207_ = _res.v1;
}
lean_dec_ref(v_args_2203_);
struct lean_results_1 _res = {v___y_2206_, v___y_2207_};
return _res;
}
case 5:
{
lean_object* v_args_2208_; lean_object* v___y_2209_; uint8_t v___y_2210_; 
v_args_2208_ = lean_ctor_get(v_value_2194_, 1);
lean_inc_ref(v_args_2208_);
lean_dec_ref_known(v_value_2194_, 2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2208_, v_a_2195_, v_a_2196_, v_a_2197_, v_a_2198_, v_a_2199_, v_a_2200_);
v___y_2209_ = _res.v0;
v___y_2210_ = _res.v1;
}
lean_dec_ref(v_args_2208_);
struct lean_results_1 _res = {v___y_2209_, v___y_2210_};
return _res;
}
case 6:
{
lean_object* v_var_2211_; 
v_var_2211_ = lean_ctor_get(v_value_2194_, 1);
lean_inc(v_var_2211_);
lean_dec_ref_known(v_value_2194_, 2);
return l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2211_, v_a_2195_, v_a_2196_);
}
case 7:
{
lean_object* v_var_2214_; 
v_var_2214_ = lean_ctor_get(v_value_2194_, 1);
lean_inc(v_var_2214_);
lean_dec_ref_known(v_value_2194_, 2);
return l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2214_, v_a_2195_, v_a_2196_);
}
case 8:
{
lean_object* v_var_2217_; 
v_var_2217_ = lean_ctor_get(v_value_2194_, 2);
lean_inc(v_var_2217_);
lean_dec_ref_known(v_value_2194_, 3);
return l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2217_, v_a_2195_, v_a_2196_);
}
case 9:
{
lean_object* v_args_2220_; lean_object* v___y_2221_; uint8_t v___y_2222_; 
v_args_2220_ = lean_ctor_get(v_value_2194_, 1);
lean_inc_ref(v_args_2220_);
lean_dec_ref_known(v_value_2194_, 2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2220_, v_a_2195_, v_a_2196_, v_a_2197_, v_a_2198_, v_a_2199_, v_a_2200_);
v___y_2221_ = _res.v0;
v___y_2222_ = _res.v1;
}
lean_dec_ref(v_args_2220_);
struct lean_results_1 _res = {v___y_2221_, v___y_2222_};
return _res;
}
case 10:
{
lean_object* v_args_2223_; lean_object* v___y_2224_; uint8_t v___y_2225_; 
v_args_2223_ = lean_ctor_get(v_value_2194_, 1);
lean_inc_ref(v_args_2223_);
lean_dec_ref_known(v_value_2194_, 2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2223_, v_a_2195_, v_a_2196_, v_a_2197_, v_a_2198_, v_a_2199_, v_a_2200_);
v___y_2224_ = _res.v0;
v___y_2225_ = _res.v1;
}
lean_dec_ref(v_args_2223_);
struct lean_results_1 _res = {v___y_2224_, v___y_2225_};
return _res;
}
case 11:
{
lean_object* v_var_2226_; 
v_var_2226_ = lean_ctor_get(v_value_2194_, 1);
lean_inc(v_var_2226_);
lean_dec_ref_known(v_value_2194_, 2);
return l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2226_, v_a_2195_, v_a_2196_);
}
case 12:
{
lean_object* v_var_2229_; lean_object* v_args_2230_; lean_object* v___y_2231_; uint8_t v___y_2232_; lean_object* v___y_2233_; uint8_t v___y_2234_; 
v_var_2229_ = lean_ctor_get(v_value_2194_, 0);
lean_inc(v_var_2229_);
v_args_2230_ = lean_ctor_get(v_value_2194_, 2);
lean_inc_ref(v_args_2230_);
lean_dec_ref_known(v_value_2194_, 3);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2229_, v_a_2195_, v_a_2196_);
v___y_2231_ = _res.v0;
v___y_2232_ = _res.v1;
}
lean_dec(v___y_2231_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2230_, v_a_2195_, v_a_2196_, v_a_2197_, v_a_2198_, v_a_2199_, v_a_2200_);
v___y_2233_ = _res.v0;
v___y_2234_ = _res.v1;
}
lean_dec_ref(v_args_2230_);
struct lean_results_1 _res = {v___y_2233_, v___y_2234_};
return _res;
}
case 13:
{
lean_object* v_fvarId_2235_; 
v_fvarId_2235_ = lean_ctor_get(v_value_2194_, 1);
lean_inc(v_fvarId_2235_);
lean_dec_ref_known(v_value_2194_, 2);
return l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2235_, v_a_2195_, v_a_2196_);
}
case 14:
{
lean_object* v_fvarId_2238_; 
v_fvarId_2238_ = lean_ctor_get(v_value_2194_, 0);
lean_inc(v_fvarId_2238_);
lean_dec_ref_known(v_value_2194_, 1);
return l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2238_, v_a_2195_, v_a_2196_);
}
case 15:
{
lean_object* v___x_2241_; 
lean_dec_ref_known(v_value_2194_, 1);
v___x_2241_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1(v___x_2241_, v_a_2195_, v_a_2196_, v_a_2197_, v_a_2198_, v_a_2199_, v_a_2200_);
}
default: 
{
lean_object* v___x_2244_; uint8_t v_tag_2245_; 
lean_dec(v_value_2194_);
v___x_2244_ = lean_box(0);
v_tag_2245_ = 0;
struct lean_results_1 _res = {v___x_2244_, v_tag_2245_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___boxed(lean_object* v_value_2246_, lean_object* v_a_2247_, lean_object* v_a_2248_, lean_object* v_a_2249_, lean_object* v_a_2250_, lean_object* v_a_2251_, lean_object* v_a_2252_, lean_object* v_a_2253_){
_start:
{
lean_object* v_res_2254_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue(v_value_2246_, v_a_2247_, v_a_2248_, v_a_2249_, v_a_2250_, v_a_2251_, v_a_2252_);
v_res_2254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2254_, 0, _res.v0);
}
lean_dec(v_a_2252_);
lean_dec_ref(v_a_2251_);
lean_dec(v_a_2250_);
lean_dec_ref(v_a_2249_);
lean_dec(v_a_2248_);
lean_dec_ref(v_a_2247_);
return v_res_2254_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0(lean_object* v_fvarId_2255_, lean_object* v_a_2256_, lean_object* v_a_2257_, lean_object* v_a_2258_, lean_object* v_a_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2255_, v_a_2256_, v_a_2257_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___boxed(lean_object* v_fvarId_2265_, lean_object* v_a_2266_, lean_object* v_a_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_){
_start:
{
lean_object* v_res_2273_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0(v_fvarId_2265_, v_a_2266_, v_a_2267_, v_a_2268_, v_a_2269_, v_a_2270_, v_a_2271_);
v_res_2273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2273_, 0, _res.v0);
}
lean_dec(v_a_2271_);
lean_dec_ref(v_a_2270_);
lean_dec(v_a_2269_);
lean_dec_ref(v_a_2268_);
lean_dec(v_a_2267_);
lean_dec_ref(v_a_2266_);
return v_res_2273_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg(lean_object* v_fvarId_2274_, lean_object* v_a_2275_){
_start:
{
lean_object* v___x_2277_; lean_object* v_vars_2278_; lean_object* v_borrows_2279_; lean_object* v___x_2281_; uint8_t v_isShared_2282_; uint8_t v_isSharedCheck_2293_; 
v___x_2277_ = lean_st_ref_take(v_a_2275_);
v_vars_2278_ = lean_ctor_get(v___x_2277_, 0);
v_borrows_2279_ = lean_ctor_get(v___x_2277_, 1);
v_isSharedCheck_2293_ = !lean_is_exclusive(v___x_2277_);
if (v_isSharedCheck_2293_ == 0)
{
v___x_2281_ = v___x_2277_;
v_isShared_2282_ = v_isSharedCheck_2293_;
goto v_resetjp_2280_;
}
else
{
lean_inc(v_borrows_2279_);
lean_inc(v_vars_2278_);
lean_dec(v___x_2277_);
v___x_2281_ = lean_box(0);
v_isShared_2282_ = v_isSharedCheck_2293_;
goto v_resetjp_2280_;
}
v_resetjp_2280_:
{
lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v_vars_2286_; lean_object* v_borrows_2287_; lean_object* v___x_2289_; 
v___x_2283_ = lean_box(0);
v___x_2284_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_2285_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
lean_inc(v_fvarId_2274_);
v_vars_2286_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2284_, v___x_2285_, v_vars_2278_, v_fvarId_2274_);
v_borrows_2287_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2284_, v___x_2285_, v_borrows_2279_, v_fvarId_2274_);
if (v_isShared_2282_ == 0)
{
lean_ctor_set(v___x_2281_, 1, v_borrows_2287_);
lean_ctor_set(v___x_2281_, 0, v_vars_2286_);
v___x_2289_ = v___x_2281_;
goto v_reusejp_2288_;
}
else
{
lean_object* v_reuseFailAlloc_2292_; 
v_reuseFailAlloc_2292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2292_, 0, v_vars_2286_);
lean_ctor_set(v_reuseFailAlloc_2292_, 1, v_borrows_2287_);
v___x_2289_ = v_reuseFailAlloc_2292_;
goto v_reusejp_2288_;
}
v_reusejp_2288_:
{
lean_object* v___x_2290_; uint8_t v_tag_2291_; 
v___x_2290_ = lean_st_ref_put(v_a_2275_, v___x_2289_);
v_tag_2291_ = 0;
struct lean_results_1 _res = {v___x_2283_, v_tag_2291_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg___boxed(lean_object* v_fvarId_2294_, lean_object* v_a_2295_, lean_object* v_a_2296_){
_start:
{
lean_object* v_res_2297_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg(v_fvarId_2294_, v_a_2295_);
v_res_2297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2297_, 0, _res.v0);
}
lean_dec(v_a_2295_);
return v_res_2297_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar(lean_object* v_fvarId_2298_, lean_object* v_a_2299_, lean_object* v_a_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_){
_start:
{
lean_object* v___x_2306_; lean_object* v_vars_2307_; lean_object* v_borrows_2308_; lean_object* v___x_2310_; uint8_t v_isShared_2311_; uint8_t v_isSharedCheck_2322_; 
v___x_2306_ = lean_st_ref_take(v_a_2300_);
v_vars_2307_ = lean_ctor_get(v___x_2306_, 0);
v_borrows_2308_ = lean_ctor_get(v___x_2306_, 1);
v_isSharedCheck_2322_ = !lean_is_exclusive(v___x_2306_);
if (v_isSharedCheck_2322_ == 0)
{
v___x_2310_ = v___x_2306_;
v_isShared_2311_ = v_isSharedCheck_2322_;
goto v_resetjp_2309_;
}
else
{
lean_inc(v_borrows_2308_);
lean_inc(v_vars_2307_);
lean_dec(v___x_2306_);
v___x_2310_ = lean_box(0);
v_isShared_2311_ = v_isSharedCheck_2322_;
goto v_resetjp_2309_;
}
v_resetjp_2309_:
{
lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v_vars_2315_; lean_object* v_borrows_2316_; lean_object* v___x_2318_; 
v___x_2312_ = lean_box(0);
v___x_2313_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_2314_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
lean_inc(v_fvarId_2298_);
v_vars_2315_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2313_, v___x_2314_, v_vars_2307_, v_fvarId_2298_);
v_borrows_2316_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2313_, v___x_2314_, v_borrows_2308_, v_fvarId_2298_);
if (v_isShared_2311_ == 0)
{
lean_ctor_set(v___x_2310_, 1, v_borrows_2316_);
lean_ctor_set(v___x_2310_, 0, v_vars_2315_);
v___x_2318_ = v___x_2310_;
goto v_reusejp_2317_;
}
else
{
lean_object* v_reuseFailAlloc_2321_; 
v_reuseFailAlloc_2321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2321_, 0, v_vars_2315_);
lean_ctor_set(v_reuseFailAlloc_2321_, 1, v_borrows_2316_);
v___x_2318_ = v_reuseFailAlloc_2321_;
goto v_reusejp_2317_;
}
v_reusejp_2317_:
{
lean_object* v___x_2319_; uint8_t v_tag_2320_; 
v___x_2319_ = lean_st_ref_put(v_a_2300_, v___x_2318_);
v_tag_2320_ = 0;
struct lean_results_1 _res = {v___x_2312_, v_tag_2320_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___boxed(lean_object* v_fvarId_2323_, lean_object* v_a_2324_, lean_object* v_a_2325_, lean_object* v_a_2326_, lean_object* v_a_2327_, lean_object* v_a_2328_, lean_object* v_a_2329_, lean_object* v_a_2330_){
_start:
{
lean_object* v_res_2331_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar(v_fvarId_2323_, v_a_2324_, v_a_2325_, v_a_2326_, v_a_2327_, v_a_2328_, v_a_2329_);
v_res_2331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2331_, 0, _res.v0);
}
lean_dec(v_a_2329_);
lean_dec_ref(v_a_2328_);
lean_dec(v_a_2327_);
lean_dec_ref(v_a_2326_);
lean_dec(v_a_2325_);
lean_dec_ref(v_a_2324_);
return v_res_2331_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(lean_object* v_liveVars_2332_, lean_object* v_derivedValMap_2333_, lean_object* v_x_2334_, lean_object* v_x_2335_){
_start:
{
if (!lean_is_scalar(v_x_2335_))
{
lean_object* v_head_2336_; lean_object* v_tail_2337_; lean_object* v_cinfo_2356_; lean_object* v_parents_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; uint8_t v___x_2360_; 
v_head_2336_ = lean_ctor_get(v_x_2335_, 0);
lean_inc(v_head_2336_);
v_tail_2337_ = lean_ctor_get(v_x_2335_, 1);
lean_inc(v_tail_2337_);
lean_dec_ref_known(v_x_2335_, 2);
v_cinfo_2356_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2333_, v_head_2336_);
v_parents_2357_ = lean_ctor_get(v_cinfo_2356_, 0);
lean_inc_ref(v_parents_2357_);
lean_dec_ref(v_cinfo_2356_);
v___x_2358_ = lean_unsigned_to_nat(0u);
v___x_2359_ = lean_array_get_size(v_parents_2357_);
v___x_2360_ = lean_nat_dec_lt(v___x_2358_, v___x_2359_);
if (v___x_2360_ == 0)
{
lean_dec_ref(v_parents_2357_);
goto v___jp_2338_;
}
else
{
size_t v___x_2361_; size_t v___x_2362_; uint8_t v___x_2363_; 
v___x_2361_ = ((size_t)0ULL);
v___x_2362_ = lean_usize_of_nat(v___x_2359_);
v___x_2363_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2334_, v_parents_2357_, v___x_2361_, v___x_2362_);
lean_dec_ref(v_parents_2357_);
if (v___x_2363_ == 0)
{
goto v___jp_2338_;
}
else
{
lean_object* v___x_2364_; 
v___x_2364_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2332_, v_head_2336_, v_derivedValMap_2333_, v_x_2334_);
lean_dec(v_head_2336_);
v_x_2334_ = v___x_2364_;
v_x_2335_ = v_tail_2337_;
goto _start;
}
}
v___jp_2338_:
{
lean_object* v_vars_2339_; uint8_t v___x_2340_; 
v_vars_2339_ = lean_ctor_get(v_liveVars_2332_, 0);
v___x_2340_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2339_, v_head_2336_);
if (v___x_2340_ == 0)
{
lean_object* v_vars_2341_; lean_object* v_borrows_2342_; lean_object* v___x_2344_; uint8_t v_isShared_2345_; uint8_t v_isSharedCheck_2353_; 
v_vars_2341_ = lean_ctor_get(v_x_2334_, 0);
v_borrows_2342_ = lean_ctor_get(v_x_2334_, 1);
v_isSharedCheck_2353_ = !lean_is_exclusive(v_x_2334_);
if (v_isSharedCheck_2353_ == 0)
{
v___x_2344_ = v_x_2334_;
v_isShared_2345_ = v_isSharedCheck_2353_;
goto v_resetjp_2343_;
}
else
{
lean_inc(v_borrows_2342_);
lean_inc(v_vars_2341_);
lean_dec(v_x_2334_);
v___x_2344_ = lean_box(0);
v_isShared_2345_ = v_isSharedCheck_2353_;
goto v_resetjp_2343_;
}
v_resetjp_2343_:
{
lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2349_; 
v___x_2346_ = lean_box(0);
lean_inc(v_head_2336_);
v___x_2347_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2342_, v_head_2336_, v___x_2346_);
if (v_isShared_2345_ == 0)
{
lean_ctor_set(v___x_2344_, 1, v___x_2347_);
v___x_2349_ = v___x_2344_;
goto v_reusejp_2348_;
}
else
{
lean_object* v_reuseFailAlloc_2352_; 
v_reuseFailAlloc_2352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2352_, 0, v_vars_2341_);
lean_ctor_set(v_reuseFailAlloc_2352_, 1, v___x_2347_);
v___x_2349_ = v_reuseFailAlloc_2352_;
goto v_reusejp_2348_;
}
v_reusejp_2348_:
{
lean_object* v___x_2350_; 
v___x_2350_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2332_, v_head_2336_, v_derivedValMap_2333_, v___x_2349_);
lean_dec(v_head_2336_);
v_x_2334_ = v___x_2350_;
v_x_2335_ = v_tail_2337_;
goto _start;
}
}
}
else
{
lean_object* v___x_2354_; 
v___x_2354_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2332_, v_head_2336_, v_derivedValMap_2333_, v_x_2334_);
lean_dec(v_head_2336_);
v_x_2334_ = v___x_2354_;
v_x_2335_ = v_tail_2337_;
goto _start;
}
}
}
else
{
return v_x_2334_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0(lean_object* v_liveVars_2366_, lean_object* v_derivedValMap_2367_, lean_object* v_x_2368_, lean_object* v_x_2369_){
_start:
{
if (!lean_is_scalar(v_x_2369_))
{
lean_object* v_head_2370_; lean_object* v_tail_2371_; lean_object* v_cinfo_2390_; lean_object* v_parents_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; uint8_t v___x_2394_; 
v_head_2370_ = lean_ctor_get(v_x_2369_, 0);
lean_inc(v_head_2370_);
v_tail_2371_ = lean_ctor_get(v_x_2369_, 1);
lean_inc(v_tail_2371_);
lean_dec_ref_known(v_x_2369_, 2);
v_cinfo_2390_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2367_, v_head_2370_);
v_parents_2391_ = lean_ctor_get(v_cinfo_2390_, 0);
lean_inc_ref(v_parents_2391_);
lean_dec_ref(v_cinfo_2390_);
v___x_2392_ = lean_unsigned_to_nat(0u);
v___x_2393_ = lean_array_get_size(v_parents_2391_);
v___x_2394_ = lean_nat_dec_lt(v___x_2392_, v___x_2393_);
if (v___x_2394_ == 0)
{
lean_dec_ref(v_parents_2391_);
goto v___jp_2372_;
}
else
{
size_t v___x_2395_; size_t v___x_2396_; uint8_t v___x_2397_; 
v___x_2395_ = ((size_t)0ULL);
v___x_2396_ = lean_usize_of_nat(v___x_2393_);
v___x_2397_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2368_, v_parents_2391_, v___x_2395_, v___x_2396_);
lean_dec_ref(v_parents_2391_);
if (v___x_2397_ == 0)
{
goto v___jp_2372_;
}
else
{
lean_object* v___x_2398_; lean_object* v___x_2399_; 
v___x_2398_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2366_, v_head_2370_, v_derivedValMap_2367_, v_x_2368_);
lean_dec(v_head_2370_);
v___x_2399_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2366_, v_derivedValMap_2367_, v___x_2398_, v_tail_2371_);
return v___x_2399_;
}
}
v___jp_2372_:
{
lean_object* v_vars_2373_; uint8_t v___x_2374_; 
v_vars_2373_ = lean_ctor_get(v_liveVars_2366_, 0);
v___x_2374_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2373_, v_head_2370_);
if (v___x_2374_ == 0)
{
lean_object* v_vars_2375_; lean_object* v_borrows_2376_; lean_object* v___x_2378_; uint8_t v_isShared_2379_; uint8_t v_isSharedCheck_2387_; 
v_vars_2375_ = lean_ctor_get(v_x_2368_, 0);
v_borrows_2376_ = lean_ctor_get(v_x_2368_, 1);
v_isSharedCheck_2387_ = !lean_is_exclusive(v_x_2368_);
if (v_isSharedCheck_2387_ == 0)
{
v___x_2378_ = v_x_2368_;
v_isShared_2379_ = v_isSharedCheck_2387_;
goto v_resetjp_2377_;
}
else
{
lean_inc(v_borrows_2376_);
lean_inc(v_vars_2375_);
lean_dec(v_x_2368_);
v___x_2378_ = lean_box(0);
v_isShared_2379_ = v_isSharedCheck_2387_;
goto v_resetjp_2377_;
}
v_resetjp_2377_:
{
lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2383_; 
v___x_2380_ = lean_box(0);
lean_inc(v_head_2370_);
v___x_2381_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2376_, v_head_2370_, v___x_2380_);
if (v_isShared_2379_ == 0)
{
lean_ctor_set(v___x_2378_, 1, v___x_2381_);
v___x_2383_ = v___x_2378_;
goto v_reusejp_2382_;
}
else
{
lean_object* v_reuseFailAlloc_2386_; 
v_reuseFailAlloc_2386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2386_, 0, v_vars_2375_);
lean_ctor_set(v_reuseFailAlloc_2386_, 1, v___x_2381_);
v___x_2383_ = v_reuseFailAlloc_2386_;
goto v_reusejp_2382_;
}
v_reusejp_2382_:
{
lean_object* v___x_2384_; lean_object* v___x_2385_; 
v___x_2384_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2366_, v_head_2370_, v_derivedValMap_2367_, v___x_2383_);
lean_dec(v_head_2370_);
v___x_2385_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2366_, v_derivedValMap_2367_, v___x_2384_, v_tail_2371_);
return v___x_2385_;
}
}
}
else
{
lean_object* v___x_2388_; lean_object* v___x_2389_; 
v___x_2388_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2366_, v_head_2370_, v_derivedValMap_2367_, v_x_2368_);
lean_dec(v_head_2370_);
v___x_2389_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2366_, v_derivedValMap_2367_, v___x_2388_, v_tail_2371_);
return v___x_2389_;
}
}
}
else
{
return v_x_2368_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(lean_object* v_liveVars_2400_, lean_object* v_fvarId_2401_, lean_object* v_derivedValMap_2402_, lean_object* v_liveVars_2403_){
_start:
{
lean_object* v___x_2404_; 
v___x_2404_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_derivedValMap_2402_, v_fvarId_2401_);
if (lean_obj_tag(v___x_2404_) == 1)
{
lean_object* v_val_2405_; lean_object* v_children_2406_; lean_object* v___x_2407_; 
v_val_2405_ = lean_ctor_get(v___x_2404_, 0);
lean_inc(v_val_2405_);
lean_dec_ref_known(v___x_2404_, 1);
v_children_2406_ = lean_ctor_get(v_val_2405_, 1);
lean_inc(v_children_2406_);
lean_dec(v_val_2405_);
v___x_2407_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0(v_liveVars_2400_, v_derivedValMap_2402_, v_liveVars_2403_, v_children_2406_);
return v___x_2407_;
}
else
{
lean_dec(v___x_2404_);
return v_liveVars_2403_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0___boxed(lean_object* v_liveVars_2408_, lean_object* v_fvarId_2409_, lean_object* v_derivedValMap_2410_, lean_object* v_liveVars_2411_){
_start:
{
lean_object* v_res_2412_; 
v_res_2412_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2408_, v_fvarId_2409_, v_derivedValMap_2410_, v_liveVars_2411_);
lean_dec(v_derivedValMap_2410_);
lean_dec(v_fvarId_2409_);
lean_dec_ref(v_liveVars_2408_);
return v_res_2412_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1___boxed(lean_object* v_liveVars_2413_, lean_object* v_derivedValMap_2414_, lean_object* v_x_2415_, lean_object* v_x_2416_){
_start:
{
lean_object* v_res_2417_; 
v_res_2417_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2413_, v_derivedValMap_2414_, v_x_2415_, v_x_2416_);
lean_dec(v_derivedValMap_2414_);
lean_dec_ref(v_liveVars_2413_);
return v_res_2417_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0___boxed(lean_object* v_liveVars_2418_, lean_object* v_derivedValMap_2419_, lean_object* v_x_2420_, lean_object* v_x_2421_){
_start:
{
lean_object* v_res_2422_; 
v_res_2422_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0(v_liveVars_2418_, v_derivedValMap_2419_, v_x_2420_, v_x_2421_);
lean_dec(v_derivedValMap_2419_);
lean_dec_ref(v_liveVars_2418_);
return v_res_2422_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2(lean_object* v_a_2423_, lean_object* v_liveVars_2424_, lean_object* v_x_2425_, lean_object* v_x_2426_){
_start:
{
if (!lean_is_scalar(v_x_2426_))
{
lean_object* v_key_2427_; lean_object* v_tail_2428_; lean_object* v_derivedValMap_2429_; lean_object* v___x_2430_; 
v_key_2427_ = lean_ctor_get(v_x_2426_, 0);
v_tail_2428_ = lean_ctor_get(v_x_2426_, 2);
v_derivedValMap_2429_ = lean_ctor_get(v_a_2423_, 2);
v___x_2430_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2424_, v_key_2427_, v_derivedValMap_2429_, v_x_2425_);
v_x_2425_ = v___x_2430_;
v_x_2426_ = v_tail_2428_;
goto _start;
}
else
{
return v_x_2425_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2___boxed(lean_object* v_a_2432_, lean_object* v_liveVars_2433_, lean_object* v_x_2434_, lean_object* v_x_2435_){
_start:
{
lean_object* v_res_2436_; 
v_res_2436_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2(v_a_2432_, v_liveVars_2433_, v_x_2434_, v_x_2435_);
lean_dec(v_x_2435_);
lean_dec_ref(v_liveVars_2433_);
lean_dec_ref(v_a_2432_);
return v_res_2436_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1(lean_object* v_a_2437_, lean_object* v_liveVars_2438_, lean_object* v_x_2439_, lean_object* v_x_2440_){
_start:
{
if (!lean_is_scalar(v_x_2440_))
{
lean_object* v_key_2441_; lean_object* v_tail_2442_; lean_object* v_derivedValMap_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; 
v_key_2441_ = lean_ctor_get(v_x_2440_, 0);
v_tail_2442_ = lean_ctor_get(v_x_2440_, 2);
v_derivedValMap_2443_ = lean_ctor_get(v_a_2437_, 2);
v___x_2444_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2438_, v_key_2441_, v_derivedValMap_2443_, v_x_2439_);
v___x_2445_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2(v_a_2437_, v_liveVars_2438_, v___x_2444_, v_tail_2442_);
return v___x_2445_;
}
else
{
return v_x_2439_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1___boxed(lean_object* v_a_2446_, lean_object* v_liveVars_2447_, lean_object* v_x_2448_, lean_object* v_x_2449_){
_start:
{
lean_object* v_res_2450_; 
v_res_2450_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1(v_a_2446_, v_liveVars_2447_, v_x_2448_, v_x_2449_);
lean_dec(v_x_2449_);
lean_dec_ref(v_liveVars_2447_);
lean_dec_ref(v_a_2446_);
return v_res_2450_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(lean_object* v_a_2451_, lean_object* v_liveVars_2452_, lean_object* v_as_2453_, size_t v_i_2454_, size_t v_stop_2455_, lean_object* v_b_2456_){
_start:
{
uint8_t v___x_2457_; 
v___x_2457_ = lean_usize_dec_eq(v_i_2454_, v_stop_2455_);
if (v___x_2457_ == 0)
{
lean_object* v___x_2458_; lean_object* v___x_2459_; size_t v___x_2460_; size_t v___x_2461_; 
v___x_2458_ = lean_array_uget_borrowed(v_as_2453_, v_i_2454_);
v___x_2459_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1(v_a_2451_, v_liveVars_2452_, v_b_2456_, v___x_2458_);
v___x_2460_ = ((size_t)1ULL);
v___x_2461_ = lean_usize_add(v_i_2454_, v___x_2460_);
v_i_2454_ = v___x_2461_;
v_b_2456_ = v___x_2459_;
goto _start;
}
else
{
return v_b_2456_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2___boxed(lean_object* v_a_2463_, lean_object* v_liveVars_2464_, lean_object* v_as_2465_, lean_object* v_i_2466_, lean_object* v_stop_2467_, lean_object* v_b_2468_){
_start:
{
size_t v_i_boxed_2469_; size_t v_stop_boxed_2470_; lean_object* v_res_2471_; 
v_i_boxed_2469_ = lean_unbox_usize(v_i_2466_);
lean_dec(v_i_2466_);
v_stop_boxed_2470_ = lean_unbox_usize(v_stop_2467_);
lean_dec(v_stop_2467_);
v_res_2471_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(v_a_2463_, v_liveVars_2464_, v_as_2465_, v_i_boxed_2469_, v_stop_boxed_2470_, v_b_2468_);
lean_dec_ref(v_as_2465_);
lean_dec_ref(v_liveVars_2464_);
lean_dec_ref(v_a_2463_);
return v_res_2471_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3(lean_object* v_a_2472_, lean_object* v_liveVars_2473_, lean_object* v_x_2474_, lean_object* v_x_2475_){
_start:
{
if (!lean_is_scalar(v_x_2475_))
{
lean_object* v_head_2476_; lean_object* v_tail_2477_; lean_object* v_derivedValMap_2478_; lean_object* v_vars_2479_; lean_object* v_borrows_2480_; lean_object* v___x_2482_; uint8_t v_isShared_2483_; uint8_t v_isSharedCheck_2491_; 
v_head_2476_ = lean_ctor_get(v_x_2475_, 0);
lean_inc(v_head_2476_);
v_tail_2477_ = lean_ctor_get(v_x_2475_, 1);
lean_inc(v_tail_2477_);
lean_dec_ref_known(v_x_2475_, 2);
v_derivedValMap_2478_ = lean_ctor_get(v_a_2472_, 2);
v_vars_2479_ = lean_ctor_get(v_x_2474_, 0);
v_borrows_2480_ = lean_ctor_get(v_x_2474_, 1);
v_isSharedCheck_2491_ = !lean_is_exclusive(v_x_2474_);
if (v_isSharedCheck_2491_ == 0)
{
v___x_2482_ = v_x_2474_;
v_isShared_2483_ = v_isSharedCheck_2491_;
goto v_resetjp_2481_;
}
else
{
lean_inc(v_borrows_2480_);
lean_inc(v_vars_2479_);
lean_dec(v_x_2474_);
v___x_2482_ = lean_box(0);
v_isShared_2483_ = v_isSharedCheck_2491_;
goto v_resetjp_2481_;
}
v_resetjp_2481_:
{
lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2487_; 
v___x_2484_ = lean_box(0);
lean_inc(v_head_2476_);
v___x_2485_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2480_, v_head_2476_, v___x_2484_);
if (v_isShared_2483_ == 0)
{
lean_ctor_set(v___x_2482_, 1, v___x_2485_);
v___x_2487_ = v___x_2482_;
goto v_reusejp_2486_;
}
else
{
lean_object* v_reuseFailAlloc_2490_; 
v_reuseFailAlloc_2490_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2490_, 0, v_vars_2479_);
lean_ctor_set(v_reuseFailAlloc_2490_, 1, v___x_2485_);
v___x_2487_ = v_reuseFailAlloc_2490_;
goto v_reusejp_2486_;
}
v_reusejp_2486_:
{
lean_object* v___x_2488_; 
v___x_2488_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2473_, v_head_2476_, v_derivedValMap_2478_, v___x_2487_);
lean_dec(v_head_2476_);
v_x_2474_ = v___x_2488_;
v_x_2475_ = v_tail_2477_;
goto _start;
}
}
}
else
{
return v_x_2474_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3___boxed(lean_object* v_a_2492_, lean_object* v_liveVars_2493_, lean_object* v_x_2494_, lean_object* v_x_2495_){
_start:
{
lean_object* v_res_2496_; 
v_res_2496_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3(v_a_2492_, v_liveVars_2493_, v_x_2494_, v_x_2495_);
lean_dec_ref(v_liveVars_2493_);
lean_dec_ref(v_a_2492_);
return v_res_2496_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(lean_object* v_liveVars_2497_, lean_object* v_a_2498_){
_start:
{
lean_object* v___y_2501_; lean_object* v_unconditionalBorrows_2512_; lean_object* v___x_2513_; lean_object* v_vars_2514_; lean_object* v_buckets_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; uint8_t v___x_2518_; 
v_unconditionalBorrows_2512_ = lean_ctor_get(v_a_2498_, 1);
lean_inc(v_unconditionalBorrows_2512_);
lean_inc_ref(v_liveVars_2497_);
v___x_2513_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3(v_a_2498_, v_liveVars_2497_, v_liveVars_2497_, v_unconditionalBorrows_2512_);
v_vars_2514_ = lean_ctor_get(v_liveVars_2497_, 0);
v_buckets_2515_ = lean_ctor_get(v_vars_2514_, 1);
v___x_2516_ = lean_unsigned_to_nat(0u);
v___x_2517_ = lean_array_get_size(v_buckets_2515_);
v___x_2518_ = lean_nat_dec_lt(v___x_2516_, v___x_2517_);
if (v___x_2518_ == 0)
{
v___y_2501_ = v___x_2513_;
goto v___jp_2500_;
}
else
{
size_t v___x_2519_; size_t v___x_2520_; lean_object* v___x_2521_; 
v___x_2519_ = ((size_t)0ULL);
v___x_2520_ = lean_usize_of_nat(v___x_2517_);
v___x_2521_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(v_a_2498_, v_liveVars_2497_, v_buckets_2515_, v___x_2519_, v___x_2520_, v___x_2513_);
v___y_2501_ = v___x_2521_;
goto v___jp_2500_;
}
v___jp_2500_:
{
lean_object* v_borrows_2502_; lean_object* v_buckets_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; uint8_t v___x_2506_; 
v_borrows_2502_ = lean_ctor_get(v___y_2501_, 1);
v_buckets_2503_ = lean_ctor_get(v_borrows_2502_, 1);
v___x_2504_ = lean_unsigned_to_nat(0u);
v___x_2505_ = lean_array_get_size(v_buckets_2503_);
v___x_2506_ = lean_nat_dec_lt(v___x_2504_, v___x_2505_);
if (v___x_2506_ == 0)
{
uint8_t v_tag_2507_; 
lean_dec_ref(v_liveVars_2497_);
v_tag_2507_ = 0;
struct lean_results_1 _res = {v___y_2501_, v_tag_2507_};
return _res;
}
else
{
size_t v___x_2508_; size_t v___x_2509_; lean_object* v___x_2510_; uint8_t v_tag_2511_; 
lean_inc_ref(v_buckets_2503_);
v___x_2508_ = ((size_t)0ULL);
v___x_2509_ = lean_usize_of_nat(v___x_2505_);
v___x_2510_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(v_a_2498_, v_liveVars_2497_, v_buckets_2503_, v___x_2508_, v___x_2509_, v___y_2501_);
lean_dec_ref(v_buckets_2503_);
lean_dec_ref(v_liveVars_2497_);
v_tag_2511_ = 0;
struct lean_results_1 _res = {v___x_2510_, v_tag_2511_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg___boxed(lean_object* v_liveVars_2522_, lean_object* v_a_2523_, lean_object* v_a_2524_){
_start:
{
lean_object* v_res_2525_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v_liveVars_2522_, v_a_2523_);
v_res_2525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2525_, 0, _res.v0);
}
lean_dec_ref(v_a_2523_);
return v_res_2525_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows(lean_object* v_liveVars_2526_, lean_object* v_a_2527_, lean_object* v_a_2528_, lean_object* v_a_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_, lean_object* v_a_2532_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v_liveVars_2526_, v_a_2527_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___boxed(lean_object* v_liveVars_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_, lean_object* v_a_2539_, lean_object* v_a_2540_, lean_object* v_a_2541_, lean_object* v_a_2542_, lean_object* v_a_2543_){
_start:
{
lean_object* v_res_2544_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows(v_liveVars_2536_, v_a_2537_, v_a_2538_, v_a_2539_, v_a_2540_, v_a_2541_, v_a_2542_);
v_res_2544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2544_, 0, _res.v0);
}
lean_dec(v_a_2542_);
lean_dec_ref(v_a_2541_);
lean_dec(v_a_2540_);
lean_dec_ref(v_a_2539_);
lean_dec(v_a_2538_);
lean_dec_ref(v_a_2537_);
return v_res_2544_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg(lean_object* v_a_2545_, lean_object* v_a_2546_){
_start:
{
lean_object* v___x_2548_; lean_object* v___y_2549_; uint8_t v___y_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; uint8_t v_tag_2554_; 
v___x_2548_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_2548_, v_a_2545_);
v___y_2549_ = _res.v0;
v___y_2550_ = _res.v1;
}
v___x_2551_ = lean_st_ref_take(v_a_2546_);
lean_dec(v___x_2551_);
v___x_2552_ = lean_box(0);
v___x_2553_ = lean_st_ref_put(v_a_2546_, v___y_2549_);
v_tag_2554_ = 0;
struct lean_results_1 _res = {v___x_2552_, v_tag_2554_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg___boxed(lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_){
_start:
{
lean_object* v_res_2558_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg(v_a_2555_, v_a_2556_);
v_res_2558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2558_, 0, _res.v0);
}
lean_dec(v_a_2556_);
lean_dec_ref(v_a_2555_);
return v_res_2558_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars(lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_, lean_object* v_a_2563_, lean_object* v_a_2564_){
_start:
{
lean_object* v___x_2566_; lean_object* v___y_2567_; uint8_t v___y_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; uint8_t v_tag_2572_; 
v___x_2566_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_2566_, v_a_2559_);
v___y_2567_ = _res.v0;
v___y_2568_ = _res.v1;
}
v___x_2569_ = lean_st_ref_take(v_a_2560_);
lean_dec(v___x_2569_);
v___x_2570_ = lean_box(0);
v___x_2571_ = lean_st_ref_put(v_a_2560_, v___y_2567_);
v_tag_2572_ = 0;
struct lean_results_1 _res = {v___x_2570_, v_tag_2572_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___boxed(lean_object* v_a_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_, lean_object* v_a_2576_, lean_object* v_a_2577_, lean_object* v_a_2578_, lean_object* v_a_2579_){
_start:
{
lean_object* v_res_2580_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars(v_a_2573_, v_a_2574_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
v_res_2580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2580_, 0, _res.v0);
}
lean_dec(v_a_2578_);
lean_dec_ref(v_a_2577_);
lean_dec(v_a_2576_);
lean_dec_ref(v_a_2575_);
lean_dec(v_a_2574_);
lean_dec_ref(v_a_2573_);
return v_res_2580_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg(lean_object* v_fvarId_2581_, lean_object* v_k_2582_, lean_object* v_n_2583_, lean_object* v_a_2584_){
_start:
{
lean_object* v___x_2586_; uint8_t v___x_2587_; 
v___x_2586_ = lean_unsigned_to_nat(0u);
v___x_2587_ = lean_nat_dec_eq(v_n_2583_, v___x_2586_);
if (v___x_2587_ == 0)
{
lean_object* v_varMap_2588_; lean_object* v___f_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; uint8_t v_isDefiniteRef_2592_; uint8_t v_persistent_2593_; uint8_t v___y_2595_; 
v_varMap_2588_ = lean_ctor_get(v_a_2584_, 3);
v___f_2589_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_2590_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_fvarId_2581_);
lean_inc(v_varMap_2588_);
v___x_2591_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_2589_, v___x_2590_, v_varMap_2588_, v_fvarId_2581_);
v_isDefiniteRef_2592_ = lean_ctor_get_uint8(v___x_2591_, sizeof(void*)*2 + 1);
v_persistent_2593_ = lean_ctor_get_uint8(v___x_2591_, sizeof(void*)*2 + 2);
lean_dec(v___x_2591_);
if (v_isDefiniteRef_2592_ == 0)
{
uint8_t v___x_2598_; 
v___x_2598_ = 1;
v___y_2595_ = v___x_2598_;
goto v___jp_2594_;
}
else
{
v___y_2595_ = v___x_2587_;
goto v___jp_2594_;
}
v___jp_2594_:
{
lean_object* v___x_2596_; uint8_t v_tag_2597_; 
v___x_2596_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_2596_, 0, v_fvarId_2581_);
lean_ctor_set(v___x_2596_, 1, v_n_2583_);
lean_ctor_set(v___x_2596_, 2, v_k_2582_);
lean_ctor_set_uint8(v___x_2596_, sizeof(void*)*3, v___y_2595_);
lean_ctor_set_uint8(v___x_2596_, sizeof(void*)*3 + 1, v_persistent_2593_);
v_tag_2597_ = 0;
struct lean_results_1 _res = {v___x_2596_, v_tag_2597_};
return _res;
}
}
else
{
uint8_t v_tag_2599_; 
lean_dec(v_n_2583_);
lean_dec(v_fvarId_2581_);
v_tag_2599_ = 0;
struct lean_results_1 _res = {v_k_2582_, v_tag_2599_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg___boxed(lean_object* v_fvarId_2600_, lean_object* v_k_2601_, lean_object* v_n_2602_, lean_object* v_a_2603_, lean_object* v_a_2604_){
_start:
{
lean_object* v_res_2605_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg(v_fvarId_2600_, v_k_2601_, v_n_2602_, v_a_2603_);
v_res_2605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2605_, 0, _res.v0);
}
lean_dec_ref(v_a_2603_);
return v_res_2605_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc(lean_object* v_fvarId_2606_, lean_object* v_k_2607_, lean_object* v_n_2608_, lean_object* v_a_2609_, lean_object* v_a_2610_, lean_object* v_a_2611_, lean_object* v_a_2612_, lean_object* v_a_2613_, lean_object* v_a_2614_){
_start:
{
lean_object* v___x_2616_; uint8_t v___x_2617_; 
v___x_2616_ = lean_unsigned_to_nat(0u);
v___x_2617_ = lean_nat_dec_eq(v_n_2608_, v___x_2616_);
if (v___x_2617_ == 0)
{
lean_object* v_varMap_2618_; lean_object* v___f_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; uint8_t v_isDefiniteRef_2622_; uint8_t v_persistent_2623_; uint8_t v___y_2625_; 
v_varMap_2618_ = lean_ctor_get(v_a_2609_, 3);
v___f_2619_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_2620_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_fvarId_2606_);
lean_inc(v_varMap_2618_);
v___x_2621_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_2619_, v___x_2620_, v_varMap_2618_, v_fvarId_2606_);
v_isDefiniteRef_2622_ = lean_ctor_get_uint8(v___x_2621_, sizeof(void*)*2 + 1);
v_persistent_2623_ = lean_ctor_get_uint8(v___x_2621_, sizeof(void*)*2 + 2);
lean_dec(v___x_2621_);
if (v_isDefiniteRef_2622_ == 0)
{
uint8_t v___x_2628_; 
v___x_2628_ = 1;
v___y_2625_ = v___x_2628_;
goto v___jp_2624_;
}
else
{
v___y_2625_ = v___x_2617_;
goto v___jp_2624_;
}
v___jp_2624_:
{
lean_object* v___x_2626_; uint8_t v_tag_2627_; 
v___x_2626_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_2626_, 0, v_fvarId_2606_);
lean_ctor_set(v___x_2626_, 1, v_n_2608_);
lean_ctor_set(v___x_2626_, 2, v_k_2607_);
lean_ctor_set_uint8(v___x_2626_, sizeof(void*)*3, v___y_2625_);
lean_ctor_set_uint8(v___x_2626_, sizeof(void*)*3 + 1, v_persistent_2623_);
v_tag_2627_ = 0;
struct lean_results_1 _res = {v___x_2626_, v_tag_2627_};
return _res;
}
}
else
{
uint8_t v_tag_2629_; 
lean_dec(v_n_2608_);
lean_dec(v_fvarId_2606_);
v_tag_2629_ = 0;
struct lean_results_1 _res = {v_k_2607_, v_tag_2629_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___boxed(lean_object* v_fvarId_2630_, lean_object* v_k_2631_, lean_object* v_n_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_, lean_object* v_a_2638_, lean_object* v_a_2639_){
_start:
{
lean_object* v_res_2640_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc(v_fvarId_2630_, v_k_2631_, v_n_2632_, v_a_2633_, v_a_2634_, v_a_2635_, v_a_2636_, v_a_2637_, v_a_2638_);
v_res_2640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2640_, 0, _res.v0);
}
lean_dec(v_a_2638_);
lean_dec_ref(v_a_2637_);
lean_dec(v_a_2636_);
lean_dec_ref(v_a_2635_);
lean_dec(v_a_2634_);
lean_dec_ref(v_a_2633_);
return v_res_2640_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0_spec__0(lean_object* v_msg_2641_){
_start:
{
lean_object* v___x_2642_; lean_object* v___x_2643_; 
v___x_2642_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
v___x_2643_ = lean_panic_fn_borrowed(v___x_2642_, v_msg_2641_);
return v___x_2643_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(lean_object* v_t_2644_, lean_object* v_k_2645_){
_start:
{
if (!lean_is_scalar(v_t_2644_))
{
lean_object* v_k_2646_; lean_object* v_v_2647_; lean_object* v_l_2648_; lean_object* v_r_2649_; uint8_t v___x_2650_; 
v_k_2646_ = lean_ctor_get(v_t_2644_, 1);
v_v_2647_ = lean_ctor_get(v_t_2644_, 2);
v_l_2648_ = lean_ctor_get(v_t_2644_, 3);
v_r_2649_ = lean_ctor_get(v_t_2644_, 4);
v___x_2650_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2645_, v_k_2646_);
switch(v___x_2650_)
{
case 0:
{
v_t_2644_ = v_l_2648_;
goto _start;
}
case 1:
{
lean_inc(v_v_2647_);
return v_v_2647_;
}
case 2:
{
v_t_2644_ = v_r_2649_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2653_; lean_object* v___x_2654_; 
v___x_2653_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3);
v___x_2654_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0_spec__0(v___x_2653_);
return v___x_2654_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0___boxed(lean_object* v_t_2655_, lean_object* v_k_2656_){
_start:
{
lean_object* v_res_2657_; 
v_res_2657_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_t_2655_, v_k_2656_);
lean_dec(v_k_2656_);
lean_dec(v_t_2655_);
return v_res_2657_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(lean_object* v_fvarId_2658_, lean_object* v_k_2659_, lean_object* v_a_2660_){
_start:
{
lean_object* v_varMap_2662_; lean_object* v___x_2663_; lean_object* v_ctorInfo_2664_; 
v_varMap_2662_ = lean_ctor_get(v_a_2660_, 3);
v___x_2663_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_2662_, v_fvarId_2658_);
v_ctorInfo_2664_ = lean_ctor_get(v___x_2663_, 1);
lean_inc(v_ctorInfo_2664_);
if (!lean_is_scalar(v_ctorInfo_2664_))
{
uint8_t v_persistent_2675_; lean_object* v_val_2676_; lean_object* v___x_2678_; uint8_t v_isShared_2679_; uint8_t v_isSharedCheck_2690_; 
v_persistent_2675_ = lean_ctor_get_uint8(v___x_2663_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_2663_);
v_val_2676_ = lean_ctor_get(v_ctorInfo_2664_, 0);
v_isSharedCheck_2690_ = !lean_is_exclusive(v_ctorInfo_2664_);
if (v_isSharedCheck_2690_ == 0)
{
v___x_2678_ = v_ctorInfo_2664_;
v_isShared_2679_ = v_isSharedCheck_2690_;
goto v_resetjp_2677_;
}
else
{
lean_inc(v_val_2676_);
lean_dec(v_ctorInfo_2664_);
v___x_2678_ = lean_box(0);
v_isShared_2679_ = v_isSharedCheck_2690_;
goto v_resetjp_2677_;
}
v_resetjp_2677_:
{
uint8_t v___x_2680_; 
v___x_2680_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_val_2676_);
if (v___x_2680_ == 0)
{
uint8_t v_tag_2681_; 
lean_del_object(v___x_2678_);
lean_dec(v_val_2676_);
lean_dec(v_fvarId_2658_);
v_tag_2681_ = 0;
struct lean_results_1 _res = {v_k_2659_, v_tag_2681_};
return _res;
}
else
{
lean_object* v_size_2682_; lean_object* v___x_2683_; uint8_t v___x_2684_; lean_object* v___x_2686_; 
v_size_2682_ = lean_ctor_get(v_val_2676_, 2);
lean_inc(v_size_2682_);
lean_dec(v_val_2676_);
v___x_2683_ = lean_unsigned_to_nat(1u);
v___x_2684_ = 0;
if (v_isShared_2679_ == 0)
{
lean_ctor_set(v___x_2678_, 0, v_size_2682_);
v___x_2686_ = v___x_2678_;
goto v_reusejp_2685_;
}
else
{
lean_object* v_reuseFailAlloc_2689_; 
v_reuseFailAlloc_2689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2689_, 0, v_size_2682_);
v___x_2686_ = v_reuseFailAlloc_2689_;
goto v_reusejp_2685_;
}
v_reusejp_2685_:
{
lean_object* v___x_2687_; uint8_t v_tag_2688_; 
v___x_2687_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_2687_, 0, v_fvarId_2658_);
lean_ctor_set(v___x_2687_, 1, v___x_2683_);
lean_ctor_set(v___x_2687_, 2, v___x_2686_);
lean_ctor_set(v___x_2687_, 3, v_k_2659_);
lean_ctor_set_uint8(v___x_2687_, sizeof(void*)*4, v___x_2684_);
lean_ctor_set_uint8(v___x_2687_, sizeof(void*)*4 + 1, v_persistent_2675_);
v_tag_2688_ = 0;
struct lean_results_1 _res = {v___x_2687_, v_tag_2688_};
return _res;
}
}
}
}
else
{
uint8_t v_isDefiniteRef_2665_; uint8_t v_persistent_2666_; lean_object* v___x_2667_; uint8_t v___y_2669_; 
v_isDefiniteRef_2665_ = lean_ctor_get_uint8(v___x_2663_, sizeof(void*)*2 + 1);
v_persistent_2666_ = lean_ctor_get_uint8(v___x_2663_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_2663_);
v___x_2667_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_2665_ == 0)
{
uint8_t v___x_2673_; 
v___x_2673_ = 1;
v___y_2669_ = v___x_2673_;
goto v___jp_2668_;
}
else
{
uint8_t v___x_2674_; 
v___x_2674_ = 0;
v___y_2669_ = v___x_2674_;
goto v___jp_2668_;
}
v___jp_2668_:
{
lean_object* v___x_2670_; lean_object* v___x_2671_; uint8_t v_tag_2672_; 
v___x_2670_ = lean_box(0);
v___x_2671_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_2671_, 0, v_fvarId_2658_);
lean_ctor_set(v___x_2671_, 1, v___x_2667_);
lean_ctor_set(v___x_2671_, 2, v___x_2670_);
lean_ctor_set(v___x_2671_, 3, v_k_2659_);
lean_ctor_set_uint8(v___x_2671_, sizeof(void*)*4, v___y_2669_);
lean_ctor_set_uint8(v___x_2671_, sizeof(void*)*4 + 1, v_persistent_2666_);
v_tag_2672_ = 0;
struct lean_results_1 _res = {v___x_2671_, v_tag_2672_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg___boxed(lean_object* v_fvarId_2691_, lean_object* v_k_2692_, lean_object* v_a_2693_, lean_object* v_a_2694_){
_start:
{
lean_object* v_res_2695_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_2691_, v_k_2692_, v_a_2693_);
v_res_2695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2695_, 0, _res.v0);
}
lean_dec_ref(v_a_2693_);
return v_res_2695_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec(lean_object* v_fvarId_2696_, lean_object* v_k_2697_, lean_object* v_a_2698_, lean_object* v_a_2699_, lean_object* v_a_2700_, lean_object* v_a_2701_, lean_object* v_a_2702_, lean_object* v_a_2703_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_2696_, v_k_2697_, v_a_2698_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___boxed(lean_object* v_fvarId_2707_, lean_object* v_k_2708_, lean_object* v_a_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_, lean_object* v_a_2712_, lean_object* v_a_2713_, lean_object* v_a_2714_, lean_object* v_a_2715_){
_start:
{
lean_object* v_res_2716_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec(v_fvarId_2707_, v_k_2708_, v_a_2709_, v_a_2710_, v_a_2711_, v_a_2712_, v_a_2713_, v_a_2714_);
v_res_2716_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2716_, 0, _res.v0);
}
lean_dec(v_a_2714_);
lean_dec_ref(v_a_2713_);
lean_dec(v_a_2712_);
lean_dec_ref(v_a_2711_);
lean_dec(v_a_2710_);
lean_dec_ref(v_a_2709_);
return v_res_2716_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(lean_object* v_x_2717_, lean_object* v_x_2718_){
_start:
{
lean_object* v_snd_2719_; lean_object* v_snd_2720_; uint8_t v___x_2721_; 
v_snd_2719_ = lean_ctor_get(v_x_2717_, 1);
v_snd_2720_ = lean_ctor_get(v_x_2718_, 1);
v___x_2721_ = lean_nat_dec_lt(v_snd_2719_, v_snd_2720_);
return v___x_2721_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0___boxed(lean_object* v_x_2722_, lean_object* v_x_2723_){
_start:
{
uint8_t v_res_2724_; lean_object* v_r_2725_; 
v_res_2724_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(v_x_2722_, v_x_2723_);
lean_dec_ref(v_x_2723_);
lean_dec_ref(v_x_2722_);
v_r_2725_ = lean_box(v_res_2724_);
return v_r_2725_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(lean_object* v_as_2726_, size_t v_lo_2727_, size_t v_hi_2728_, size_t v_i_2729_, size_t v_k_2730_){
_start:
{
uint8_t v___x_2731_; 
v___x_2731_ = lean_usize_dec_lt(v_k_2730_, v_hi_2728_);
if (v___x_2731_ == 0)
{
uint8_t v___x_2732_; 
v___x_2732_ = lean_usize_dec_eq(v_lo_2727_, v_hi_2728_);
if (v___x_2732_ == 0)
{
lean_object* v_as_2733_; uint8_t v___x_2734_; 
v_as_2733_ = lean_array_uswap(v_as_2726_, v_i_2729_, v_hi_2728_);
v___x_2734_ = lean_usize_dec_le(v_hi_2728_, v_i_2729_);
if (v___x_2734_ == 0)
{
lean_object* v___x_2735_; size_t v___x_2736_; size_t v___x_2737_; 
v___x_2735_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_as_2733_, v_lo_2727_, v_i_2729_, v_lo_2727_, v_lo_2727_);
v___x_2736_ = ((size_t)1ULL);
v___x_2737_ = lean_usize_add(v_i_2729_, v___x_2736_);
v_as_2726_ = v___x_2735_;
v_lo_2727_ = v___x_2737_;
v_i_2729_ = v___x_2737_;
v_k_2730_ = v___x_2737_;
goto _start;
}
else
{
return v_as_2733_;
}
}
else
{
return v_as_2726_;
}
}
else
{
lean_object* v___y_2740_; uint8_t v___x_2752_; 
v___x_2752_ = lean_usize_dec_eq(v_k_2730_, v_lo_2727_);
if (v___x_2752_ == 0)
{
v___y_2740_ = v_as_2726_;
goto v___jp_2739_;
}
else
{
size_t v___x_2753_; size_t v___x_2754_; size_t v___x_2755_; size_t v_mid_2756_; lean_object* v___y_2758_; lean_object* v___y_2764_; lean_object* v___x_2769_; lean_object* v___x_2770_; uint8_t v___x_2771_; 
v___x_2753_ = lean_usize_sub(v_hi_2728_, v_lo_2727_);
v___x_2754_ = ((size_t)1ULL);
v___x_2755_ = lean_usize_shift_right(v___x_2753_, v___x_2754_);
v_mid_2756_ = lean_usize_add(v_lo_2727_, v___x_2755_);
v___x_2769_ = lean_array_uget_borrowed(v_as_2726_, v_mid_2756_);
v___x_2770_ = lean_array_uget_borrowed(v_as_2726_, v_lo_2727_);
v___x_2771_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(v___x_2769_, v___x_2770_);
if (v___x_2771_ == 0)
{
v___y_2764_ = v_as_2726_;
goto v___jp_2763_;
}
else
{
lean_object* v___x_2772_; 
v___x_2772_ = lean_array_uswap(v_as_2726_, v_lo_2727_, v_mid_2756_);
v___y_2764_ = v___x_2772_;
goto v___jp_2763_;
}
v___jp_2757_:
{
lean_object* v___x_2759_; lean_object* v___x_2760_; uint8_t v___x_2761_; 
v___x_2759_ = lean_array_uget_borrowed(v___y_2758_, v_mid_2756_);
v___x_2760_ = lean_array_uget_borrowed(v___y_2758_, v_hi_2728_);
v___x_2761_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(v___x_2759_, v___x_2760_);
if (v___x_2761_ == 0)
{
v___y_2740_ = v___y_2758_;
goto v___jp_2739_;
}
else
{
lean_object* v___x_2762_; 
v___x_2762_ = lean_array_uswap(v___y_2758_, v_mid_2756_, v_hi_2728_);
v___y_2740_ = v___x_2762_;
goto v___jp_2739_;
}
}
v___jp_2763_:
{
lean_object* v___x_2765_; lean_object* v___x_2766_; uint8_t v___x_2767_; 
v___x_2765_ = lean_array_uget_borrowed(v___y_2764_, v_hi_2728_);
v___x_2766_ = lean_array_uget_borrowed(v___y_2764_, v_lo_2727_);
v___x_2767_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(v___x_2765_, v___x_2766_);
if (v___x_2767_ == 0)
{
v___y_2758_ = v___y_2764_;
goto v___jp_2757_;
}
else
{
lean_object* v___x_2768_; 
v___x_2768_ = lean_array_uswap(v___y_2764_, v_lo_2727_, v_hi_2728_);
v___y_2758_ = v___x_2768_;
goto v___jp_2757_;
}
}
}
v___jp_2739_:
{
lean_object* v___x_2741_; lean_object* v___x_2742_; uint8_t v___x_2743_; 
v___x_2741_ = lean_array_uget_borrowed(v___y_2740_, v_k_2730_);
v___x_2742_ = lean_array_uget_borrowed(v___y_2740_, v_hi_2728_);
v___x_2743_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(v___x_2741_, v___x_2742_);
if (v___x_2743_ == 0)
{
size_t v___x_2744_; size_t v___x_2745_; 
v___x_2744_ = ((size_t)1ULL);
v___x_2745_ = lean_usize_add(v_k_2730_, v___x_2744_);
v_as_2726_ = v___y_2740_;
v_k_2730_ = v___x_2745_;
goto _start;
}
else
{
lean_object* v___x_2747_; size_t v___x_2748_; size_t v___x_2749_; size_t v___x_2750_; 
v___x_2747_ = lean_array_uswap(v___y_2740_, v_i_2729_, v_k_2730_);
v___x_2748_ = ((size_t)1ULL);
v___x_2749_ = lean_usize_add(v_i_2729_, v___x_2748_);
v___x_2750_ = lean_usize_add(v_k_2730_, v___x_2748_);
v_as_2726_ = v___x_2747_;
v_i_2729_ = v___x_2749_;
v_k_2730_ = v___x_2750_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___boxed(lean_object* v_as_2773_, lean_object* v_lo_2774_, lean_object* v_hi_2775_, lean_object* v_i_2776_, lean_object* v_k_2777_){
_start:
{
size_t v_lo_boxed_2778_; size_t v_hi_boxed_2779_; size_t v_i_boxed_2780_; size_t v_k_boxed_2781_; lean_object* v_res_2782_; 
v_lo_boxed_2778_ = lean_unbox_usize(v_lo_2774_);
lean_dec(v_lo_2774_);
v_hi_boxed_2779_ = lean_unbox_usize(v_hi_2775_);
lean_dec(v_hi_2775_);
v_i_boxed_2780_ = lean_unbox_usize(v_i_2776_);
lean_dec(v_i_2776_);
v_k_boxed_2781_ = lean_unbox_usize(v_k_2777_);
lean_dec(v_k_2777_);
v_res_2782_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_as_2773_, v_lo_boxed_2778_, v_hi_boxed_2779_, v_i_boxed_2780_, v_k_boxed_2781_);
return v_res_2782_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(lean_object* v_altLiveVars_2783_, lean_object* v_a_2784_, lean_object* v_a_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_){
_start:
{
if (!lean_is_scalar(v_a_2784_))
{
lean_object* v_key_2791_; lean_object* v_tail_2792_; lean_object* v_fst_2793_; lean_object* v_snd_2794_; lean_object* v___x_2796_; uint8_t v_isShared_2797_; uint8_t v_isSharedCheck_2849_; 
v_key_2791_ = lean_ctor_get(v_a_2784_, 0);
v_tail_2792_ = lean_ctor_get(v_a_2784_, 2);
v_fst_2793_ = lean_ctor_get(v_a_2785_, 0);
v_snd_2794_ = lean_ctor_get(v_a_2785_, 1);
v_isSharedCheck_2849_ = !lean_is_exclusive(v_a_2785_);
if (v_isSharedCheck_2849_ == 0)
{
v___x_2796_ = v_a_2785_;
v_isShared_2797_ = v_isSharedCheck_2849_;
goto v_resetjp_2795_;
}
else
{
lean_inc(v_snd_2794_);
lean_inc(v_fst_2793_);
lean_dec(v_a_2785_);
v___x_2796_ = lean_box(0);
v_isShared_2797_ = v_isSharedCheck_2849_;
goto v_resetjp_2795_;
}
v_resetjp_2795_:
{
lean_object* v_varMap_2798_; lean_object* v_vars_2799_; lean_object* v_borrows_2800_; lean_object* v___x_2801_; uint8_t v___x_2802_; 
v_varMap_2798_ = lean_ctor_get(v___y_2786_, 3);
v_vars_2799_ = lean_ctor_get(v_altLiveVars_2783_, 0);
v_borrows_2800_ = lean_ctor_get(v_altLiveVars_2783_, 1);
v___x_2801_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_2798_, v_key_2791_);
v___x_2802_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2799_, v_key_2791_);
if (v___x_2802_ == 0)
{
lean_object* v___x_2803_; uint8_t v_isPossibleRef_2810_; 
v___x_2803_ = lean_st_ref_get(v___y_2787_);
v_isPossibleRef_2810_ = lean_ctor_get_uint8(v___x_2801_, sizeof(void*)*2);
if (v_isPossibleRef_2810_ == 0)
{
lean_dec(v___x_2803_);
lean_dec_ref(v___x_2801_);
goto v___jp_2804_;
}
else
{
lean_object* v_idx_2811_; lean_object* v_borrows_2812_; lean_object* v___x_2814_; uint8_t v_isShared_2815_; uint8_t v_isSharedCheck_2824_; 
v_idx_2811_ = lean_ctor_get(v___x_2801_, 0);
lean_inc(v_idx_2811_);
lean_dec_ref(v___x_2801_);
v_borrows_2812_ = lean_ctor_get(v___x_2803_, 1);
v_isSharedCheck_2824_ = !lean_is_exclusive(v___x_2803_);
if (v_isSharedCheck_2824_ == 0)
{
lean_object* v_unused_2825_; 
v_unused_2825_ = lean_ctor_get(v___x_2803_, 0);
lean_dec(v_unused_2825_);
v___x_2814_ = v___x_2803_;
v_isShared_2815_ = v_isSharedCheck_2824_;
goto v_resetjp_2813_;
}
else
{
lean_inc(v_borrows_2812_);
lean_dec(v___x_2803_);
v___x_2814_ = lean_box(0);
v_isShared_2815_ = v_isSharedCheck_2824_;
goto v_resetjp_2813_;
}
v_resetjp_2813_:
{
uint8_t v___x_2816_; 
v___x_2816_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_2812_, v_key_2791_);
lean_dec_ref(v_borrows_2812_);
if (v___x_2816_ == 0)
{
lean_object* v___x_2818_; 
lean_del_object(v___x_2796_);
lean_inc(v_key_2791_);
if (v_isShared_2815_ == 0)
{
lean_ctor_set(v___x_2814_, 1, v_idx_2811_);
lean_ctor_set(v___x_2814_, 0, v_key_2791_);
v___x_2818_ = v___x_2814_;
goto v_reusejp_2817_;
}
else
{
lean_object* v_reuseFailAlloc_2823_; 
v_reuseFailAlloc_2823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2823_, 0, v_key_2791_);
lean_ctor_set(v_reuseFailAlloc_2823_, 1, v_idx_2811_);
v___x_2818_ = v_reuseFailAlloc_2823_;
goto v_reusejp_2817_;
}
v_reusejp_2817_:
{
lean_object* v___x_2819_; lean_object* v___x_2820_; 
v___x_2819_ = lean_array_push(v_snd_2794_, v___x_2818_);
v___x_2820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2820_, 0, v_fst_2793_);
lean_ctor_set(v___x_2820_, 1, v___x_2819_);
v_a_2784_ = v_tail_2792_;
v_a_2785_ = v___x_2820_;
goto _start;
}
}
else
{
lean_del_object(v___x_2814_);
lean_dec(v_idx_2811_);
goto v___jp_2804_;
}
}
}
v___jp_2804_:
{
lean_object* v___x_2806_; 
if (v_isShared_2797_ == 0)
{
v___x_2806_ = v___x_2796_;
goto v_reusejp_2805_;
}
else
{
lean_object* v_reuseFailAlloc_2809_; 
v_reuseFailAlloc_2809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2809_, 0, v_fst_2793_);
lean_ctor_set(v_reuseFailAlloc_2809_, 1, v_snd_2794_);
v___x_2806_ = v_reuseFailAlloc_2809_;
goto v_reusejp_2805_;
}
v_reusejp_2805_:
{
v_a_2784_ = v_tail_2792_;
v_a_2785_ = v___x_2806_;
goto _start;
}
}
}
else
{
lean_object* v___x_2826_; lean_object* v_borrows_2833_; lean_object* v___x_2835_; uint8_t v_isShared_2836_; uint8_t v_isSharedCheck_2847_; 
v___x_2826_ = lean_st_ref_get(v___y_2787_);
v_borrows_2833_ = lean_ctor_get(v___x_2826_, 1);
v_isSharedCheck_2847_ = !lean_is_exclusive(v___x_2826_);
if (v_isSharedCheck_2847_ == 0)
{
lean_object* v_unused_2848_; 
v_unused_2848_ = lean_ctor_get(v___x_2826_, 0);
lean_dec(v_unused_2848_);
v___x_2835_ = v___x_2826_;
v_isShared_2836_ = v_isSharedCheck_2847_;
goto v_resetjp_2834_;
}
else
{
lean_inc(v_borrows_2833_);
lean_dec(v___x_2826_);
v___x_2835_ = lean_box(0);
v_isShared_2836_ = v_isSharedCheck_2847_;
goto v_resetjp_2834_;
}
v___jp_2827_:
{
lean_object* v___x_2829_; 
if (v_isShared_2797_ == 0)
{
v___x_2829_ = v___x_2796_;
goto v_reusejp_2828_;
}
else
{
lean_object* v_reuseFailAlloc_2832_; 
v_reuseFailAlloc_2832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2832_, 0, v_fst_2793_);
lean_ctor_set(v_reuseFailAlloc_2832_, 1, v_snd_2794_);
v___x_2829_ = v_reuseFailAlloc_2832_;
goto v_reusejp_2828_;
}
v_reusejp_2828_:
{
v_a_2784_ = v_tail_2792_;
v_a_2785_ = v___x_2829_;
goto _start;
}
}
v_resetjp_2834_:
{
uint8_t v___x_2837_; 
v___x_2837_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_2833_, v_key_2791_);
lean_dec_ref(v_borrows_2833_);
if (v___x_2837_ == 0)
{
lean_del_object(v___x_2835_);
lean_dec_ref(v___x_2801_);
goto v___jp_2827_;
}
else
{
uint8_t v___x_2838_; 
v___x_2838_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_2800_, v_key_2791_);
if (v___x_2838_ == 0)
{
lean_object* v_idx_2839_; lean_object* v___x_2841_; 
lean_del_object(v___x_2796_);
v_idx_2839_ = lean_ctor_get(v___x_2801_, 0);
lean_inc(v_idx_2839_);
lean_dec_ref(v___x_2801_);
lean_inc(v_key_2791_);
if (v_isShared_2836_ == 0)
{
lean_ctor_set(v___x_2835_, 1, v_idx_2839_);
lean_ctor_set(v___x_2835_, 0, v_key_2791_);
v___x_2841_ = v___x_2835_;
goto v_reusejp_2840_;
}
else
{
lean_object* v_reuseFailAlloc_2846_; 
v_reuseFailAlloc_2846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2846_, 0, v_key_2791_);
lean_ctor_set(v_reuseFailAlloc_2846_, 1, v_idx_2839_);
v___x_2841_ = v_reuseFailAlloc_2846_;
goto v_reusejp_2840_;
}
v_reusejp_2840_:
{
lean_object* v___x_2842_; lean_object* v___x_2843_; 
v___x_2842_ = lean_array_push(v_fst_2793_, v___x_2841_);
v___x_2843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2843_, 0, v___x_2842_);
lean_ctor_set(v___x_2843_, 1, v_snd_2794_);
v_a_2784_ = v_tail_2792_;
v_a_2785_ = v___x_2843_;
goto _start;
}
}
else
{
lean_del_object(v___x_2835_);
lean_dec_ref(v___x_2801_);
goto v___jp_2827_;
}
}
}
}
}
}
else
{
lean_object* v___x_2789_; uint8_t v_tag_2790_; 
v___x_2789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2789_, 0, v_a_2785_);
v_tag_2790_ = 0;
struct lean_results_1 _res = {v___x_2789_, v_tag_2790_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg___boxed(lean_object* v_altLiveVars_2850_, lean_object* v_a_2851_, lean_object* v_a_2852_, lean_object* v___y_2853_, lean_object* v___y_2854_, lean_object* v___y_2855_){
_start:
{
lean_object* v_res_2856_; 
{
struct lean_results_1 _res = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(v_altLiveVars_2850_, v_a_2851_, v_a_2852_, v___y_2853_, v___y_2854_);
v_res_2856_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2856_, 0, _res.v0);
}
lean_dec(v___y_2854_);
lean_dec_ref(v___y_2853_);
lean_dec(v_a_2851_);
lean_dec_ref(v_altLiveVars_2850_);
return v_res_2856_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(lean_object* v_altLiveVars_2857_, lean_object* v_as_2858_, size_t v_sz_2859_, size_t v_i_2860_, lean_object* v_b_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_, lean_object* v___y_2867_){
_start:
{
uint8_t v___x_2869_; 
v___x_2869_ = lean_usize_dec_lt(v_i_2860_, v_sz_2859_);
if (v___x_2869_ == 0)
{
uint8_t v_tag_2870_; 
v_tag_2870_ = 0;
struct lean_results_1 _res = {v_b_2861_, v_tag_2870_};
return _res;
}
else
{
lean_object* v_a_2871_; lean_object* v___y_2872_; uint8_t v___y_2873_; 
v_a_2871_ = lean_array_uget_borrowed(v_as_2858_, v_i_2860_);
{
struct lean_results_1 _res = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(v_altLiveVars_2857_, v_a_2871_, v_b_2861_, v___y_2862_, v___y_2863_);
v___y_2872_ = _res.v0;
v___y_2873_ = _res.v1;
}
if (v___y_2873_ == 0)
{
if (lean_obj_tag(v___y_2872_) == 0)
{
lean_object* v_a_2874_; uint8_t v_tag_2875_; 
v_a_2874_ = lean_ctor_get(v___y_2872_, 0);
lean_inc(v_a_2874_);
lean_dec_ref_known(v___y_2872_, 1);
v_tag_2875_ = 0;
struct lean_results_1 _res = {v_a_2874_, v_tag_2875_};
return _res;
}
else
{
lean_object* v_a_2876_; size_t v___x_2877_; size_t v___x_2878_; 
v_a_2876_ = lean_ctor_get(v___y_2872_, 0);
lean_inc(v_a_2876_);
lean_dec_ref_known(v___y_2872_, 1);
v___x_2877_ = ((size_t)1ULL);
v___x_2878_ = lean_usize_add(v_i_2860_, v___x_2877_);
v_i_2860_ = v___x_2878_;
v_b_2861_ = v_a_2876_;
goto _start;
}
}
else
{
uint8_t v_tag_2881_; 
v_tag_2881_ = 1;
struct lean_results_1 _res = {v___y_2872_, v_tag_2881_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1___boxed(lean_object* v_altLiveVars_2882_, lean_object* v_as_2883_, lean_object* v_sz_2884_, lean_object* v_i_2885_, lean_object* v_b_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_){
_start:
{
size_t v_sz_boxed_2894_; size_t v_i_boxed_2895_; lean_object* v_res_2896_; 
v_sz_boxed_2894_ = lean_unbox_usize(v_sz_2884_);
lean_dec(v_sz_2884_);
v_i_boxed_2895_ = lean_unbox_usize(v_i_2885_);
lean_dec(v_i_2885_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(v_altLiveVars_2882_, v_as_2883_, v_sz_boxed_2894_, v_i_boxed_2895_, v_b_2886_, v___y_2887_, v___y_2888_, v___y_2889_, v___y_2890_, v___y_2891_, v___y_2892_);
v_res_2896_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2896_, 0, _res.v0);
}
lean_dec(v___y_2892_);
lean_dec_ref(v___y_2891_);
lean_dec(v___y_2890_);
lean_dec_ref(v___y_2889_);
lean_dec(v___y_2888_);
lean_dec_ref(v___y_2887_);
lean_dec_ref(v_as_2883_);
lean_dec_ref(v_altLiveVars_2882_);
return v_res_2896_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(lean_object* v_as_2897_, size_t v_i_2898_, size_t v_stop_2899_, lean_object* v_b_2900_, lean_object* v___y_2901_){
_start:
{
uint8_t v___x_2903_; 
v___x_2903_ = lean_usize_dec_eq(v_i_2898_, v_stop_2899_);
if (v___x_2903_ == 0)
{
lean_object* v___x_2904_; lean_object* v_fst_2905_; lean_object* v___y_2906_; uint8_t v___y_2907_; 
v___x_2904_ = lean_array_uget_borrowed(v_as_2897_, v_i_2898_);
v_fst_2905_ = lean_ctor_get(v___x_2904_, 0);
lean_inc(v_fst_2905_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fst_2905_, v_b_2900_, v___y_2901_);
v___y_2906_ = _res.v0;
v___y_2907_ = _res.v1;
}
if (v___y_2907_ == 0)
{
size_t v___x_2908_; size_t v___x_2909_; 
v___x_2908_ = ((size_t)1ULL);
v___x_2909_ = lean_usize_add(v_i_2898_, v___x_2908_);
v_i_2898_ = v___x_2909_;
v_b_2900_ = v___y_2906_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2906_, v___y_2907_};
return _res;
}
}
else
{
uint8_t v_tag_2912_; 
v_tag_2912_ = 0;
struct lean_results_1 _res = {v_b_2900_, v_tag_2912_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg___boxed(lean_object* v_as_2913_, lean_object* v_i_2914_, lean_object* v_stop_2915_, lean_object* v_b_2916_, lean_object* v___y_2917_, lean_object* v___y_2918_){
_start:
{
size_t v_i_boxed_2919_; size_t v_stop_boxed_2920_; lean_object* v_res_2921_; 
v_i_boxed_2919_ = lean_unbox_usize(v_i_2914_);
lean_dec(v_i_2914_);
v_stop_boxed_2920_ = lean_unbox_usize(v_stop_2915_);
lean_dec(v_stop_2915_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(v_as_2913_, v_i_boxed_2919_, v_stop_boxed_2920_, v_b_2916_, v___y_2917_);
v_res_2921_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2921_, 0, _res.v0);
}
lean_dec_ref(v___y_2917_);
lean_dec_ref(v_as_2913_);
return v_res_2921_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(lean_object* v_as_2922_, size_t v_i_2923_, size_t v_stop_2924_, lean_object* v_b_2925_, lean_object* v___y_2926_){
_start:
{
uint8_t v___x_2928_; 
v___x_2928_ = lean_usize_dec_eq(v_i_2923_, v_stop_2924_);
if (v___x_2928_ == 0)
{
lean_object* v___x_2929_; lean_object* v_fst_2930_; lean_object* v_varMap_2931_; lean_object* v___x_2932_; uint8_t v_isDefiniteRef_2933_; uint8_t v_persistent_2934_; lean_object* v___x_2935_; uint8_t v___y_2937_; 
v___x_2929_ = lean_array_uget_borrowed(v_as_2922_, v_i_2923_);
v_fst_2930_ = lean_ctor_get(v___x_2929_, 0);
v_varMap_2931_ = lean_ctor_get(v___y_2926_, 3);
v___x_2932_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_2931_, v_fst_2930_);
v_isDefiniteRef_2933_ = lean_ctor_get_uint8(v___x_2932_, sizeof(void*)*2 + 1);
v_persistent_2934_ = lean_ctor_get_uint8(v___x_2932_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_2932_);
v___x_2935_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_2933_ == 0)
{
uint8_t v___x_2943_; 
v___x_2943_ = 1;
v___y_2937_ = v___x_2943_;
goto v___jp_2936_;
}
else
{
v___y_2937_ = v___x_2928_;
goto v___jp_2936_;
}
v___jp_2936_:
{
lean_object* v___x_2938_; size_t v___x_2939_; size_t v___x_2940_; 
lean_inc(v_fst_2930_);
v___x_2938_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_2938_, 0, v_fst_2930_);
lean_ctor_set(v___x_2938_, 1, v___x_2935_);
lean_ctor_set(v___x_2938_, 2, v_b_2925_);
lean_ctor_set_uint8(v___x_2938_, sizeof(void*)*3, v___y_2937_);
lean_ctor_set_uint8(v___x_2938_, sizeof(void*)*3 + 1, v_persistent_2934_);
v___x_2939_ = ((size_t)1ULL);
v___x_2940_ = lean_usize_add(v_i_2923_, v___x_2939_);
v_i_2923_ = v___x_2940_;
v_b_2925_ = v___x_2938_;
goto _start;
}
}
else
{
uint8_t v_tag_2944_; 
v_tag_2944_ = 0;
struct lean_results_1 _res = {v_b_2925_, v_tag_2944_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg___boxed(lean_object* v_as_2945_, lean_object* v_i_2946_, lean_object* v_stop_2947_, lean_object* v_b_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_){
_start:
{
size_t v_i_boxed_2951_; size_t v_stop_boxed_2952_; lean_object* v_res_2953_; 
v_i_boxed_2951_ = lean_unbox_usize(v_i_2946_);
lean_dec(v_i_2946_);
v_stop_boxed_2952_ = lean_unbox_usize(v_stop_2947_);
lean_dec(v_stop_2947_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(v_as_2945_, v_i_boxed_2951_, v_stop_boxed_2952_, v_b_2948_, v___y_2949_);
v_res_2953_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2953_, 0, _res.v0);
}
lean_dec_ref(v___y_2949_);
lean_dec_ref(v_as_2945_);
return v_res_2953_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(lean_object* v_altLiveVars_2959_, lean_object* v_k_2960_, lean_object* v_a_2961_, lean_object* v_a_2962_, lean_object* v_a_2963_, lean_object* v_a_2964_, lean_object* v_a_2965_, lean_object* v_a_2966_){
_start:
{
lean_object* v___f_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v_vars_2971_; lean_object* v___x_2972_; lean_object* v_buckets_2973_; size_t v_sz_2974_; size_t v___x_2975_; lean_object* v___y_2977_; lean_object* v___y_2978_; lean_object* v___y_2979_; lean_object* v___y_2985_; uint8_t v___y_2986_; 
v___f_2968_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__0));
v___x_2969_ = lean_unsigned_to_nat(0u);
v___x_2970_ = lean_st_ref_get(v_a_2962_);
v_vars_2971_ = lean_ctor_get(v___x_2970_, 0);
lean_inc_ref(v_vars_2971_);
lean_dec(v___x_2970_);
v___x_2972_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__2));
v_buckets_2973_ = lean_ctor_get(v_vars_2971_, 1);
lean_inc_ref(v_buckets_2973_);
lean_dec_ref(v_vars_2971_);
v_sz_2974_ = lean_array_size(v_buckets_2973_);
v___x_2975_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(v_altLiveVars_2959_, v_buckets_2973_, v_sz_2974_, v___x_2975_, v___x_2972_, v_a_2961_, v_a_2962_, v_a_2963_, v_a_2964_, v_a_2965_, v_a_2966_);
v___y_2985_ = _res.v0;
v___y_2986_ = _res.v1;
}
lean_dec_ref(v_buckets_2973_);
if (v___y_2986_ == 0)
{
lean_object* v_fst_2987_; lean_object* v_snd_2988_; lean_object* v___y_2990_; lean_object* v___y_2991_; lean_object* v___y_2992_; lean_object* v___y_2993_; lean_object* v___y_2994_; lean_object* v___y_3003_; lean_object* v___y_3004_; lean_object* v___y_3005_; lean_object* v___y_3006_; lean_object* v___y_3007_; lean_object* v___x_3009_; lean_object* v___y_3011_; lean_object* v_a_3012_; lean_object* v___y_3018_; lean_object* v___x_3025_; lean_object* v___y_3027_; lean_object* v___y_3028_; uint8_t v___x_3036_; 
v_fst_2987_ = lean_ctor_get(v___y_2985_, 0);
lean_inc(v_fst_2987_);
v_snd_2988_ = lean_ctor_get(v___y_2985_, 1);
lean_inc(v_snd_2988_);
lean_dec(v___y_2985_);
v___x_3009_ = lean_unsigned_to_nat(1u);
v___x_3025_ = lean_array_get_size(v_snd_2988_);
v___x_3036_ = lean_nat_dec_eq(v___x_3025_, v___x_2969_);
if (v___x_3036_ == 0)
{
lean_object* v___x_3037_; lean_object* v___y_3039_; uint8_t v___x_3041_; 
v___x_3037_ = lean_nat_sub(v___x_3025_, v___x_3009_);
v___x_3041_ = lean_nat_dec_le(v___x_2969_, v___x_3037_);
if (v___x_3041_ == 0)
{
lean_inc(v___x_3037_);
v___y_3039_ = v___x_3037_;
goto v___jp_3038_;
}
else
{
v___y_3039_ = v___x_2969_;
goto v___jp_3038_;
}
v___jp_3038_:
{
uint8_t v___x_3040_; 
v___x_3040_ = lean_nat_dec_le(v___y_3039_, v___x_3037_);
if (v___x_3040_ == 0)
{
lean_dec(v___x_3037_);
lean_inc(v___y_3039_);
v___y_3027_ = v___y_3039_;
v___y_3028_ = v___y_3039_;
goto v___jp_3026_;
}
else
{
v___y_3027_ = v___y_3039_;
v___y_3028_ = v___x_3037_;
goto v___jp_3026_;
}
}
}
else
{
v___y_3018_ = v_snd_2988_;
goto v___jp_3017_;
}
v___jp_2989_:
{
size_t v___x_2995_; lean_object* v___x_2996_; uint8_t v___x_2997_; 
v___x_2995_ = lean_usize_of_nat(v___y_2993_);
v___x_2996_ = lean_usize_to_nat(v___x_2995_);
v___x_2997_ = lean_nat_dec_eq(v___x_2996_, v___y_2993_);
lean_dec(v___x_2996_);
if (v___x_2997_ == 0)
{
lean_object* v___x_2998_; 
v___x_2998_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2968_, v___y_2993_, v_fst_2987_, v___y_2990_, v___y_2994_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2994_);
lean_dec(v___y_2993_);
v___y_2977_ = v___y_2991_;
v___y_2978_ = v___y_2992_;
v___y_2979_ = v___x_2998_;
goto v___jp_2976_;
}
else
{
size_t v_lo_2999_; size_t v_hi_3000_; lean_object* v___x_3001_; 
lean_dec(v___y_2993_);
v_lo_2999_ = lean_usize_of_nat(v___y_2990_);
lean_dec(v___y_2990_);
v_hi_3000_ = lean_usize_of_nat(v___y_2994_);
lean_dec(v___y_2994_);
v___x_3001_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_fst_2987_, v_lo_2999_, v_hi_3000_, v_lo_2999_, v_lo_2999_);
v___y_2977_ = v___y_2991_;
v___y_2978_ = v___y_2992_;
v___y_2979_ = v___x_3001_;
goto v___jp_2976_;
}
}
v___jp_3002_:
{
uint8_t v___x_3008_; 
v___x_3008_ = lean_nat_dec_le(v___y_3007_, v___y_3003_);
if (v___x_3008_ == 0)
{
lean_dec(v___y_3003_);
lean_inc(v___y_3007_);
v___y_2990_ = v___y_3007_;
v___y_2991_ = v___y_3004_;
v___y_2992_ = v___y_3006_;
v___y_2993_ = v___y_3005_;
v___y_2994_ = v___y_3007_;
goto v___jp_2989_;
}
else
{
v___y_2990_ = v___y_3007_;
v___y_2991_ = v___y_3004_;
v___y_2992_ = v___y_3006_;
v___y_2993_ = v___y_3005_;
v___y_2994_ = v___y_3003_;
goto v___jp_2989_;
}
}
v___jp_3010_:
{
lean_object* v___x_3013_; uint8_t v___x_3014_; 
v___x_3013_ = lean_array_get_size(v_fst_2987_);
v___x_3014_ = lean_nat_dec_eq(v___x_3013_, v___x_2969_);
if (v___x_3014_ == 0)
{
lean_object* v___x_3015_; uint8_t v___x_3016_; 
v___x_3015_ = lean_nat_sub(v___x_3013_, v___x_3009_);
v___x_3016_ = lean_nat_dec_le(v___x_2969_, v___x_3015_);
if (v___x_3016_ == 0)
{
lean_inc(v___x_3015_);
v___y_3003_ = v___x_3015_;
v___y_3004_ = v___y_3011_;
v___y_3005_ = v___x_3013_;
v___y_3006_ = v_a_3012_;
v___y_3007_ = v___x_3015_;
goto v___jp_3002_;
}
else
{
v___y_3003_ = v___x_3015_;
v___y_3004_ = v___y_3011_;
v___y_3005_ = v___x_3013_;
v___y_3006_ = v_a_3012_;
v___y_3007_ = v___x_2969_;
goto v___jp_3002_;
}
}
else
{
v___y_2977_ = v___y_3011_;
v___y_2978_ = v_a_3012_;
v___y_2979_ = v_fst_2987_;
goto v___jp_2976_;
}
}
v___jp_3017_:
{
lean_object* v___x_3019_; uint8_t v___x_3020_; 
v___x_3019_ = lean_array_get_size(v___y_3018_);
v___x_3020_ = lean_nat_dec_lt(v___x_2969_, v___x_3019_);
if (v___x_3020_ == 0)
{
lean_object* v___x_3021_; 
lean_dec_ref(v___y_3018_);
lean_inc_ref(v_k_2960_);
v___x_3021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3021_, 0, v_k_2960_);
v___y_3011_ = v___x_3021_;
v_a_3012_ = v_k_2960_;
goto v___jp_3010_;
}
else
{
size_t v___x_3022_; lean_object* v___x_3023_; 
v___x_3022_ = lean_usize_of_nat(v___x_3019_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(v___y_3018_, v___x_2975_, v___x_3022_, v_k_2960_, v_a_2961_);
v___x_3023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3023_, 0, _res.v0);
}
lean_dec_ref(v___y_3018_);
if (lean_ptr_tag(v___x_3023_) == 0)
{
lean_object* v_a_3024_; 
v_a_3024_ = lean_ctor_get(v___x_3023_, 0);
lean_inc(v_a_3024_);
v___y_3011_ = v___x_3023_;
v_a_3012_ = v_a_3024_;
goto v___jp_3010_;
}
else
{
lean_dec(v_fst_2987_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3023_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3023_);
lean_dec_ref(v___x_3023_);
return _res;
}
}
}
v___jp_3026_:
{
size_t v___x_3029_; lean_object* v___x_3030_; uint8_t v___x_3031_; 
v___x_3029_ = lean_usize_of_nat(v___x_3025_);
v___x_3030_ = lean_usize_to_nat(v___x_3029_);
v___x_3031_ = lean_nat_dec_eq(v___x_3030_, v___x_3025_);
lean_dec(v___x_3030_);
if (v___x_3031_ == 0)
{
lean_object* v___x_3032_; 
v___x_3032_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2968_, v___x_3025_, v_snd_2988_, v___y_3027_, v___y_3028_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3028_);
v___y_3018_ = v___x_3032_;
goto v___jp_3017_;
}
else
{
size_t v_lo_3033_; size_t v_hi_3034_; lean_object* v___x_3035_; 
v_lo_3033_ = lean_usize_of_nat(v___y_3027_);
lean_dec(v___y_3027_);
v_hi_3034_ = lean_usize_of_nat(v___y_3028_);
lean_dec(v___y_3028_);
v___x_3035_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_snd_2988_, v_lo_3033_, v_hi_3034_, v_lo_3033_, v_lo_3033_);
v___y_3018_ = v___x_3035_;
goto v___jp_3017_;
}
}
}
else
{
uint8_t v_tag_3042_; 
lean_dec_ref(v_k_2960_);
v_tag_3042_ = 1;
struct lean_results_1 _res = {v___y_2985_, v_tag_3042_};
return _res;
}
v___jp_2976_:
{
lean_object* v___x_2980_; uint8_t v___x_2981_; 
v___x_2980_ = lean_array_get_size(v___y_2979_);
v___x_2981_ = lean_nat_dec_lt(v___x_2969_, v___x_2980_);
if (v___x_2981_ == 0)
{
lean_dec_ref(v___y_2979_);
lean_dec_ref(v___y_2978_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2977_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2977_);
lean_dec_ref(v___y_2977_);
return _res;
}
else
{
size_t v___x_2982_; lean_object* v___y_2983_; uint8_t v___y_2984_; 
lean_dec_ref(v___y_2977_);
v___x_2982_ = lean_usize_of_nat(v___x_2980_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(v___y_2979_, v___x_2975_, v___x_2982_, v___y_2978_, v_a_2961_);
v___y_2983_ = _res.v0;
v___y_2984_ = _res.v1;
}
lean_dec_ref(v___y_2979_);
struct lean_results_1 _res = {v___y_2983_, v___y_2984_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___boxed(lean_object* v_altLiveVars_3043_, lean_object* v_k_3044_, lean_object* v_a_3045_, lean_object* v_a_3046_, lean_object* v_a_3047_, lean_object* v_a_3048_, lean_object* v_a_3049_, lean_object* v_a_3050_, lean_object* v_a_3051_){
_start:
{
lean_object* v_res_3052_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(v_altLiveVars_3043_, v_k_3044_, v_a_3045_, v_a_3046_, v_a_3047_, v_a_3048_, v_a_3049_, v_a_3050_);
v_res_3052_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3052_, 0, _res.v0);
}
lean_dec(v_a_3050_);
lean_dec_ref(v_a_3049_);
lean_dec(v_a_3048_);
lean_dec_ref(v_a_3047_);
lean_dec(v_a_3046_);
lean_dec_ref(v_a_3045_);
lean_dec_ref(v_altLiveVars_3043_);
return v_res_3052_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0(lean_object* v_altLiveVars_3053_, lean_object* v_a_3054_, lean_object* v_a_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_, lean_object* v___y_3059_, lean_object* v___y_3060_, lean_object* v___y_3061_){
_start:
{
return l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(v_altLiveVars_3053_, v_a_3054_, v_a_3055_, v___y_3056_, v___y_3057_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___boxed(lean_object* v_altLiveVars_3065_, lean_object* v_a_3066_, lean_object* v_a_3067_, lean_object* v___y_3068_, lean_object* v___y_3069_, lean_object* v___y_3070_, lean_object* v___y_3071_, lean_object* v___y_3072_, lean_object* v___y_3073_, lean_object* v___y_3074_){
_start:
{
lean_object* v_res_3075_; 
{
struct lean_results_1 _res = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0(v_altLiveVars_3065_, v_a_3066_, v_a_3067_, v___y_3068_, v___y_3069_, v___y_3070_, v___y_3071_, v___y_3072_, v___y_3073_);
v_res_3075_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3075_, 0, _res.v0);
}
lean_dec(v___y_3073_);
lean_dec_ref(v___y_3072_);
lean_dec(v___y_3071_);
lean_dec_ref(v___y_3070_);
lean_dec(v___y_3069_);
lean_dec_ref(v___y_3068_);
lean_dec(v_a_3066_);
lean_dec_ref(v_altLiveVars_3065_);
return v_res_3075_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2(lean_object* v_as_3076_, size_t v_i_3077_, size_t v_stop_3078_, lean_object* v_b_3079_, lean_object* v___y_3080_, lean_object* v___y_3081_, lean_object* v___y_3082_, lean_object* v___y_3083_, lean_object* v___y_3084_, lean_object* v___y_3085_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(v_as_3076_, v_i_3077_, v_stop_3078_, v_b_3079_, v___y_3080_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___boxed(lean_object* v_as_3089_, lean_object* v_i_3090_, lean_object* v_stop_3091_, lean_object* v_b_3092_, lean_object* v___y_3093_, lean_object* v___y_3094_, lean_object* v___y_3095_, lean_object* v___y_3096_, lean_object* v___y_3097_, lean_object* v___y_3098_, lean_object* v___y_3099_){
_start:
{
size_t v_i_boxed_3100_; size_t v_stop_boxed_3101_; lean_object* v_res_3102_; 
v_i_boxed_3100_ = lean_unbox_usize(v_i_3090_);
lean_dec(v_i_3090_);
v_stop_boxed_3101_ = lean_unbox_usize(v_stop_3091_);
lean_dec(v_stop_3091_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2(v_as_3089_, v_i_boxed_3100_, v_stop_boxed_3101_, v_b_3092_, v___y_3093_, v___y_3094_, v___y_3095_, v___y_3096_, v___y_3097_, v___y_3098_);
v_res_3102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3102_, 0, _res.v0);
}
lean_dec(v___y_3098_);
lean_dec_ref(v___y_3097_);
lean_dec(v___y_3096_);
lean_dec_ref(v___y_3095_);
lean_dec(v___y_3094_);
lean_dec_ref(v___y_3093_);
lean_dec_ref(v_as_3089_);
return v_res_3102_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3(lean_object* v_n_3103_, lean_object* v_as_3104_, size_t v_lo_3105_, size_t v_hi_3106_, size_t v_i_3107_, size_t v_k_3108_, lean_object* v_hli_3109_, lean_object* v_hik_3110_, lean_object* v_hkh_3111_, lean_object* v_hhn_3112_){
_start:
{
lean_object* v___x_3113_; 
v___x_3113_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_as_3104_, v_lo_3105_, v_hi_3106_, v_i_3107_, v_k_3108_);
return v___x_3113_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___boxed(lean_object* v_n_3114_, lean_object* v_as_3115_, lean_object* v_lo_3116_, lean_object* v_hi_3117_, lean_object* v_i_3118_, lean_object* v_k_3119_, lean_object* v_hli_3120_, lean_object* v_hik_3121_, lean_object* v_hkh_3122_, lean_object* v_hhn_3123_){
_start:
{
size_t v_lo_boxed_3124_; size_t v_hi_boxed_3125_; size_t v_i_boxed_3126_; size_t v_k_boxed_3127_; lean_object* v_res_3128_; 
v_lo_boxed_3124_ = lean_unbox_usize(v_lo_3116_);
lean_dec(v_lo_3116_);
v_hi_boxed_3125_ = lean_unbox_usize(v_hi_3117_);
lean_dec(v_hi_3117_);
v_i_boxed_3126_ = lean_unbox_usize(v_i_3118_);
lean_dec(v_i_3118_);
v_k_boxed_3127_ = lean_unbox_usize(v_k_3119_);
lean_dec(v_k_3119_);
v_res_3128_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3(v_n_3114_, v_as_3115_, v_lo_boxed_3124_, v_hi_boxed_3125_, v_i_boxed_3126_, v_k_boxed_3127_, v_hli_3120_, v_hik_3121_, v_hkh_3122_, v_hhn_3123_);
lean_dec(v_n_3114_);
return v_res_3128_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4(lean_object* v_as_3129_, size_t v_i_3130_, size_t v_stop_3131_, lean_object* v_b_3132_, lean_object* v___y_3133_, lean_object* v___y_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(v_as_3129_, v_i_3130_, v_stop_3131_, v_b_3132_, v___y_3133_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___boxed(lean_object* v_as_3142_, lean_object* v_i_3143_, lean_object* v_stop_3144_, lean_object* v_b_3145_, lean_object* v___y_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_){
_start:
{
size_t v_i_boxed_3153_; size_t v_stop_boxed_3154_; lean_object* v_res_3155_; 
v_i_boxed_3153_ = lean_unbox_usize(v_i_3143_);
lean_dec(v_i_3143_);
v_stop_boxed_3154_ = lean_unbox_usize(v_stop_3144_);
lean_dec(v_stop_3144_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4(v_as_3142_, v_i_boxed_3153_, v_stop_boxed_3154_, v_b_3145_, v___y_3146_, v___y_3147_, v___y_3148_, v___y_3149_, v___y_3150_, v___y_3151_);
v_res_3155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3155_, 0, _res.v0);
}
lean_dec(v___y_3151_);
lean_dec_ref(v___y_3150_);
lean_dec(v___y_3149_);
lean_dec_ref(v___y_3148_);
lean_dec(v___y_3147_);
lean_dec_ref(v___y_3146_);
lean_dec_ref(v_as_3142_);
return v_res_3155_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(lean_object* v_args_3156_, lean_object* v_x_3157_, lean_object* v_n_3158_, lean_object* v_i_3159_){
_start:
{
lean_object* v_zero_3160_; uint8_t v_isZero_3161_; 
v_zero_3160_ = lean_unsigned_to_nat(0u);
v_isZero_3161_ = lean_nat_dec_eq(v_i_3159_, v_zero_3160_);
if (v_isZero_3161_ == 1)
{
lean_dec(v_i_3159_);
return v_isZero_3161_;
}
else
{
lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; uint8_t v___x_3165_; 
v___x_3162_ = lean_box(0);
v___x_3163_ = lean_nat_sub(v_n_3158_, v_i_3159_);
v___x_3164_ = lean_array_get_borrowed(v___x_3162_, v_args_3156_, v___x_3163_);
lean_dec(v___x_3163_);
v___x_3165_ = l_Lean_Compiler_LCNF_instBEqArg_beq___redArg(v___x_3164_, v_x_3157_);
if (v___x_3165_ == 0)
{
lean_object* v_one_3166_; lean_object* v_n_3167_; 
v_one_3166_ = lean_unsigned_to_nat(1u);
v_n_3167_ = lean_nat_sub(v_i_3159_, v_one_3166_);
lean_dec(v_i_3159_);
v_i_3159_ = v_n_3167_;
goto _start;
}
else
{
lean_dec(v_i_3159_);
return v_isZero_3161_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg___boxed(lean_object* v_args_3169_, lean_object* v_x_3170_, lean_object* v_n_3171_, lean_object* v_i_3172_){
_start:
{
uint8_t v_res_3173_; lean_object* v_r_3174_; 
v_res_3173_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(v_args_3169_, v_x_3170_, v_n_3171_, v_i_3172_);
lean_dec(v_n_3171_);
lean_dec(v_x_3170_);
lean_dec_ref(v_args_3169_);
v_r_3174_ = lean_box(v_res_3173_);
return v_r_3174_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(lean_object* v_args_3175_, lean_object* v_i_3176_){
_start:
{
lean_object* v___x_3177_; lean_object* v_x_3178_; uint8_t v___x_3179_; 
v___x_3177_ = lean_box(0);
v_x_3178_ = lean_array_get_borrowed(v___x_3177_, v_args_3175_, v_i_3176_);
lean_inc(v_i_3176_);
v___x_3179_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(v_args_3175_, v_x_3178_, v_i_3176_, v_i_3176_);
lean_dec(v_i_3176_);
return v___x_3179_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc___boxed(lean_object* v_args_3180_, lean_object* v_i_3181_){
_start:
{
uint8_t v_res_3182_; lean_object* v_r_3183_; 
v_res_3182_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(v_args_3180_, v_i_3181_);
lean_dec_ref(v_args_3180_);
v_r_3183_ = lean_box(v_res_3182_);
return v_r_3183_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0(lean_object* v_args_3184_, lean_object* v_x_3185_, lean_object* v_n_3186_, lean_object* v_i_3187_, lean_object* v_a_3188_){
_start:
{
uint8_t v___x_3189_; 
v___x_3189_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(v_args_3184_, v_x_3185_, v_n_3186_, v_i_3187_);
return v___x_3189_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___boxed(lean_object* v_args_3190_, lean_object* v_x_3191_, lean_object* v_n_3192_, lean_object* v_i_3193_, lean_object* v_a_3194_){
_start:
{
uint8_t v_res_3195_; lean_object* v_r_3196_; 
v_res_3195_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0(v_args_3190_, v_x_3191_, v_n_3192_, v_i_3193_, v_a_3194_);
lean_dec(v_n_3192_);
lean_dec(v_x_3191_);
lean_dec_ref(v_args_3190_);
v_r_3196_ = lean_box(v_res_3195_);
return v_r_3196_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(lean_object* v_args_3197_, lean_object* v_arg_3198_, lean_object* v_consumeParamPred_3199_, lean_object* v_n_3200_, lean_object* v_i_3201_){
_start:
{
lean_object* v_zero_3202_; uint8_t v_isZero_3203_; 
v_zero_3202_ = lean_unsigned_to_nat(0u);
v_isZero_3203_ = lean_nat_dec_eq(v_i_3201_, v_zero_3202_);
if (v_isZero_3203_ == 1)
{
uint8_t v___x_3204_; 
lean_dec(v_i_3201_);
lean_dec_ref(v_consumeParamPred_3199_);
v___x_3204_ = 0;
return v___x_3204_;
}
else
{
lean_object* v_one_3205_; lean_object* v_n_3206_; lean_object* v___x_3207_; lean_object* v_arg_x27_3208_; 
v_one_3205_ = lean_unsigned_to_nat(1u);
v_n_3206_ = lean_nat_sub(v_i_3201_, v_one_3205_);
v___x_3207_ = lean_nat_sub(v_n_3200_, v_i_3201_);
lean_dec(v_i_3201_);
v_arg_x27_3208_ = lean_array_fget_borrowed(v_args_3197_, v___x_3207_);
if (!lean_is_scalar(v_arg_x27_3208_))
{
lean_object* v_fvarId_3210_; uint8_t v___x_3211_; 
v_fvarId_3210_ = lean_ctor_get(v_arg_x27_3208_, 0);
v___x_3211_ = l_Lean_instBEqFVarId_beq(v_arg_3198_, v_fvarId_3210_);
if (v___x_3211_ == 0)
{
lean_dec(v___x_3207_);
v_i_3201_ = v_n_3206_;
goto _start;
}
else
{
lean_object* v___x_3213_; uint8_t v___x_3214_; 
lean_inc_ref(v_consumeParamPred_3199_);
v___x_3213_ = lean_apply_1(v_consumeParamPred_3199_, v___x_3207_);
v___x_3214_ = lean_unbox(v___x_3213_);
if (v___x_3214_ == 0)
{
lean_dec(v_n_3206_);
lean_dec_ref(v_consumeParamPred_3199_);
return v___x_3211_;
}
else
{
v_i_3201_ = v_n_3206_;
goto _start;
}
}
}
else
{
lean_dec(v___x_3207_);
v_i_3201_ = v_n_3206_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg___boxed(lean_object* v_args_3216_, lean_object* v_arg_3217_, lean_object* v_consumeParamPred_3218_, lean_object* v_n_3219_, lean_object* v_i_3220_){
_start:
{
uint8_t v_res_3221_; lean_object* v_r_3222_; 
v_res_3221_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(v_args_3216_, v_arg_3217_, v_consumeParamPred_3218_, v_n_3219_, v_i_3220_);
lean_dec(v_n_3219_);
lean_dec(v_arg_3217_);
lean_dec_ref(v_args_3216_);
v_r_3222_ = lean_box(v_res_3221_);
return v_r_3222_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(lean_object* v_arg_3223_, lean_object* v_args_3224_, lean_object* v_consumeParamPred_3225_){
_start:
{
lean_object* v___x_3226_; uint8_t v___x_3227_; 
v___x_3226_ = lean_array_get_size(v_args_3224_);
v___x_3227_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(v_args_3224_, v_arg_3223_, v_consumeParamPred_3225_, v___x_3226_, v___x_3226_);
return v___x_3227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux___boxed(lean_object* v_arg_3228_, lean_object* v_args_3229_, lean_object* v_consumeParamPred_3230_){
_start:
{
uint8_t v_res_3231_; lean_object* v_r_3232_; 
v_res_3231_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(v_arg_3228_, v_args_3229_, v_consumeParamPred_3230_);
lean_dec_ref(v_args_3229_);
lean_dec(v_arg_3228_);
v_r_3232_ = lean_box(v_res_3231_);
return v_r_3232_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0(lean_object* v_args_3233_, lean_object* v_arg_3234_, lean_object* v_consumeParamPred_3235_, lean_object* v_n_3236_, lean_object* v_i_3237_, lean_object* v_a_3238_){
_start:
{
uint8_t v___x_3239_; 
v___x_3239_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(v_args_3233_, v_arg_3234_, v_consumeParamPred_3235_, v_n_3236_, v_i_3237_);
return v___x_3239_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___boxed(lean_object* v_args_3240_, lean_object* v_arg_3241_, lean_object* v_consumeParamPred_3242_, lean_object* v_n_3243_, lean_object* v_i_3244_, lean_object* v_a_3245_){
_start:
{
uint8_t v_res_3246_; lean_object* v_r_3247_; 
v_res_3246_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0(v_args_3240_, v_arg_3241_, v_consumeParamPred_3242_, v_n_3243_, v_i_3244_, v_a_3245_);
lean_dec(v_n_3243_);
lean_dec(v_arg_3241_);
lean_dec_ref(v_args_3240_);
v_r_3247_ = lean_box(v_res_3246_);
return v_r_3247_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3248_; 
v___x_3248_ = l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
return v___x_3248_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0(lean_object* v_ps_3249_, lean_object* v_i_3250_){
_start:
{
lean_object* v___x_3251_; lean_object* v___x_3252_; uint8_t v_borrow_3253_; 
v___x_3251_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0);
v___x_3252_ = lean_array_get_borrowed(v___x_3251_, v_ps_3249_, v_i_3250_);
v_borrow_3253_ = lean_ctor_get_uint8(v___x_3252_, sizeof(void*)*3);
if (v_borrow_3253_ == 0)
{
uint8_t v___x_3254_; 
v___x_3254_ = 1;
return v___x_3254_;
}
else
{
uint8_t v___x_3255_; 
v___x_3255_ = 0;
return v___x_3255_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed(lean_object* v_ps_3256_, lean_object* v_i_3257_){
_start:
{
uint8_t v_res_3258_; lean_object* v_r_3259_; 
v_res_3258_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0(v_ps_3256_, v_i_3257_);
lean_dec(v_i_3257_);
lean_dec_ref(v_ps_3256_);
v_r_3259_ = lean_box(v_res_3258_);
return v_r_3259_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(lean_object* v_arg_3260_, lean_object* v_args_3261_, lean_object* v_ps_3262_){
_start:
{
lean_object* v___f_3263_; uint8_t v___x_3264_; 
v___f_3263_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3263_, 0, v_ps_3262_);
v___x_3264_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(v_arg_3260_, v_args_3261_, v___f_3263_);
return v___x_3264_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___boxed(lean_object* v_arg_3265_, lean_object* v_args_3266_, lean_object* v_ps_3267_){
_start:
{
uint8_t v_res_3268_; lean_object* v_r_3269_; 
v_res_3268_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(v_arg_3265_, v_args_3266_, v_ps_3267_);
lean_dec_ref(v_args_3266_);
lean_dec(v_arg_3265_);
v_r_3269_ = lean_box(v_res_3268_);
return v_r_3269_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(lean_object* v_upperBound_3270_, lean_object* v_args_3271_, lean_object* v_arg_3272_, lean_object* v_consumeParamPred_3273_, lean_object* v_a_3274_, lean_object* v_b_3275_){
_start:
{
lean_object* v_a_3277_; uint8_t v___x_3281_; 
v___x_3281_ = lean_nat_dec_lt(v_a_3274_, v_upperBound_3270_);
if (v___x_3281_ == 0)
{
lean_dec(v_a_3274_);
lean_dec_ref(v_consumeParamPred_3273_);
return v_b_3275_;
}
else
{
lean_object* v___x_3282_; 
v___x_3282_ = lean_array_fget_borrowed(v_args_3271_, v_a_3274_);
if (lean_obj_tag(v___x_3282_) == 1)
{
lean_object* v_fvarId_3283_; uint8_t v___x_3284_; 
v_fvarId_3283_ = lean_ctor_get(v___x_3282_, 0);
v___x_3284_ = l_Lean_instBEqFVarId_beq(v_arg_3272_, v_fvarId_3283_);
if (v___x_3284_ == 0)
{
v_a_3277_ = v_b_3275_;
goto v___jp_3276_;
}
else
{
lean_object* v___x_3285_; uint8_t v___x_3286_; 
lean_inc_ref(v_consumeParamPred_3273_);
lean_inc(v_a_3274_);
v___x_3285_ = lean_apply_1(v_consumeParamPred_3273_, v_a_3274_);
v___x_3286_ = lean_unbox(v___x_3285_);
if (v___x_3286_ == 0)
{
v_a_3277_ = v_b_3275_;
goto v___jp_3276_;
}
else
{
lean_object* v___x_3287_; lean_object* v___x_3288_; 
v___x_3287_ = lean_unsigned_to_nat(1u);
v___x_3288_ = lean_nat_add(v_b_3275_, v___x_3287_);
lean_dec(v_b_3275_);
v_a_3277_ = v___x_3288_;
goto v___jp_3276_;
}
}
}
else
{
v_a_3277_ = v_b_3275_;
goto v___jp_3276_;
}
}
v___jp_3276_:
{
lean_object* v___x_3278_; lean_object* v___x_3279_; 
v___x_3278_ = lean_unsigned_to_nat(1u);
v___x_3279_ = lean_nat_add(v_a_3274_, v___x_3278_);
lean_dec(v_a_3274_);
v_a_3274_ = v___x_3279_;
v_b_3275_ = v_a_3277_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg___boxed(lean_object* v_upperBound_3289_, lean_object* v_args_3290_, lean_object* v_arg_3291_, lean_object* v_consumeParamPred_3292_, lean_object* v_a_3293_, lean_object* v_b_3294_){
_start:
{
lean_object* v_res_3295_; 
v_res_3295_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(v_upperBound_3289_, v_args_3290_, v_arg_3291_, v_consumeParamPred_3292_, v_a_3293_, v_b_3294_);
lean_dec(v_arg_3291_);
lean_dec_ref(v_args_3290_);
lean_dec(v_upperBound_3289_);
return v_res_3295_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(lean_object* v_arg_3296_, lean_object* v_args_3297_, lean_object* v_consumeParamPred_3298_){
_start:
{
lean_object* v_num_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; 
v_num_3299_ = lean_unsigned_to_nat(0u);
v___x_3300_ = lean_array_get_size(v_args_3297_);
v___x_3301_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(v___x_3300_, v_args_3297_, v_arg_3296_, v_consumeParamPred_3298_, v_num_3299_, v_num_3299_);
return v___x_3301_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions___boxed(lean_object* v_arg_3302_, lean_object* v_args_3303_, lean_object* v_consumeParamPred_3304_){
_start:
{
lean_object* v_res_3305_; 
v_res_3305_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(v_arg_3302_, v_args_3303_, v_consumeParamPred_3304_);
lean_dec_ref(v_args_3303_);
lean_dec(v_arg_3302_);
return v_res_3305_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0(lean_object* v_upperBound_3306_, lean_object* v_args_3307_, lean_object* v_arg_3308_, lean_object* v_consumeParamPred_3309_, lean_object* v_inst_3310_, lean_object* v_R_3311_, lean_object* v_a_3312_, lean_object* v_b_3313_, lean_object* v_c_3314_){
_start:
{
lean_object* v___x_3315_; 
v___x_3315_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(v_upperBound_3306_, v_args_3307_, v_arg_3308_, v_consumeParamPred_3309_, v_a_3312_, v_b_3313_);
return v___x_3315_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___boxed(lean_object* v_upperBound_3316_, lean_object* v_args_3317_, lean_object* v_arg_3318_, lean_object* v_consumeParamPred_3319_, lean_object* v_inst_3320_, lean_object* v_R_3321_, lean_object* v_a_3322_, lean_object* v_b_3323_, lean_object* v_c_3324_){
_start:
{
lean_object* v_res_3325_; 
v_res_3325_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0(v_upperBound_3316_, v_args_3317_, v_arg_3318_, v_consumeParamPred_3319_, v_inst_3320_, v_R_3321_, v_a_3322_, v_b_3323_, v_c_3324_);
lean_dec(v_arg_3318_);
lean_dec_ref(v_args_3317_);
lean_dec(v_upperBound_3316_);
return v_res_3325_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(lean_object* v_fvarId_3326_, lean_object* v_b_3327_, uint8_t v___x_3328_, lean_object* v_numIncs_3329_, lean_object* v___y_3330_, lean_object* v___y_3331_, lean_object* v___y_3332_, lean_object* v___y_3333_, lean_object* v___y_3334_, lean_object* v___y_3335_){
_start:
{
lean_object* v_a_3338_; lean_object* v___x_3341_; uint8_t v___x_3342_; 
v___x_3341_ = lean_unsigned_to_nat(0u);
v___x_3342_ = lean_nat_dec_eq(v_numIncs_3329_, v___x_3341_);
if (v___x_3342_ == 0)
{
lean_object* v_varMap_3343_; lean_object* v___x_3344_; uint8_t v_isDefiniteRef_3345_; uint8_t v_persistent_3346_; uint8_t v___y_3348_; 
v_varMap_3343_ = lean_ctor_get(v___y_3330_, 3);
v___x_3344_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3343_, v_fvarId_3326_);
v_isDefiniteRef_3345_ = lean_ctor_get_uint8(v___x_3344_, sizeof(void*)*2 + 1);
v_persistent_3346_ = lean_ctor_get_uint8(v___x_3344_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_3344_);
if (v_isDefiniteRef_3345_ == 0)
{
v___y_3348_ = v___x_3328_;
goto v___jp_3347_;
}
else
{
v___y_3348_ = v___x_3342_;
goto v___jp_3347_;
}
v___jp_3347_:
{
lean_object* v___x_3349_; 
v___x_3349_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_3349_, 0, v_fvarId_3326_);
lean_ctor_set(v___x_3349_, 1, v_numIncs_3329_);
lean_ctor_set(v___x_3349_, 2, v_b_3327_);
lean_ctor_set_uint8(v___x_3349_, sizeof(void*)*3, v___y_3348_);
lean_ctor_set_uint8(v___x_3349_, sizeof(void*)*3 + 1, v_persistent_3346_);
v_a_3338_ = v___x_3349_;
goto v___jp_3337_;
}
}
else
{
lean_dec(v_numIncs_3329_);
lean_dec(v_fvarId_3326_);
v_a_3338_ = v_b_3327_;
goto v___jp_3337_;
}
v___jp_3337_:
{
lean_object* v___x_3339_; uint8_t v_tag_3340_; 
v___x_3339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3339_, 0, v_a_3338_);
v_tag_3340_ = 0;
struct lean_results_1 _res = {v___x_3339_, v_tag_3340_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0___boxed(lean_object* v_fvarId_3350_, lean_object* v_b_3351_, lean_object* v___x_3352_, lean_object* v_numIncs_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_, lean_object* v___y_3357_, lean_object* v___y_3358_, lean_object* v___y_3359_, lean_object* v___y_3360_){
_start:
{
uint8_t v___x_6143__boxed_3361_; lean_object* v_res_3362_; 
v___x_6143__boxed_3361_ = lean_unbox(v___x_3352_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(v_fvarId_3350_, v_b_3351_, v___x_6143__boxed_3361_, v_numIncs_3353_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_, v___y_3359_);
v_res_3362_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3362_, 0, _res.v0);
}
lean_dec(v___y_3359_);
lean_dec_ref(v___y_3358_);
lean_dec(v___y_3357_);
lean_dec_ref(v___y_3356_);
lean_dec(v___y_3355_);
lean_dec_ref(v___y_3354_);
return v_res_3362_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(lean_object* v_upperBound_3363_, lean_object* v_args_3364_, lean_object* v_consumeParamPred_3365_, lean_object* v_a_3366_, lean_object* v_b_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_){
_start:
{
lean_object* v_a_3376_; lean_object* v___y_3382_; uint8_t v___x_3389_; 
v___x_3389_ = lean_nat_dec_lt(v_a_3366_, v_upperBound_3363_);
if (v___x_3389_ == 0)
{
uint8_t v_tag_3390_; 
lean_dec(v_a_3366_);
lean_dec_ref(v_consumeParamPred_3365_);
v_tag_3390_ = 0;
struct lean_results_1 _res = {v_b_3367_, v_tag_3390_};
return _res;
}
else
{
lean_object* v___x_3391_; 
v___x_3391_ = lean_array_fget_borrowed(v_args_3364_, v_a_3366_);
if (lean_obj_tag(v___x_3391_) == 1)
{
lean_object* v_fvarId_3392_; lean_object* v_varMap_3393_; lean_object* v___x_3394_; uint8_t v_isPossibleRef_3395_; 
v_fvarId_3392_ = lean_ctor_get(v___x_3391_, 0);
v_varMap_3393_ = lean_ctor_get(v___y_3368_, 3);
v___x_3394_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3393_, v_fvarId_3392_);
v_isPossibleRef_3395_ = lean_ctor_get_uint8(v___x_3394_, sizeof(void*)*2);
lean_dec_ref(v___x_3394_);
if (v_isPossibleRef_3395_ == 0)
{
v_a_3376_ = v_b_3367_;
goto v___jp_3375_;
}
else
{
uint8_t v___x_3396_; 
lean_inc(v_a_3366_);
v___x_3396_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(v_args_3364_, v_a_3366_);
if (v___x_3396_ == 0)
{
v_a_3376_ = v_b_3367_;
goto v___jp_3375_;
}
else
{
lean_object* v___x_3397_; lean_object* v___x_3398_; lean_object* v_vars_3399_; uint8_t v___x_3400_; lean_object* v___x_3401_; 
lean_inc_ref(v_consumeParamPred_3365_);
v___x_3397_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(v_fvarId_3392_, v_args_3364_, v_consumeParamPred_3365_);
v___x_3398_ = lean_st_ref_get(v___y_3369_);
v_vars_3399_ = lean_ctor_get(v___x_3398_, 0);
lean_inc_ref(v_vars_3399_);
lean_dec(v___x_3398_);
v___x_3400_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_3399_, v_fvarId_3392_);
lean_dec_ref(v_vars_3399_);
v___x_3401_ = lean_st_ref_get(v___y_3369_);
if (v___x_3400_ == 0)
{
lean_object* v_borrows_3404_; uint8_t v___x_3405_; 
v_borrows_3404_ = lean_ctor_get(v___x_3401_, 1);
lean_inc_ref(v_borrows_3404_);
lean_dec(v___x_3401_);
v___x_3405_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_3404_, v_fvarId_3392_);
lean_dec_ref(v_borrows_3404_);
if (v___x_3405_ == 0)
{
uint8_t v___x_3406_; 
lean_inc_ref(v_consumeParamPred_3365_);
v___x_3406_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(v_fvarId_3392_, v_args_3364_, v_consumeParamPred_3365_);
if (v___x_3406_ == 0)
{
lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; 
v___x_3407_ = lean_unsigned_to_nat(1u);
v___x_3408_ = lean_nat_sub(v___x_3397_, v___x_3407_);
lean_dec(v___x_3397_);
lean_inc(v_fvarId_3392_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(v_fvarId_3392_, v_b_3367_, v___x_3389_, v___x_3408_, v___y_3368_, v___y_3369_, v___y_3370_, v___y_3371_, v___y_3372_, v___y_3373_);
v___x_3409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3409_, 0, _res.v0);
}
v___y_3382_ = v___x_3409_;
goto v___jp_3381_;
}
else
{
goto v___jp_3402_;
}
}
else
{
goto v___jp_3402_;
}
}
else
{
lean_dec(v___x_3401_);
goto v___jp_3402_;
}
v___jp_3402_:
{
lean_object* v___x_3403_; 
lean_inc(v_fvarId_3392_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(v_fvarId_3392_, v_b_3367_, v___x_3389_, v___x_3397_, v___y_3368_, v___y_3369_, v___y_3370_, v___y_3371_, v___y_3372_, v___y_3373_);
v___x_3403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3403_, 0, _res.v0);
}
v___y_3382_ = v___x_3403_;
goto v___jp_3381_;
}
}
}
}
else
{
v_a_3376_ = v_b_3367_;
goto v___jp_3375_;
}
}
v___jp_3375_:
{
lean_object* v___x_3377_; lean_object* v___x_3378_; 
v___x_3377_ = lean_unsigned_to_nat(1u);
v___x_3378_ = lean_nat_add(v_a_3366_, v___x_3377_);
lean_dec(v_a_3366_);
v_a_3366_ = v___x_3378_;
v_b_3367_ = v_a_3376_;
goto _start;
}
v___jp_3381_:
{
if (lean_ptr_tag(v___y_3382_) == 0)
{
lean_object* v_a_3383_; 
v_a_3383_ = lean_ctor_get(v___y_3382_, 0);
lean_inc(v_a_3383_);
lean_dec_ref_known(v___y_3382_, 1);
if (lean_obj_tag(v_a_3383_) == 0)
{
lean_object* v_a_3384_; uint8_t v_tag_3385_; 
lean_dec(v_a_3366_);
lean_dec_ref(v_consumeParamPred_3365_);
v_a_3384_ = lean_ctor_get(v_a_3383_, 0);
lean_inc(v_a_3384_);
lean_dec_ref_known(v_a_3383_, 1);
v_tag_3385_ = 0;
struct lean_results_1 _res = {v_a_3384_, v_tag_3385_};
return _res;
}
else
{
lean_object* v_a_3386_; 
v_a_3386_ = lean_ctor_get(v_a_3383_, 0);
lean_inc(v_a_3386_);
lean_dec_ref_known(v_a_3383_, 1);
v_a_3376_ = v_a_3386_;
goto v___jp_3375_;
}
}
else
{
lean_object* v_a_3387_; uint8_t v_tag_3388_; 
lean_dec(v_a_3366_);
lean_dec_ref(v_consumeParamPred_3365_);
v_a_3387_ = lean_ctor_get(v___y_3382_, 0);
lean_inc(v_a_3387_);
lean_dec_ref_known(v___y_3382_, 1);
v_tag_3388_ = 1;
struct lean_results_1 _res = {v_a_3387_, v_tag_3388_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___boxed(lean_object* v_upperBound_3410_, lean_object* v_args_3411_, lean_object* v_consumeParamPred_3412_, lean_object* v_a_3413_, lean_object* v_b_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_, lean_object* v___y_3421_){
_start:
{
lean_object* v_res_3422_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(v_upperBound_3410_, v_args_3411_, v_consumeParamPred_3412_, v_a_3413_, v_b_3414_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_, v___y_3419_, v___y_3420_);
v_res_3422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3422_, 0, _res.v0);
}
lean_dec(v___y_3420_);
lean_dec_ref(v___y_3419_);
lean_dec(v___y_3418_);
lean_dec_ref(v___y_3417_);
lean_dec(v___y_3416_);
lean_dec_ref(v___y_3415_);
lean_dec_ref(v_args_3411_);
lean_dec(v_upperBound_3410_);
return v_res_3422_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(lean_object* v_args_3423_, lean_object* v_consumeParamPred_3424_, lean_object* v_k_3425_, lean_object* v_a_3426_, lean_object* v_a_3427_, lean_object* v_a_3428_, lean_object* v_a_3429_, lean_object* v_a_3430_, lean_object* v_a_3431_){
_start:
{
lean_object* v___x_3433_; lean_object* v___x_3434_; 
v___x_3433_ = lean_unsigned_to_nat(0u);
v___x_3434_ = lean_array_get_size(v_args_3423_);
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(v___x_3434_, v_args_3423_, v_consumeParamPred_3424_, v___x_3433_, v_k_3425_, v_a_3426_, v_a_3427_, v_a_3428_, v_a_3429_, v_a_3430_, v_a_3431_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux___boxed(lean_object* v_args_3437_, lean_object* v_consumeParamPred_3438_, lean_object* v_k_3439_, lean_object* v_a_3440_, lean_object* v_a_3441_, lean_object* v_a_3442_, lean_object* v_a_3443_, lean_object* v_a_3444_, lean_object* v_a_3445_, lean_object* v_a_3446_){
_start:
{
lean_object* v_res_3447_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(v_args_3437_, v_consumeParamPred_3438_, v_k_3439_, v_a_3440_, v_a_3441_, v_a_3442_, v_a_3443_, v_a_3444_, v_a_3445_);
v_res_3447_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3447_, 0, _res.v0);
}
lean_dec(v_a_3445_);
lean_dec_ref(v_a_3444_);
lean_dec(v_a_3443_);
lean_dec_ref(v_a_3442_);
lean_dec(v_a_3441_);
lean_dec_ref(v_a_3440_);
lean_dec_ref(v_args_3437_);
return v_res_3447_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0(lean_object* v_upperBound_3448_, lean_object* v_args_3449_, lean_object* v_consumeParamPred_3450_, lean_object* v_inst_3451_, lean_object* v_R_3452_, lean_object* v_a_3453_, lean_object* v_b_3454_, lean_object* v_c_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_, lean_object* v___y_3461_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(v_upperBound_3448_, v_args_3449_, v_consumeParamPred_3450_, v_a_3453_, v_b_3454_, v___y_3456_, v___y_3457_, v___y_3458_, v___y_3459_, v___y_3460_, v___y_3461_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___boxed(lean_object* v_upperBound_3465_, lean_object* v_args_3466_, lean_object* v_consumeParamPred_3467_, lean_object* v_inst_3468_, lean_object* v_R_3469_, lean_object* v_a_3470_, lean_object* v_b_3471_, lean_object* v_c_3472_, lean_object* v___y_3473_, lean_object* v___y_3474_, lean_object* v___y_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_){
_start:
{
lean_object* v_res_3480_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0(v_upperBound_3465_, v_args_3466_, v_consumeParamPred_3467_, v_inst_3468_, v_R_3469_, v_a_3470_, v_b_3471_, v_c_3472_, v___y_3473_, v___y_3474_, v___y_3475_, v___y_3476_, v___y_3477_, v___y_3478_);
v_res_3480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3480_, 0, _res.v0);
}
lean_dec(v___y_3478_);
lean_dec_ref(v___y_3477_);
lean_dec(v___y_3476_);
lean_dec_ref(v___y_3475_);
lean_dec(v___y_3474_);
lean_dec_ref(v___y_3473_);
lean_dec_ref(v_args_3466_);
lean_dec(v_upperBound_3465_);
return v_res_3480_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(lean_object* v_args_3481_, lean_object* v_ps_3482_, lean_object* v_k_3483_, lean_object* v_a_3484_, lean_object* v_a_3485_, lean_object* v_a_3486_, lean_object* v_a_3487_, lean_object* v_a_3488_, lean_object* v_a_3489_){
_start:
{
lean_object* v___f_3491_; 
v___f_3491_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3491_, 0, v_ps_3482_);
return l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(v_args_3481_, v___f_3491_, v_k_3483_, v_a_3484_, v_a_3485_, v_a_3486_, v_a_3487_, v_a_3488_, v_a_3489_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore___boxed(lean_object* v_args_3494_, lean_object* v_ps_3495_, lean_object* v_k_3496_, lean_object* v_a_3497_, lean_object* v_a_3498_, lean_object* v_a_3499_, lean_object* v_a_3500_, lean_object* v_a_3501_, lean_object* v_a_3502_, lean_object* v_a_3503_){
_start:
{
lean_object* v_res_3504_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_3494_, v_ps_3495_, v_k_3496_, v_a_3497_, v_a_3498_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_);
v_res_3504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3504_, 0, _res.v0);
}
lean_dec(v_a_3502_);
lean_dec_ref(v_a_3501_);
lean_dec(v_a_3500_);
lean_dec_ref(v_a_3499_);
lean_dec(v_a_3498_);
lean_dec_ref(v_a_3497_);
lean_dec_ref(v_args_3494_);
return v_res_3504_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0(lean_object* v_x_3505_){
_start:
{
uint8_t v___x_3506_; 
v___x_3506_ = 1;
return v___x_3506_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0___boxed(lean_object* v_x_3507_){
_start:
{
uint8_t v_res_3508_; lean_object* v_r_3509_; 
v_res_3508_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0(v_x_3507_);
lean_dec(v_x_3507_);
v_r_3509_ = lean_box(v_res_3508_);
return v_r_3509_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(lean_object* v_args_3511_, lean_object* v_k_3512_, lean_object* v_a_3513_, lean_object* v_a_3514_, lean_object* v_a_3515_, lean_object* v_a_3516_, lean_object* v_a_3517_, lean_object* v_a_3518_){
_start:
{
lean_object* v___f_3520_; 
v___f_3520_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___closed__0));
return l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(v_args_3511_, v___f_3520_, v_k_3512_, v_a_3513_, v_a_3514_, v_a_3515_, v_a_3516_, v_a_3517_, v_a_3518_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___boxed(lean_object* v_args_3523_, lean_object* v_k_3524_, lean_object* v_a_3525_, lean_object* v_a_3526_, lean_object* v_a_3527_, lean_object* v_a_3528_, lean_object* v_a_3529_, lean_object* v_a_3530_, lean_object* v_a_3531_){
_start:
{
lean_object* v_res_3532_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_3523_, v_k_3524_, v_a_3525_, v_a_3526_, v_a_3527_, v_a_3528_, v_a_3529_, v_a_3530_);
v_res_3532_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3532_, 0, _res.v0);
}
lean_dec(v_a_3530_);
lean_dec_ref(v_a_3529_);
lean_dec(v_a_3528_);
lean_dec_ref(v_a_3527_);
lean_dec(v_a_3526_);
lean_dec_ref(v_a_3525_);
lean_dec_ref(v_args_3523_);
return v_res_3532_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(lean_object* v_upperBound_3533_, lean_object* v_args_3534_, lean_object* v_ps_3535_, lean_object* v_a_3536_, lean_object* v_b_3537_, lean_object* v___y_3538_, lean_object* v___y_3539_){
_start:
{
lean_object* v_a_3542_; uint8_t v___x_3547_; 
v___x_3547_ = lean_nat_dec_lt(v_a_3536_, v_upperBound_3533_);
if (v___x_3547_ == 0)
{
uint8_t v_tag_3548_; 
lean_dec(v_a_3536_);
lean_dec_ref(v_ps_3535_);
v_tag_3548_ = 0;
struct lean_results_1 _res = {v_b_3537_, v_tag_3548_};
return _res;
}
else
{
lean_object* v___x_3549_; 
v___x_3549_ = lean_array_fget_borrowed(v_args_3534_, v_a_3536_);
if (!lean_is_scalar(v___x_3549_))
{
lean_object* v_fvarId_3550_; lean_object* v_varMap_3551_; lean_object* v___x_3552_; lean_object* v___x_3553_; lean_object* v_vars_3554_; uint8_t v___x_3555_; lean_object* v___x_3556_; uint8_t v_isPossibleRef_3557_; 
v_fvarId_3550_ = lean_ctor_get(v___x_3549_, 0);
v_varMap_3551_ = lean_ctor_get(v___y_3538_, 3);
v___x_3552_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3551_, v_fvarId_3550_);
v___x_3553_ = lean_st_ref_get(v___y_3539_);
v_vars_3554_ = lean_ctor_get(v___x_3553_, 0);
lean_inc_ref(v_vars_3554_);
lean_dec(v___x_3553_);
v___x_3555_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_3554_, v_fvarId_3550_);
lean_dec_ref(v_vars_3554_);
v___x_3556_ = lean_st_ref_get(v___y_3539_);
v_isPossibleRef_3557_ = lean_ctor_get_uint8(v___x_3552_, sizeof(void*)*2);
lean_dec_ref(v___x_3552_);
if (v_isPossibleRef_3557_ == 0)
{
lean_dec(v___x_3556_);
v_a_3542_ = v_b_3537_;
goto v___jp_3541_;
}
else
{
uint8_t v___x_3558_; 
lean_inc(v_a_3536_);
v___x_3558_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(v_args_3534_, v_a_3536_);
if (v___x_3558_ == 0)
{
lean_dec(v___x_3556_);
v_a_3542_ = v_b_3537_;
goto v___jp_3541_;
}
else
{
uint8_t v___x_3559_; 
lean_inc_ref(v_ps_3535_);
v___x_3559_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(v_fvarId_3550_, v_args_3534_, v_ps_3535_);
if (v___x_3559_ == 0)
{
lean_dec(v___x_3556_);
v_a_3542_ = v_b_3537_;
goto v___jp_3541_;
}
else
{
if (v___x_3555_ == 0)
{
lean_object* v_borrows_3560_; uint8_t v___x_3561_; 
v_borrows_3560_ = lean_ctor_get(v___x_3556_, 1);
lean_inc_ref(v_borrows_3560_);
lean_dec(v___x_3556_);
v___x_3561_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_3560_, v_fvarId_3550_);
lean_dec_ref(v_borrows_3560_);
if (v___x_3561_ == 0)
{
lean_object* v___y_3562_; uint8_t v___y_3563_; 
lean_inc(v_fvarId_3550_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_3550_, v_b_3537_, v___y_3538_);
v___y_3562_ = _res.v0;
v___y_3563_ = _res.v1;
}
if (v___y_3563_ == 0)
{
v_a_3542_ = v___y_3562_;
goto v___jp_3541_;
}
else
{
lean_dec(v_a_3536_);
lean_dec_ref(v_ps_3535_);
struct lean_results_1 _res = {v___y_3562_, v___y_3563_};
return _res;
}
}
else
{
v_a_3542_ = v_b_3537_;
goto v___jp_3541_;
}
}
else
{
lean_dec(v___x_3556_);
v_a_3542_ = v_b_3537_;
goto v___jp_3541_;
}
}
}
}
}
else
{
v_a_3542_ = v_b_3537_;
goto v___jp_3541_;
}
}
v___jp_3541_:
{
lean_object* v___x_3543_; lean_object* v___x_3544_; 
v___x_3543_ = lean_unsigned_to_nat(1u);
v___x_3544_ = lean_nat_add(v_a_3536_, v___x_3543_);
lean_dec(v_a_3536_);
v_a_3536_ = v___x_3544_;
v_b_3537_ = v_a_3542_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg___boxed(lean_object* v_upperBound_3564_, lean_object* v_args_3565_, lean_object* v_ps_3566_, lean_object* v_a_3567_, lean_object* v_b_3568_, lean_object* v___y_3569_, lean_object* v___y_3570_, lean_object* v___y_3571_){
_start:
{
lean_object* v_res_3572_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(v_upperBound_3564_, v_args_3565_, v_ps_3566_, v_a_3567_, v_b_3568_, v___y_3569_, v___y_3570_);
v_res_3572_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3572_, 0, _res.v0);
}
lean_dec(v___y_3570_);
lean_dec_ref(v___y_3569_);
lean_dec_ref(v_args_3565_);
lean_dec(v_upperBound_3564_);
return v_res_3572_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(lean_object* v_args_3573_, lean_object* v_ps_3574_, lean_object* v_k_3575_, lean_object* v_a_3576_, lean_object* v_a_3577_, lean_object* v_a_3578_, lean_object* v_a_3579_, lean_object* v_a_3580_, lean_object* v_a_3581_){
_start:
{
lean_object* v___x_3583_; lean_object* v___x_3584_; 
v___x_3583_ = lean_unsigned_to_nat(0u);
v___x_3584_ = lean_array_get_size(v_args_3573_);
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(v___x_3584_, v_args_3573_, v_ps_3574_, v___x_3583_, v_k_3575_, v_a_3576_, v_a_3577_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp___boxed(lean_object* v_args_3587_, lean_object* v_ps_3588_, lean_object* v_k_3589_, lean_object* v_a_3590_, lean_object* v_a_3591_, lean_object* v_a_3592_, lean_object* v_a_3593_, lean_object* v_a_3594_, lean_object* v_a_3595_, lean_object* v_a_3596_){
_start:
{
lean_object* v_res_3597_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(v_args_3587_, v_ps_3588_, v_k_3589_, v_a_3590_, v_a_3591_, v_a_3592_, v_a_3593_, v_a_3594_, v_a_3595_);
v_res_3597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3597_, 0, _res.v0);
}
lean_dec(v_a_3595_);
lean_dec_ref(v_a_3594_);
lean_dec(v_a_3593_);
lean_dec_ref(v_a_3592_);
lean_dec(v_a_3591_);
lean_dec_ref(v_a_3590_);
lean_dec_ref(v_args_3587_);
return v_res_3597_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0(lean_object* v_upperBound_3598_, lean_object* v_args_3599_, lean_object* v_ps_3600_, lean_object* v_inst_3601_, lean_object* v_R_3602_, lean_object* v_a_3603_, lean_object* v_b_3604_, lean_object* v_c_3605_, lean_object* v___y_3606_, lean_object* v___y_3607_, lean_object* v___y_3608_, lean_object* v___y_3609_, lean_object* v___y_3610_, lean_object* v___y_3611_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(v_upperBound_3598_, v_args_3599_, v_ps_3600_, v_a_3603_, v_b_3604_, v___y_3606_, v___y_3607_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___boxed(lean_object* v_upperBound_3615_, lean_object* v_args_3616_, lean_object* v_ps_3617_, lean_object* v_inst_3618_, lean_object* v_R_3619_, lean_object* v_a_3620_, lean_object* v_b_3621_, lean_object* v_c_3622_, lean_object* v___y_3623_, lean_object* v___y_3624_, lean_object* v___y_3625_, lean_object* v___y_3626_, lean_object* v___y_3627_, lean_object* v___y_3628_, lean_object* v___y_3629_){
_start:
{
lean_object* v_res_3630_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0(v_upperBound_3615_, v_args_3616_, v_ps_3617_, v_inst_3618_, v_R_3619_, v_a_3620_, v_b_3621_, v_c_3622_, v___y_3623_, v___y_3624_, v___y_3625_, v___y_3626_, v___y_3627_, v___y_3628_);
v_res_3630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3630_, 0, _res.v0);
}
lean_dec(v___y_3628_);
lean_dec_ref(v___y_3627_);
lean_dec(v___y_3626_);
lean_dec_ref(v___y_3625_);
lean_dec(v___y_3624_);
lean_dec_ref(v___y_3623_);
lean_dec_ref(v_args_3616_);
lean_dec(v_upperBound_3615_);
return v_res_3630_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(lean_object* v_fvarId_3631_, lean_object* v_k_3632_, lean_object* v_a_3633_, lean_object* v_a_3634_){
_start:
{
lean_object* v_varMap_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v_borrows_3639_; uint8_t v___x_3640_; lean_object* v___x_3641_; uint8_t v_isPossibleRef_3642_; 
v_varMap_3636_ = lean_ctor_get(v_a_3633_, 3);
v___x_3637_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3636_, v_fvarId_3631_);
v___x_3638_ = lean_st_ref_get(v_a_3634_);
v_borrows_3639_ = lean_ctor_get(v___x_3638_, 1);
lean_inc_ref(v_borrows_3639_);
lean_dec(v___x_3638_);
v___x_3640_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_3639_, v_fvarId_3631_);
lean_dec_ref(v_borrows_3639_);
v___x_3641_ = lean_st_ref_get(v_a_3634_);
v_isPossibleRef_3642_ = lean_ctor_get_uint8(v___x_3637_, sizeof(void*)*2);
lean_dec_ref(v___x_3637_);
if (v_isPossibleRef_3642_ == 0)
{
uint8_t v_tag_3643_; 
lean_dec(v___x_3641_);
lean_dec(v_fvarId_3631_);
v_tag_3643_ = 0;
struct lean_results_1 _res = {v_k_3632_, v_tag_3643_};
return _res;
}
else
{
if (v___x_3640_ == 0)
{
lean_object* v_vars_3644_; uint8_t v___x_3645_; 
v_vars_3644_ = lean_ctor_get(v___x_3641_, 0);
lean_inc_ref(v_vars_3644_);
lean_dec(v___x_3641_);
v___x_3645_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_3644_, v_fvarId_3631_);
lean_dec_ref(v_vars_3644_);
if (v___x_3645_ == 0)
{
return l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_3631_, v_k_3632_, v_a_3633_);
}
else
{
uint8_t v_tag_3648_; 
lean_dec(v_fvarId_3631_);
v_tag_3648_ = 0;
struct lean_results_1 _res = {v_k_3632_, v_tag_3648_};
return _res;
}
}
else
{
uint8_t v_tag_3649_; 
lean_dec(v___x_3641_);
lean_dec(v_fvarId_3631_);
v_tag_3649_ = 0;
struct lean_results_1 _res = {v_k_3632_, v_tag_3649_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg___boxed(lean_object* v_fvarId_3650_, lean_object* v_k_3651_, lean_object* v_a_3652_, lean_object* v_a_3653_, lean_object* v_a_3654_){
_start:
{
lean_object* v_res_3655_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3650_, v_k_3651_, v_a_3652_, v_a_3653_);
v_res_3655_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3655_, 0, _res.v0);
}
lean_dec(v_a_3653_);
lean_dec_ref(v_a_3652_);
return v_res_3655_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded(lean_object* v_fvarId_3656_, lean_object* v_k_3657_, lean_object* v_a_3658_, lean_object* v_a_3659_, lean_object* v_a_3660_, lean_object* v_a_3661_, lean_object* v_a_3662_, lean_object* v_a_3663_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3656_, v_k_3657_, v_a_3658_, v_a_3659_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___boxed(lean_object* v_fvarId_3667_, lean_object* v_k_3668_, lean_object* v_a_3669_, lean_object* v_a_3670_, lean_object* v_a_3671_, lean_object* v_a_3672_, lean_object* v_a_3673_, lean_object* v_a_3674_, lean_object* v_a_3675_){
_start:
{
lean_object* v_res_3676_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded(v_fvarId_3667_, v_k_3668_, v_a_3669_, v_a_3670_, v_a_3671_, v_a_3672_, v_a_3673_, v_a_3674_);
v_res_3676_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3676_, 0, _res.v0);
}
lean_dec(v_a_3674_);
lean_dec_ref(v_a_3673_);
lean_dec(v_a_3672_);
lean_dec_ref(v_a_3671_);
lean_dec(v_a_3670_);
lean_dec_ref(v_a_3669_);
return v_res_3676_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(lean_object* v_a_3677_, lean_object* v_x_3678_){
_start:
{
if (!lean_is_scalar(v_x_3678_))
{
lean_object* v_key_3679_; lean_object* v_value_3680_; lean_object* v_tail_3681_; lean_object* v___x_3683_; uint8_t v_isShared_3684_; uint8_t v_isSharedCheck_3690_; 
v_key_3679_ = lean_ctor_get(v_x_3678_, 0);
v_value_3680_ = lean_ctor_get(v_x_3678_, 1);
v_tail_3681_ = lean_ctor_get(v_x_3678_, 2);
v_isSharedCheck_3690_ = !lean_is_exclusive(v_x_3678_);
if (v_isSharedCheck_3690_ == 0)
{
v___x_3683_ = v_x_3678_;
v_isShared_3684_ = v_isSharedCheck_3690_;
goto v_resetjp_3682_;
}
else
{
lean_inc(v_tail_3681_);
lean_inc(v_value_3680_);
lean_inc(v_key_3679_);
lean_dec(v_x_3678_);
v___x_3683_ = lean_box(0);
v_isShared_3684_ = v_isSharedCheck_3690_;
goto v_resetjp_3682_;
}
v_resetjp_3682_:
{
uint8_t v___x_3685_; 
v___x_3685_ = l_Lean_instBEqFVarId_beq(v_key_3679_, v_a_3677_);
if (v___x_3685_ == 0)
{
lean_object* v___x_3686_; lean_object* v___x_3688_; 
v___x_3686_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3677_, v_tail_3681_);
if (v_isShared_3684_ == 0)
{
lean_ctor_set(v___x_3683_, 2, v___x_3686_);
v___x_3688_ = v___x_3683_;
goto v_reusejp_3687_;
}
else
{
lean_object* v_reuseFailAlloc_3689_; 
v_reuseFailAlloc_3689_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3689_, 0, v_key_3679_);
lean_ctor_set(v_reuseFailAlloc_3689_, 1, v_value_3680_);
lean_ctor_set(v_reuseFailAlloc_3689_, 2, v___x_3686_);
v___x_3688_ = v_reuseFailAlloc_3689_;
goto v_reusejp_3687_;
}
v_reusejp_3687_:
{
return v___x_3688_;
}
}
else
{
lean_del_object(v___x_3683_);
lean_dec(v_value_3680_);
lean_dec(v_key_3679_);
return v_tail_3681_;
}
}
}
else
{
return v_x_3678_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg___boxed(lean_object* v_a_3691_, lean_object* v_x_3692_){
_start:
{
lean_object* v_res_3693_; 
v_res_3693_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3691_, v_x_3692_);
lean_dec(v_a_3691_);
return v_res_3693_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(lean_object* v_m_3694_, lean_object* v_a_3695_){
_start:
{
lean_object* v_size_3696_; lean_object* v_buckets_3697_; lean_object* v___x_3698_; uint64_t v___x_3699_; uint64_t v___x_3700_; uint64_t v___x_3701_; uint64_t v_fold_3702_; uint64_t v___x_3703_; uint64_t v___x_3704_; uint64_t v___x_3705_; size_t v___x_3706_; size_t v___x_3707_; size_t v___x_3708_; size_t v___x_3709_; size_t v___x_3710_; lean_object* v_bkt_3711_; uint8_t v___x_3712_; 
v_size_3696_ = lean_ctor_get(v_m_3694_, 0);
v_buckets_3697_ = lean_ctor_get(v_m_3694_, 1);
v___x_3698_ = lean_array_get_size(v_buckets_3697_);
v___x_3699_ = l_Lean_instHashableFVarId_hash(v_a_3695_);
v___x_3700_ = 32ULL;
v___x_3701_ = lean_uint64_shift_right(v___x_3699_, v___x_3700_);
v_fold_3702_ = lean_uint64_xor(v___x_3699_, v___x_3701_);
v___x_3703_ = 16ULL;
v___x_3704_ = lean_uint64_shift_right(v_fold_3702_, v___x_3703_);
v___x_3705_ = lean_uint64_xor(v_fold_3702_, v___x_3704_);
v___x_3706_ = lean_uint64_to_usize(v___x_3705_);
v___x_3707_ = lean_usize_of_nat(v___x_3698_);
v___x_3708_ = ((size_t)1ULL);
v___x_3709_ = lean_usize_sub(v___x_3707_, v___x_3708_);
v___x_3710_ = lean_usize_land(v___x_3706_, v___x_3709_);
v_bkt_3711_ = lean_array_uget_borrowed(v_buckets_3697_, v___x_3710_);
v___x_3712_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_3695_, v_bkt_3711_);
if (v___x_3712_ == 0)
{
return v_m_3694_;
}
else
{
lean_object* v___x_3714_; uint8_t v_isShared_3715_; uint8_t v_isSharedCheck_3725_; 
lean_inc(v_bkt_3711_);
lean_inc_ref(v_buckets_3697_);
lean_inc(v_size_3696_);
v_isSharedCheck_3725_ = !lean_is_exclusive(v_m_3694_);
if (v_isSharedCheck_3725_ == 0)
{
lean_object* v_unused_3726_; lean_object* v_unused_3727_; 
v_unused_3726_ = lean_ctor_get(v_m_3694_, 1);
lean_dec(v_unused_3726_);
v_unused_3727_ = lean_ctor_get(v_m_3694_, 0);
lean_dec(v_unused_3727_);
v___x_3714_ = v_m_3694_;
v_isShared_3715_ = v_isSharedCheck_3725_;
goto v_resetjp_3713_;
}
else
{
lean_dec(v_m_3694_);
v___x_3714_ = lean_box(0);
v_isShared_3715_ = v_isSharedCheck_3725_;
goto v_resetjp_3713_;
}
v_resetjp_3713_:
{
lean_object* v___x_3716_; lean_object* v_buckets_x27_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; lean_object* v___x_3723_; 
v___x_3716_ = lean_box(0);
v_buckets_x27_3717_ = lean_array_uset(v_buckets_3697_, v___x_3710_, v___x_3716_);
v___x_3718_ = lean_unsigned_to_nat(1u);
v___x_3719_ = lean_nat_sub(v_size_3696_, v___x_3718_);
lean_dec(v_size_3696_);
v___x_3720_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3695_, v_bkt_3711_);
v___x_3721_ = lean_array_uset(v_buckets_x27_3717_, v___x_3710_, v___x_3720_);
if (v_isShared_3715_ == 0)
{
lean_ctor_set(v___x_3714_, 1, v___x_3721_);
lean_ctor_set(v___x_3714_, 0, v___x_3719_);
v___x_3723_ = v___x_3714_;
goto v_reusejp_3722_;
}
else
{
lean_object* v_reuseFailAlloc_3724_; 
v_reuseFailAlloc_3724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3724_, 0, v___x_3719_);
lean_ctor_set(v_reuseFailAlloc_3724_, 1, v___x_3721_);
v___x_3723_ = v_reuseFailAlloc_3724_;
goto v_reusejp_3722_;
}
v_reusejp_3722_:
{
return v___x_3723_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg___boxed(lean_object* v_m_3728_, lean_object* v_a_3729_){
_start:
{
lean_object* v_res_3730_; 
v_res_3730_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_m_3728_, v_a_3729_);
lean_dec(v_a_3729_);
return v_res_3730_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(lean_object* v_as_3731_, size_t v_i_3732_, size_t v_stop_3733_, lean_object* v_b_3734_, lean_object* v___y_3735_, lean_object* v___y_3736_){
_start:
{
uint8_t v___x_3738_; 
v___x_3738_ = lean_usize_dec_eq(v_i_3732_, v_stop_3733_);
if (v___x_3738_ == 0)
{
lean_object* v___x_3739_; lean_object* v_fvarId_3740_; lean_object* v___y_3741_; uint8_t v___y_3742_; 
v___x_3739_ = lean_array_uget_borrowed(v_as_3731_, v_i_3732_);
v_fvarId_3740_ = lean_ctor_get(v___x_3739_, 0);
lean_inc(v_fvarId_3740_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3740_, v_b_3734_, v___y_3735_, v___y_3736_);
v___y_3741_ = _res.v0;
v___y_3742_ = _res.v1;
}
if (v___y_3742_ == 0)
{
lean_object* v___x_3743_; lean_object* v_vars_3744_; lean_object* v_borrows_3745_; lean_object* v___x_3747_; uint8_t v_isShared_3748_; uint8_t v_isSharedCheck_3759_; 
v___x_3743_ = lean_st_ref_take(v___y_3736_);
v_vars_3744_ = lean_ctor_get(v___x_3743_, 0);
v_borrows_3745_ = lean_ctor_get(v___x_3743_, 1);
v_isSharedCheck_3759_ = !lean_is_exclusive(v___x_3743_);
if (v_isSharedCheck_3759_ == 0)
{
v___x_3747_ = v___x_3743_;
v_isShared_3748_ = v_isSharedCheck_3759_;
goto v_resetjp_3746_;
}
else
{
lean_inc(v_borrows_3745_);
lean_inc(v_vars_3744_);
lean_dec(v___x_3743_);
v___x_3747_ = lean_box(0);
v_isShared_3748_ = v_isSharedCheck_3759_;
goto v_resetjp_3746_;
}
v_resetjp_3746_:
{
lean_object* v_vars_3749_; lean_object* v_borrows_3750_; lean_object* v___x_3752_; 
v_vars_3749_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_vars_3744_, v_fvarId_3740_);
v_borrows_3750_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_borrows_3745_, v_fvarId_3740_);
if (v_isShared_3748_ == 0)
{
lean_ctor_set(v___x_3747_, 1, v_borrows_3750_);
lean_ctor_set(v___x_3747_, 0, v_vars_3749_);
v___x_3752_ = v___x_3747_;
goto v_reusejp_3751_;
}
else
{
lean_object* v_reuseFailAlloc_3758_; 
v_reuseFailAlloc_3758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3758_, 0, v_vars_3749_);
lean_ctor_set(v_reuseFailAlloc_3758_, 1, v_borrows_3750_);
v___x_3752_ = v_reuseFailAlloc_3758_;
goto v_reusejp_3751_;
}
v_reusejp_3751_:
{
lean_object* v___x_3753_; size_t v___x_3754_; size_t v___x_3755_; 
v___x_3753_ = lean_st_ref_put(v___y_3736_, v___x_3752_);
v___x_3754_ = ((size_t)1ULL);
v___x_3755_ = lean_usize_add(v_i_3732_, v___x_3754_);
v_i_3732_ = v___x_3755_;
v_b_3734_ = v___y_3741_;
goto _start;
}
}
}
else
{
struct lean_results_1 _res = {v___y_3741_, v___y_3742_};
return _res;
}
}
else
{
uint8_t v_tag_3760_; 
v_tag_3760_ = 0;
struct lean_results_1 _res = {v_b_3734_, v_tag_3760_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg___boxed(lean_object* v_as_3761_, lean_object* v_i_3762_, lean_object* v_stop_3763_, lean_object* v_b_3764_, lean_object* v___y_3765_, lean_object* v___y_3766_, lean_object* v___y_3767_){
_start:
{
size_t v_i_boxed_3768_; size_t v_stop_boxed_3769_; lean_object* v_res_3770_; 
v_i_boxed_3768_ = lean_unbox_usize(v_i_3762_);
lean_dec(v_i_3762_);
v_stop_boxed_3769_ = lean_unbox_usize(v_stop_3763_);
lean_dec(v_stop_3763_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(v_as_3761_, v_i_boxed_3768_, v_stop_boxed_3769_, v_b_3764_, v___y_3765_, v___y_3766_);
v_res_3770_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3770_, 0, _res.v0);
}
lean_dec(v___y_3766_);
lean_dec_ref(v___y_3765_);
lean_dec_ref(v_as_3761_);
return v_res_3770_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(lean_object* v_ps_3771_, lean_object* v_k_3772_, lean_object* v_a_3773_, lean_object* v_a_3774_, lean_object* v_a_3775_, lean_object* v_a_3776_, lean_object* v_a_3777_, lean_object* v_a_3778_){
_start:
{
lean_object* v___x_3780_; lean_object* v___x_3781_; uint8_t v___x_3782_; 
v___x_3780_ = lean_unsigned_to_nat(0u);
v___x_3781_ = lean_array_get_size(v_ps_3771_);
v___x_3782_ = lean_nat_dec_lt(v___x_3780_, v___x_3781_);
if (v___x_3782_ == 0)
{
uint8_t v_tag_3783_; 
v_tag_3783_ = 0;
struct lean_results_1 _res = {v_k_3772_, v_tag_3783_};
return _res;
}
else
{
size_t v___x_3784_; size_t v___x_3785_; 
v___x_3784_ = ((size_t)0ULL);
v___x_3785_ = lean_usize_of_nat(v___x_3781_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(v_ps_3771_, v___x_3784_, v___x_3785_, v_k_3772_, v_a_3773_, v_a_3774_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams___boxed(lean_object* v_ps_3788_, lean_object* v_k_3789_, lean_object* v_a_3790_, lean_object* v_a_3791_, lean_object* v_a_3792_, lean_object* v_a_3793_, lean_object* v_a_3794_, lean_object* v_a_3795_, lean_object* v_a_3796_){
_start:
{
lean_object* v_res_3797_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_ps_3788_, v_k_3789_, v_a_3790_, v_a_3791_, v_a_3792_, v_a_3793_, v_a_3794_, v_a_3795_);
v_res_3797_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3797_, 0, _res.v0);
}
lean_dec(v_a_3795_);
lean_dec_ref(v_a_3794_);
lean_dec(v_a_3793_);
lean_dec_ref(v_a_3792_);
lean_dec(v_a_3791_);
lean_dec_ref(v_a_3790_);
lean_dec_ref(v_ps_3788_);
return v_res_3797_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0(lean_object* v_00_u03b2_3798_, lean_object* v_m_3799_, lean_object* v_a_3800_){
_start:
{
lean_object* v___x_3801_; 
v___x_3801_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_m_3799_, v_a_3800_);
return v___x_3801_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___boxed(lean_object* v_00_u03b2_3802_, lean_object* v_m_3803_, lean_object* v_a_3804_){
_start:
{
lean_object* v_res_3805_; 
v_res_3805_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0(v_00_u03b2_3802_, v_m_3803_, v_a_3804_);
lean_dec(v_a_3804_);
return v_res_3805_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1(lean_object* v_as_3806_, size_t v_i_3807_, size_t v_stop_3808_, lean_object* v_b_3809_, lean_object* v___y_3810_, lean_object* v___y_3811_, lean_object* v___y_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_, lean_object* v___y_3815_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(v_as_3806_, v_i_3807_, v_stop_3808_, v_b_3809_, v___y_3810_, v___y_3811_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___boxed(lean_object* v_as_3819_, lean_object* v_i_3820_, lean_object* v_stop_3821_, lean_object* v_b_3822_, lean_object* v___y_3823_, lean_object* v___y_3824_, lean_object* v___y_3825_, lean_object* v___y_3826_, lean_object* v___y_3827_, lean_object* v___y_3828_, lean_object* v___y_3829_){
_start:
{
size_t v_i_boxed_3830_; size_t v_stop_boxed_3831_; lean_object* v_res_3832_; 
v_i_boxed_3830_ = lean_unbox_usize(v_i_3820_);
lean_dec(v_i_3820_);
v_stop_boxed_3831_ = lean_unbox_usize(v_stop_3821_);
lean_dec(v_stop_3821_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1(v_as_3819_, v_i_boxed_3830_, v_stop_boxed_3831_, v_b_3822_, v___y_3823_, v___y_3824_, v___y_3825_, v___y_3826_, v___y_3827_, v___y_3828_);
v_res_3832_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3832_, 0, _res.v0);
}
lean_dec(v___y_3828_);
lean_dec_ref(v___y_3827_);
lean_dec(v___y_3826_);
lean_dec_ref(v___y_3825_);
lean_dec(v___y_3824_);
lean_dec_ref(v___y_3823_);
lean_dec_ref(v_as_3819_);
return v_res_3832_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0(lean_object* v_00_u03b2_3833_, lean_object* v_a_3834_, lean_object* v_x_3835_){
_start:
{
lean_object* v___x_3836_; 
v___x_3836_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3834_, v_x_3835_);
return v___x_3836_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3837_, lean_object* v_a_3838_, lean_object* v_x_3839_){
_start:
{
lean_object* v_res_3840_; 
v_res_3840_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0(v_00_u03b2_3837_, v_a_3838_, v_x_3839_);
lean_dec(v_a_3838_);
return v_res_3840_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3841_; 
v___x_3841_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_3841_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(lean_object* v_msg_3842_){
_start:
{
lean_object* v___x_3843_; lean_object* v___x_3844_; 
v___x_3843_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0);
v___x_3844_ = lean_panic_fn_borrowed(v___x_3843_, v_msg_3842_);
return v___x_3844_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0(void){
_start:
{
lean_object* v___x_3845_; 
v___x_3845_ = l_Lean_Compiler_LCNF_instInhabitedSignature_default___redArg();
return v___x_3845_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1(lean_object* v_msg_3846_){
_start:
{
lean_object* v___x_3847_; lean_object* v___x_3848_; 
v___x_3847_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0);
v___x_3848_ = lean_panic_fn_borrowed(v___x_3847_, v_msg_3846_);
return v___x_3848_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(lean_object* v_msg_3849_, lean_object* v___y_3850_, lean_object* v___y_3851_, lean_object* v___y_3852_, lean_object* v___y_3853_, lean_object* v___y_3854_, lean_object* v___y_3855_){
_start:
{
lean_object* v___x_3857_; lean_object* v___x_3858_; lean_object* v_toApplicative_3859_; lean_object* v___x_3861_; uint8_t v_isShared_3862_; uint8_t v_isSharedCheck_3922_; 
v___x_3857_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0);
v___x_3858_ = l_StateRefT_x27_instMonad___redArg(v___x_3857_);
v_toApplicative_3859_ = lean_ctor_get(v___x_3858_, 0);
v_isSharedCheck_3922_ = !lean_is_exclusive(v___x_3858_);
if (v_isSharedCheck_3922_ == 0)
{
lean_object* v_unused_3923_; 
v_unused_3923_ = lean_ctor_get(v___x_3858_, 1);
lean_dec(v_unused_3923_);
v___x_3861_ = v___x_3858_;
v_isShared_3862_ = v_isSharedCheck_3922_;
goto v_resetjp_3860_;
}
else
{
lean_inc(v_toApplicative_3859_);
lean_dec(v___x_3858_);
v___x_3861_ = lean_box(0);
v_isShared_3862_ = v_isSharedCheck_3922_;
goto v_resetjp_3860_;
}
v_resetjp_3860_:
{
lean_object* v_toFunctor_3863_; lean_object* v_toSeq_3864_; lean_object* v_toSeqLeft_3865_; lean_object* v_toSeqRight_3866_; lean_object* v___x_3868_; uint8_t v_isShared_3869_; uint8_t v_isSharedCheck_3920_; 
v_toFunctor_3863_ = lean_ctor_get(v_toApplicative_3859_, 0);
v_toSeq_3864_ = lean_ctor_get(v_toApplicative_3859_, 2);
v_toSeqLeft_3865_ = lean_ctor_get(v_toApplicative_3859_, 3);
v_toSeqRight_3866_ = lean_ctor_get(v_toApplicative_3859_, 4);
v_isSharedCheck_3920_ = !lean_is_exclusive(v_toApplicative_3859_);
if (v_isSharedCheck_3920_ == 0)
{
lean_object* v_unused_3921_; 
v_unused_3921_ = lean_ctor_get(v_toApplicative_3859_, 1);
lean_dec(v_unused_3921_);
v___x_3868_ = v_toApplicative_3859_;
v_isShared_3869_ = v_isSharedCheck_3920_;
goto v_resetjp_3867_;
}
else
{
lean_inc(v_toSeqRight_3866_);
lean_inc(v_toSeqLeft_3865_);
lean_inc(v_toSeq_3864_);
lean_inc(v_toFunctor_3863_);
lean_dec(v_toApplicative_3859_);
v___x_3868_ = lean_box(0);
v_isShared_3869_ = v_isSharedCheck_3920_;
goto v_resetjp_3867_;
}
v_resetjp_3867_:
{
lean_object* v___f_3870_; lean_object* v___f_3871_; lean_object* v___f_3872_; lean_object* v___f_3873_; lean_object* v___x_3874_; lean_object* v___f_3875_; lean_object* v___f_3876_; lean_object* v___f_3877_; lean_object* v___x_3879_; 
v___f_3870_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__1));
v___f_3871_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__2));
lean_inc_ref(v_toFunctor_3863_);
v___f_3872_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3872_, 0, v_toFunctor_3863_);
v___f_3873_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3873_, 0, v_toFunctor_3863_);
v___x_3874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3874_, 0, v___f_3872_);
lean_ctor_set(v___x_3874_, 1, v___f_3873_);
v___f_3875_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3875_, 0, v_toSeqRight_3866_);
v___f_3876_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3876_, 0, v_toSeqLeft_3865_);
v___f_3877_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3877_, 0, v_toSeq_3864_);
if (v_isShared_3869_ == 0)
{
lean_ctor_set(v___x_3868_, 4, v___f_3875_);
lean_ctor_set(v___x_3868_, 3, v___f_3876_);
lean_ctor_set(v___x_3868_, 2, v___f_3877_);
lean_ctor_set(v___x_3868_, 1, v___f_3870_);
lean_ctor_set(v___x_3868_, 0, v___x_3874_);
v___x_3879_ = v___x_3868_;
goto v_reusejp_3878_;
}
else
{
lean_object* v_reuseFailAlloc_3919_; 
v_reuseFailAlloc_3919_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3919_, 0, v___x_3874_);
lean_ctor_set(v_reuseFailAlloc_3919_, 1, v___f_3870_);
lean_ctor_set(v_reuseFailAlloc_3919_, 2, v___f_3877_);
lean_ctor_set(v_reuseFailAlloc_3919_, 3, v___f_3876_);
lean_ctor_set(v_reuseFailAlloc_3919_, 4, v___f_3875_);
v___x_3879_ = v_reuseFailAlloc_3919_;
goto v_reusejp_3878_;
}
v_reusejp_3878_:
{
lean_object* v___x_3881_; 
if (v_isShared_3862_ == 0)
{
lean_ctor_set(v___x_3861_, 1, v___f_3871_);
lean_ctor_set(v___x_3861_, 0, v___x_3879_);
v___x_3881_ = v___x_3861_;
goto v_reusejp_3880_;
}
else
{
lean_object* v_reuseFailAlloc_3918_; 
v_reuseFailAlloc_3918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3918_, 0, v___x_3879_);
lean_ctor_set(v_reuseFailAlloc_3918_, 1, v___f_3871_);
v___x_3881_ = v_reuseFailAlloc_3918_;
goto v_reusejp_3880_;
}
v_reusejp_3880_:
{
lean_object* v___x_3882_; lean_object* v_toApplicative_3883_; lean_object* v___x_3885_; uint8_t v_isShared_3886_; uint8_t v_isSharedCheck_3916_; 
v___x_3882_ = l_StateRefT_x27_instMonad___redArg(v___x_3881_);
v_toApplicative_3883_ = lean_ctor_get(v___x_3882_, 0);
v_isSharedCheck_3916_ = !lean_is_exclusive(v___x_3882_);
if (v_isSharedCheck_3916_ == 0)
{
lean_object* v_unused_3917_; 
v_unused_3917_ = lean_ctor_get(v___x_3882_, 1);
lean_dec(v_unused_3917_);
v___x_3885_ = v___x_3882_;
v_isShared_3886_ = v_isSharedCheck_3916_;
goto v_resetjp_3884_;
}
else
{
lean_inc(v_toApplicative_3883_);
lean_dec(v___x_3882_);
v___x_3885_ = lean_box(0);
v_isShared_3886_ = v_isSharedCheck_3916_;
goto v_resetjp_3884_;
}
v_resetjp_3884_:
{
lean_object* v_toFunctor_3887_; lean_object* v_toSeq_3888_; lean_object* v_toSeqLeft_3889_; lean_object* v_toSeqRight_3890_; lean_object* v___x_3892_; uint8_t v_isShared_3893_; uint8_t v_isSharedCheck_3914_; 
v_toFunctor_3887_ = lean_ctor_get(v_toApplicative_3883_, 0);
v_toSeq_3888_ = lean_ctor_get(v_toApplicative_3883_, 2);
v_toSeqLeft_3889_ = lean_ctor_get(v_toApplicative_3883_, 3);
v_toSeqRight_3890_ = lean_ctor_get(v_toApplicative_3883_, 4);
v_isSharedCheck_3914_ = !lean_is_exclusive(v_toApplicative_3883_);
if (v_isSharedCheck_3914_ == 0)
{
lean_object* v_unused_3915_; 
v_unused_3915_ = lean_ctor_get(v_toApplicative_3883_, 1);
lean_dec(v_unused_3915_);
v___x_3892_ = v_toApplicative_3883_;
v_isShared_3893_ = v_isSharedCheck_3914_;
goto v_resetjp_3891_;
}
else
{
lean_inc(v_toSeqRight_3890_);
lean_inc(v_toSeqLeft_3889_);
lean_inc(v_toSeq_3888_);
lean_inc(v_toFunctor_3887_);
lean_dec(v_toApplicative_3883_);
v___x_3892_ = lean_box(0);
v_isShared_3893_ = v_isSharedCheck_3914_;
goto v_resetjp_3891_;
}
v_resetjp_3891_:
{
lean_object* v___f_3894_; lean_object* v___f_3895_; lean_object* v___f_3896_; lean_object* v___f_3897_; lean_object* v___x_3898_; lean_object* v___f_3899_; lean_object* v___f_3900_; lean_object* v___f_3901_; lean_object* v___x_3903_; 
v___f_3894_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__3));
v___f_3895_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__4));
lean_inc_ref(v_toFunctor_3887_);
v___f_3896_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3896_, 0, v_toFunctor_3887_);
v___f_3897_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3897_, 0, v_toFunctor_3887_);
v___x_3898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3898_, 0, v___f_3896_);
lean_ctor_set(v___x_3898_, 1, v___f_3897_);
v___f_3899_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3899_, 0, v_toSeqRight_3890_);
v___f_3900_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3900_, 0, v_toSeqLeft_3889_);
v___f_3901_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3901_, 0, v_toSeq_3888_);
if (v_isShared_3893_ == 0)
{
lean_ctor_set(v___x_3892_, 4, v___f_3899_);
lean_ctor_set(v___x_3892_, 3, v___f_3900_);
lean_ctor_set(v___x_3892_, 2, v___f_3901_);
lean_ctor_set(v___x_3892_, 1, v___f_3894_);
lean_ctor_set(v___x_3892_, 0, v___x_3898_);
v___x_3903_ = v___x_3892_;
goto v_reusejp_3902_;
}
else
{
lean_object* v_reuseFailAlloc_3913_; 
v_reuseFailAlloc_3913_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3913_, 0, v___x_3898_);
lean_ctor_set(v_reuseFailAlloc_3913_, 1, v___f_3894_);
lean_ctor_set(v_reuseFailAlloc_3913_, 2, v___f_3901_);
lean_ctor_set(v_reuseFailAlloc_3913_, 3, v___f_3900_);
lean_ctor_set(v_reuseFailAlloc_3913_, 4, v___f_3899_);
v___x_3903_ = v_reuseFailAlloc_3913_;
goto v_reusejp_3902_;
}
v_reusejp_3902_:
{
lean_object* v___x_3905_; 
if (v_isShared_3886_ == 0)
{
lean_ctor_set(v___x_3885_, 1, v___f_3895_);
lean_ctor_set(v___x_3885_, 0, v___x_3903_);
v___x_3905_ = v___x_3885_;
goto v_reusejp_3904_;
}
else
{
lean_object* v_reuseFailAlloc_3912_; 
v_reuseFailAlloc_3912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3912_, 0, v___x_3903_);
lean_ctor_set(v_reuseFailAlloc_3912_, 1, v___f_3895_);
v___x_3905_ = v_reuseFailAlloc_3912_;
goto v_reusejp_3904_;
}
v_reusejp_3904_:
{
lean_object* v___x_3906_; lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v___f_3909_; lean_object* v___x_13511__overap_3910_; lean_object* v___x_3911_; 
v___x_3906_ = l_StateRefT_x27_instMonad___redArg(v___x_3905_);
v___x_3907_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0);
v___x_3908_ = l_instInhabitedOfMonad___redArg(v___x_3906_, v___x_3907_);
v___f_3909_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3909_, 0, v___x_3908_);
v___x_13511__overap_3910_ = lean_panic_fn_borrowed(v___f_3909_, v_msg_3849_);
lean_dec_ref(v___f_3909_);
lean_inc(v___y_3855_);
lean_inc_ref(v___y_3854_);
lean_inc(v___y_3853_);
lean_inc_ref(v___y_3852_);
lean_inc(v___y_3851_);
lean_inc_ref(v___y_3850_);
v___x_3911_ = lean_apply_7(v___x_13511__overap_3910_, v___y_3850_, v___y_3851_, v___y_3852_, v___y_3853_, v___y_3854_, v___y_3855_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3911_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3911_);
lean_dec_ref(v___x_3911_);
return _res;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2___boxed(lean_object* v_msg_3924_, lean_object* v___y_3925_, lean_object* v___y_3926_, lean_object* v___y_3927_, lean_object* v___y_3928_, lean_object* v___y_3929_, lean_object* v___y_3930_, lean_object* v___y_3931_){
_start:
{
lean_object* v_res_3932_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(v_msg_3924_, v___y_3925_, v___y_3926_, v___y_3927_, v___y_3928_, v___y_3929_, v___y_3930_);
v_res_3932_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3932_, 0, _res.v0);
}
lean_dec(v___y_3930_);
lean_dec_ref(v___y_3929_);
lean_dec(v___y_3928_);
lean_dec_ref(v___y_3927_);
lean_dec(v___y_3926_);
lean_dec_ref(v___y_3925_);
return v_res_3932_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2(void){
_start:
{
lean_object* v___x_3935_; lean_object* v___x_3936_; lean_object* v___x_3937_; lean_object* v___x_3938_; lean_object* v___x_3939_; lean_object* v___x_3940_; 
v___x_3935_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_3936_ = lean_unsigned_to_nat(9u);
v___x_3937_ = lean_unsigned_to_nat(649u);
v___x_3938_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__1));
v___x_3939_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__0));
v___x_3940_ = l_mkPanicMessageWithDecl(v___x_3939_, v___x_3938_, v___x_3937_, v___x_3936_, v___x_3935_);
return v___x_3940_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11(void){
_start:
{
lean_object* v___x_3953_; lean_object* v___x_3954_; lean_object* v___x_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v___x_3958_; 
v___x_3953_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__10));
v___x_3954_ = lean_unsigned_to_nat(14u);
v___x_3955_ = lean_unsigned_to_nat(22u);
v___x_3956_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__9));
v___x_3957_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__8));
v___x_3958_ = l_mkPanicMessageWithDecl(v___x_3957_, v___x_3956_, v___x_3955_, v___x_3954_, v___x_3953_);
return v___x_3958_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13(void){
_start:
{
lean_object* v___x_3960_; lean_object* v___x_3961_; lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; 
v___x_3960_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_3961_ = lean_unsigned_to_nat(22u);
v___x_3962_ = lean_unsigned_to_nat(575u);
v___x_3963_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__12));
v___x_3964_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_3965_ = l_mkPanicMessageWithDecl(v___x_3964_, v___x_3963_, v___x_3962_, v___x_3961_, v___x_3960_);
return v___x_3965_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(lean_object* v_code_3966_, lean_object* v_decl_3967_, lean_object* v_k_3968_, lean_object* v_a_3969_, lean_object* v_a_3970_, lean_object* v_a_3971_, lean_object* v_a_3972_, lean_object* v_a_3973_, lean_object* v_a_3974_){
_start:
{
lean_object* v_fvarId_3976_; lean_object* v_value_3977_; lean_object* v_k_3979_; lean_object* v___y_3980_; lean_object* v___y_3981_; lean_object* v___y_3982_; lean_object* v___y_3983_; lean_object* v___y_3984_; lean_object* v___y_3985_; lean_object* v_k_4004_; lean_object* v___y_4005_; lean_object* v___y_4006_; lean_object* v___y_4007_; lean_object* v___y_4008_; lean_object* v___y_4009_; lean_object* v___y_4010_; lean_object* v___y_4039_; uint8_t v___y_4040_; 
v_fvarId_3976_ = lean_ctor_get(v_decl_3967_, 0);
lean_inc_n(v_fvarId_3976_, 2);
v_value_3977_ = lean_ctor_get(v_decl_3967_, 3);
lean_inc(v_value_3977_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3976_, v_k_3968_, v_a_3969_, v_a_3970_);
v___y_4039_ = _res.v0;
v___y_4040_ = _res.v1;
}
switch(lean_obj_tag(v_value_3977_))
{
case 4:
{
lean_object* v_fvarId_4041_; lean_object* v_args_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; lean_object* v___y_4046_; 
v_fvarId_4041_ = lean_ctor_get(v_value_3977_, 0);
v_args_4042_ = lean_ctor_get(v_value_3977_, 1);
lean_inc(v_fvarId_4041_);
v___x_4043_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4043_, 0, v_fvarId_4041_);
lean_inc_ref(v_args_4042_);
v___x_4044_ = lean_array_push(v_args_4042_, v___x_4043_);
if (lean_ptr_tag(v_code_3966_) == 0)
{
lean_object* v_decl_4049_; lean_object* v_k_4050_; size_t v___x_4051_; size_t v___x_4052_; uint8_t v___x_4053_; 
v_decl_4049_ = lean_ctor_get(v_code_3966_, 0);
v_k_4050_ = lean_ctor_get(v_code_3966_, 1);
v___x_4051_ = lean_ptr_addr(v_k_4050_);
v___x_4052_ = lean_ptr_addr(v___y_4039_);
v___x_4053_ = lean_usize_dec_eq(v___x_4051_, v___x_4052_);
if (v___x_4053_ == 0)
{
lean_object* v___x_4055_; uint8_t v_isShared_4056_; uint8_t v_isSharedCheck_4060_; 
v_isSharedCheck_4060_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4060_ == 0)
{
lean_object* v_unused_4061_; lean_object* v_unused_4062_; 
v_unused_4061_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4061_);
v_unused_4062_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4062_);
v___x_4055_ = v_code_3966_;
v_isShared_4056_ = v_isSharedCheck_4060_;
goto v_resetjp_4054_;
}
else
{
lean_dec(v_code_3966_);
v___x_4055_ = lean_box(0);
v_isShared_4056_ = v_isSharedCheck_4060_;
goto v_resetjp_4054_;
}
v_resetjp_4054_:
{
lean_object* v___x_4058_; 
if (v_isShared_4056_ == 0)
{
lean_ctor_set(v___x_4055_, 1, v___y_4039_);
lean_ctor_set(v___x_4055_, 0, v_decl_3967_);
v___x_4058_ = v___x_4055_;
goto v_reusejp_4057_;
}
else
{
lean_object* v_reuseFailAlloc_4059_; 
v_reuseFailAlloc_4059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4059_, 0, v_decl_3967_);
lean_ctor_set(v_reuseFailAlloc_4059_, 1, v___y_4039_);
v___x_4058_ = v_reuseFailAlloc_4059_;
goto v_reusejp_4057_;
}
v_reusejp_4057_:
{
v___y_4046_ = v___x_4058_;
goto v___jp_4045_;
}
}
}
else
{
size_t v___x_4063_; size_t v___x_4064_; uint8_t v___x_4065_; 
v___x_4063_ = lean_ptr_addr(v_decl_4049_);
v___x_4064_ = lean_ptr_addr(v_decl_3967_);
v___x_4065_ = lean_usize_dec_eq(v___x_4063_, v___x_4064_);
if (v___x_4065_ == 0)
{
lean_object* v___x_4067_; uint8_t v_isShared_4068_; uint8_t v_isSharedCheck_4072_; 
v_isSharedCheck_4072_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4072_ == 0)
{
lean_object* v_unused_4073_; lean_object* v_unused_4074_; 
v_unused_4073_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4073_);
v_unused_4074_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4074_);
v___x_4067_ = v_code_3966_;
v_isShared_4068_ = v_isSharedCheck_4072_;
goto v_resetjp_4066_;
}
else
{
lean_dec(v_code_3966_);
v___x_4067_ = lean_box(0);
v_isShared_4068_ = v_isSharedCheck_4072_;
goto v_resetjp_4066_;
}
v_resetjp_4066_:
{
lean_object* v___x_4070_; 
if (v_isShared_4068_ == 0)
{
lean_ctor_set(v___x_4067_, 1, v___y_4039_);
lean_ctor_set(v___x_4067_, 0, v_decl_3967_);
v___x_4070_ = v___x_4067_;
goto v_reusejp_4069_;
}
else
{
lean_object* v_reuseFailAlloc_4071_; 
v_reuseFailAlloc_4071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4071_, 0, v_decl_3967_);
lean_ctor_set(v_reuseFailAlloc_4071_, 1, v___y_4039_);
v___x_4070_ = v_reuseFailAlloc_4071_;
goto v_reusejp_4069_;
}
v_reusejp_4069_:
{
v___y_4046_ = v___x_4070_;
goto v___jp_4045_;
}
}
}
else
{
lean_dec(v___y_4039_);
lean_dec_ref(v_decl_3967_);
v___y_4046_ = v_code_3966_;
goto v___jp_4045_;
}
}
}
else
{
lean_object* v___x_4075_; lean_object* v___x_4076_; 
lean_dec(v___y_4039_);
lean_dec_ref(v_decl_3967_);
lean_dec_ref(v_code_3966_);
v___x_4075_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4076_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4075_);
v___y_4046_ = v___x_4076_;
goto v___jp_4045_;
}
v___jp_4045_:
{
lean_object* v___y_4047_; uint8_t v___y_4048_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v___x_4044_, v___y_4046_, v_a_3969_, v_a_3970_, v_a_3971_, v_a_3972_, v_a_3973_, v_a_3974_);
v___y_4047_ = _res.v0;
v___y_4048_ = _res.v1;
}
lean_dec_ref(v___x_4044_);
if (v___y_4048_ == 0)
{
v_k_3979_ = v___y_4047_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
else
{
lean_dec_ref_known(v_value_3977_, 2);
lean_dec(v_fvarId_3976_);
struct lean_results_1 _res = {v___y_4047_, v___y_4048_};
return _res;
}
}
}
case 5:
{
lean_object* v_args_4077_; lean_object* v___y_4079_; 
v_args_4077_ = lean_ctor_get(v_value_3977_, 1);
if (lean_ptr_tag(v_code_3966_) == 0)
{
lean_object* v_decl_4082_; lean_object* v_k_4083_; size_t v___x_4084_; size_t v___x_4085_; uint8_t v___x_4086_; 
v_decl_4082_ = lean_ctor_get(v_code_3966_, 0);
v_k_4083_ = lean_ctor_get(v_code_3966_, 1);
v___x_4084_ = lean_ptr_addr(v_k_4083_);
v___x_4085_ = lean_ptr_addr(v___y_4039_);
v___x_4086_ = lean_usize_dec_eq(v___x_4084_, v___x_4085_);
if (v___x_4086_ == 0)
{
lean_object* v___x_4088_; uint8_t v_isShared_4089_; uint8_t v_isSharedCheck_4093_; 
v_isSharedCheck_4093_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4093_ == 0)
{
lean_object* v_unused_4094_; lean_object* v_unused_4095_; 
v_unused_4094_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4094_);
v_unused_4095_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4095_);
v___x_4088_ = v_code_3966_;
v_isShared_4089_ = v_isSharedCheck_4093_;
goto v_resetjp_4087_;
}
else
{
lean_dec(v_code_3966_);
v___x_4088_ = lean_box(0);
v_isShared_4089_ = v_isSharedCheck_4093_;
goto v_resetjp_4087_;
}
v_resetjp_4087_:
{
lean_object* v___x_4091_; 
if (v_isShared_4089_ == 0)
{
lean_ctor_set(v___x_4088_, 1, v___y_4039_);
lean_ctor_set(v___x_4088_, 0, v_decl_3967_);
v___x_4091_ = v___x_4088_;
goto v_reusejp_4090_;
}
else
{
lean_object* v_reuseFailAlloc_4092_; 
v_reuseFailAlloc_4092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4092_, 0, v_decl_3967_);
lean_ctor_set(v_reuseFailAlloc_4092_, 1, v___y_4039_);
v___x_4091_ = v_reuseFailAlloc_4092_;
goto v_reusejp_4090_;
}
v_reusejp_4090_:
{
v___y_4079_ = v___x_4091_;
goto v___jp_4078_;
}
}
}
else
{
size_t v___x_4096_; size_t v___x_4097_; uint8_t v___x_4098_; 
v___x_4096_ = lean_ptr_addr(v_decl_4082_);
v___x_4097_ = lean_ptr_addr(v_decl_3967_);
v___x_4098_ = lean_usize_dec_eq(v___x_4096_, v___x_4097_);
if (v___x_4098_ == 0)
{
lean_object* v___x_4100_; uint8_t v_isShared_4101_; uint8_t v_isSharedCheck_4105_; 
v_isSharedCheck_4105_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4105_ == 0)
{
lean_object* v_unused_4106_; lean_object* v_unused_4107_; 
v_unused_4106_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4106_);
v_unused_4107_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4107_);
v___x_4100_ = v_code_3966_;
v_isShared_4101_ = v_isSharedCheck_4105_;
goto v_resetjp_4099_;
}
else
{
lean_dec(v_code_3966_);
v___x_4100_ = lean_box(0);
v_isShared_4101_ = v_isSharedCheck_4105_;
goto v_resetjp_4099_;
}
v_resetjp_4099_:
{
lean_object* v___x_4103_; 
if (v_isShared_4101_ == 0)
{
lean_ctor_set(v___x_4100_, 1, v___y_4039_);
lean_ctor_set(v___x_4100_, 0, v_decl_3967_);
v___x_4103_ = v___x_4100_;
goto v_reusejp_4102_;
}
else
{
lean_object* v_reuseFailAlloc_4104_; 
v_reuseFailAlloc_4104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4104_, 0, v_decl_3967_);
lean_ctor_set(v_reuseFailAlloc_4104_, 1, v___y_4039_);
v___x_4103_ = v_reuseFailAlloc_4104_;
goto v_reusejp_4102_;
}
v_reusejp_4102_:
{
v___y_4079_ = v___x_4103_;
goto v___jp_4078_;
}
}
}
else
{
lean_dec(v___y_4039_);
lean_dec_ref(v_decl_3967_);
v___y_4079_ = v_code_3966_;
goto v___jp_4078_;
}
}
}
else
{
lean_object* v___x_4108_; lean_object* v___x_4109_; 
lean_dec(v___y_4039_);
lean_dec_ref(v_decl_3967_);
lean_dec_ref(v_code_3966_);
v___x_4108_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4109_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4108_);
v___y_4079_ = v___x_4109_;
goto v___jp_4078_;
}
v___jp_4078_:
{
lean_object* v___y_4080_; uint8_t v___y_4081_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_4077_, v___y_4079_, v_a_3969_, v_a_3970_, v_a_3971_, v_a_3972_, v_a_3973_, v_a_3974_);
v___y_4080_ = _res.v0;
v___y_4081_ = _res.v1;
}
if (v___y_4081_ == 0)
{
v_k_3979_ = v___y_4080_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
else
{
lean_dec_ref_known(v_value_3977_, 2);
lean_dec(v_fvarId_3976_);
struct lean_results_1 _res = {v___y_4080_, v___y_4081_};
return _res;
}
}
}
case 6:
{
lean_object* v_var_4110_; lean_object* v___y_4111_; uint8_t v___y_4112_; lean_object* v___x_4113_; lean_object* v_borrows_4114_; uint8_t v___x_4115_; 
v_var_4110_ = lean_ctor_get(v_value_3977_, 1);
lean_inc(v_var_4110_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_var_4110_, v___y_4039_, v_a_3969_, v_a_3970_);
v___y_4111_ = _res.v0;
v___y_4112_ = _res.v1;
}
v___x_4113_ = lean_st_ref_get(v_a_3970_);
v_borrows_4114_ = lean_ctor_get(v___x_4113_, 1);
lean_inc_ref(v_borrows_4114_);
lean_dec(v___x_4113_);
v___x_4115_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4114_, v_fvarId_3976_);
lean_dec_ref(v_borrows_4114_);
if (v___x_4115_ == 0)
{
lean_object* v_varMap_4116_; lean_object* v___x_4117_; uint8_t v_isDefiniteRef_4118_; uint8_t v_persistent_4119_; lean_object* v___x_4120_; uint8_t v___y_4122_; 
v_varMap_4116_ = lean_ctor_get(v_a_3969_, 3);
v___x_4117_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_4116_, v_fvarId_3976_);
v_isDefiniteRef_4118_ = lean_ctor_get_uint8(v___x_4117_, sizeof(void*)*2 + 1);
v_persistent_4119_ = lean_ctor_get_uint8(v___x_4117_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_4117_);
v___x_4120_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_4118_ == 0)
{
uint8_t v___x_4124_; 
v___x_4124_ = 1;
v___y_4122_ = v___x_4124_;
goto v___jp_4121_;
}
else
{
v___y_4122_ = v___x_4115_;
goto v___jp_4121_;
}
v___jp_4121_:
{
lean_object* v___x_4123_; 
lean_inc(v_fvarId_3976_);
v___x_4123_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_4123_, 0, v_fvarId_3976_);
lean_ctor_set(v___x_4123_, 1, v___x_4120_);
lean_ctor_set(v___x_4123_, 2, v___y_4111_);
lean_ctor_set_uint8(v___x_4123_, sizeof(void*)*3, v___y_4122_);
lean_ctor_set_uint8(v___x_4123_, sizeof(void*)*3 + 1, v_persistent_4119_);
v_k_4004_ = v___x_4123_;
v___y_4005_ = v_a_3969_;
v___y_4006_ = v_a_3970_;
v___y_4007_ = v_a_3971_;
v___y_4008_ = v_a_3972_;
v___y_4009_ = v_a_3973_;
v___y_4010_ = v_a_3974_;
goto v___jp_4003_;
}
}
else
{
v_k_4004_ = v___y_4111_;
v___y_4005_ = v_a_3969_;
v___y_4006_ = v_a_3970_;
v___y_4007_ = v_a_3971_;
v___y_4008_ = v_a_3972_;
v___y_4009_ = v_a_3973_;
v___y_4010_ = v_a_3974_;
goto v___jp_4003_;
}
}
case 7:
{
lean_object* v_var_4125_; lean_object* v___y_4126_; uint8_t v___y_4127_; 
v_var_4125_ = lean_ctor_get(v_value_3977_, 1);
lean_inc(v_var_4125_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_var_4125_, v___y_4039_, v_a_3969_, v_a_3970_);
v___y_4126_ = _res.v0;
v___y_4127_ = _res.v1;
}
if (lean_ptr_tag(v_code_3966_) == 0)
{
lean_object* v_decl_4128_; lean_object* v_k_4129_; size_t v___x_4130_; size_t v___x_4131_; uint8_t v___x_4132_; 
v_decl_4128_ = lean_ctor_get(v_code_3966_, 0);
v_k_4129_ = lean_ctor_get(v_code_3966_, 1);
v___x_4130_ = lean_ptr_addr(v_k_4129_);
v___x_4131_ = lean_ptr_addr(v___y_4126_);
v___x_4132_ = lean_usize_dec_eq(v___x_4130_, v___x_4131_);
if (v___x_4132_ == 0)
{
lean_object* v___x_4134_; uint8_t v_isShared_4135_; uint8_t v_isSharedCheck_4139_; 
v_isSharedCheck_4139_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4139_ == 0)
{
lean_object* v_unused_4140_; lean_object* v_unused_4141_; 
v_unused_4140_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4140_);
v_unused_4141_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4141_);
v___x_4134_ = v_code_3966_;
v_isShared_4135_ = v_isSharedCheck_4139_;
goto v_resetjp_4133_;
}
else
{
lean_dec(v_code_3966_);
v___x_4134_ = lean_box(0);
v_isShared_4135_ = v_isSharedCheck_4139_;
goto v_resetjp_4133_;
}
v_resetjp_4133_:
{
lean_object* v___x_4137_; 
if (v_isShared_4135_ == 0)
{
lean_ctor_set(v___x_4134_, 1, v___y_4126_);
lean_ctor_set(v___x_4134_, 0, v_decl_3967_);
v___x_4137_ = v___x_4134_;
goto v_reusejp_4136_;
}
else
{
lean_object* v_reuseFailAlloc_4138_; 
v_reuseFailAlloc_4138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4138_, 0, v_decl_3967_);
lean_ctor_set(v_reuseFailAlloc_4138_, 1, v___y_4126_);
v___x_4137_ = v_reuseFailAlloc_4138_;
goto v_reusejp_4136_;
}
v_reusejp_4136_:
{
v_k_3979_ = v___x_4137_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
}
}
else
{
size_t v___x_4142_; size_t v___x_4143_; uint8_t v___x_4144_; 
v___x_4142_ = lean_ptr_addr(v_decl_4128_);
v___x_4143_ = lean_ptr_addr(v_decl_3967_);
v___x_4144_ = lean_usize_dec_eq(v___x_4142_, v___x_4143_);
if (v___x_4144_ == 0)
{
lean_object* v___x_4146_; uint8_t v_isShared_4147_; uint8_t v_isSharedCheck_4151_; 
v_isSharedCheck_4151_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4151_ == 0)
{
lean_object* v_unused_4152_; lean_object* v_unused_4153_; 
v_unused_4152_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4152_);
v_unused_4153_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4153_);
v___x_4146_ = v_code_3966_;
v_isShared_4147_ = v_isSharedCheck_4151_;
goto v_resetjp_4145_;
}
else
{
lean_dec(v_code_3966_);
v___x_4146_ = lean_box(0);
v_isShared_4147_ = v_isSharedCheck_4151_;
goto v_resetjp_4145_;
}
v_resetjp_4145_:
{
lean_object* v___x_4149_; 
if (v_isShared_4147_ == 0)
{
lean_ctor_set(v___x_4146_, 1, v___y_4126_);
lean_ctor_set(v___x_4146_, 0, v_decl_3967_);
v___x_4149_ = v___x_4146_;
goto v_reusejp_4148_;
}
else
{
lean_object* v_reuseFailAlloc_4150_; 
v_reuseFailAlloc_4150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4150_, 0, v_decl_3967_);
lean_ctor_set(v_reuseFailAlloc_4150_, 1, v___y_4126_);
v___x_4149_ = v_reuseFailAlloc_4150_;
goto v_reusejp_4148_;
}
v_reusejp_4148_:
{
v_k_3979_ = v___x_4149_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
}
}
else
{
lean_dec(v___y_4126_);
lean_dec_ref(v_decl_3967_);
v_k_3979_ = v_code_3966_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
}
}
else
{
lean_object* v___x_4154_; lean_object* v___x_4155_; 
lean_dec(v___y_4126_);
lean_dec_ref(v_decl_3967_);
lean_dec_ref(v_code_3966_);
v___x_4154_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4155_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4154_);
v_k_3979_ = v___x_4155_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
}
case 8:
{
lean_object* v_var_4156_; lean_object* v___y_4157_; uint8_t v___y_4158_; 
v_var_4156_ = lean_ctor_get(v_value_3977_, 2);
lean_inc(v_var_4156_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_var_4156_, v___y_4039_, v_a_3969_, v_a_3970_);
v___y_4157_ = _res.v0;
v___y_4158_ = _res.v1;
}
if (lean_ptr_tag(v_code_3966_) == 0)
{
lean_object* v_decl_4159_; lean_object* v_k_4160_; size_t v___x_4161_; size_t v___x_4162_; uint8_t v___x_4163_; 
v_decl_4159_ = lean_ctor_get(v_code_3966_, 0);
v_k_4160_ = lean_ctor_get(v_code_3966_, 1);
v___x_4161_ = lean_ptr_addr(v_k_4160_);
v___x_4162_ = lean_ptr_addr(v___y_4157_);
v___x_4163_ = lean_usize_dec_eq(v___x_4161_, v___x_4162_);
if (v___x_4163_ == 0)
{
lean_object* v___x_4165_; uint8_t v_isShared_4166_; uint8_t v_isSharedCheck_4170_; 
v_isSharedCheck_4170_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4170_ == 0)
{
lean_object* v_unused_4171_; lean_object* v_unused_4172_; 
v_unused_4171_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4171_);
v_unused_4172_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4172_);
v___x_4165_ = v_code_3966_;
v_isShared_4166_ = v_isSharedCheck_4170_;
goto v_resetjp_4164_;
}
else
{
lean_dec(v_code_3966_);
v___x_4165_ = lean_box(0);
v_isShared_4166_ = v_isSharedCheck_4170_;
goto v_resetjp_4164_;
}
v_resetjp_4164_:
{
lean_object* v___x_4168_; 
if (v_isShared_4166_ == 0)
{
lean_ctor_set(v___x_4165_, 1, v___y_4157_);
lean_ctor_set(v___x_4165_, 0, v_decl_3967_);
v___x_4168_ = v___x_4165_;
goto v_reusejp_4167_;
}
else
{
lean_object* v_reuseFailAlloc_4169_; 
v_reuseFailAlloc_4169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4169_, 0, v_decl_3967_);
lean_ctor_set(v_reuseFailAlloc_4169_, 1, v___y_4157_);
v___x_4168_ = v_reuseFailAlloc_4169_;
goto v_reusejp_4167_;
}
v_reusejp_4167_:
{
v_k_3979_ = v___x_4168_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
}
}
else
{
size_t v___x_4173_; size_t v___x_4174_; uint8_t v___x_4175_; 
v___x_4173_ = lean_ptr_addr(v_decl_4159_);
v___x_4174_ = lean_ptr_addr(v_decl_3967_);
v___x_4175_ = lean_usize_dec_eq(v___x_4173_, v___x_4174_);
if (v___x_4175_ == 0)
{
lean_object* v___x_4177_; uint8_t v_isShared_4178_; uint8_t v_isSharedCheck_4182_; 
v_isSharedCheck_4182_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4182_ == 0)
{
lean_object* v_unused_4183_; lean_object* v_unused_4184_; 
v_unused_4183_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4183_);
v_unused_4184_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4184_);
v___x_4177_ = v_code_3966_;
v_isShared_4178_ = v_isSharedCheck_4182_;
goto v_resetjp_4176_;
}
else
{
lean_dec(v_code_3966_);
v___x_4177_ = lean_box(0);
v_isShared_4178_ = v_isSharedCheck_4182_;
goto v_resetjp_4176_;
}
v_resetjp_4176_:
{
lean_object* v___x_4180_; 
if (v_isShared_4178_ == 0)
{
lean_ctor_set(v___x_4177_, 1, v___y_4157_);
lean_ctor_set(v___x_4177_, 0, v_decl_3967_);
v___x_4180_ = v___x_4177_;
goto v_reusejp_4179_;
}
else
{
lean_object* v_reuseFailAlloc_4181_; 
v_reuseFailAlloc_4181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4181_, 0, v_decl_3967_);
lean_ctor_set(v_reuseFailAlloc_4181_, 1, v___y_4157_);
v___x_4180_ = v_reuseFailAlloc_4181_;
goto v_reusejp_4179_;
}
v_reusejp_4179_:
{
v_k_3979_ = v___x_4180_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
}
}
else
{
lean_dec(v___y_4157_);
lean_dec_ref(v_decl_3967_);
v_k_3979_ = v_code_3966_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
}
}
else
{
lean_object* v___x_4185_; lean_object* v___x_4186_; 
lean_dec(v___y_4157_);
lean_dec_ref(v_decl_3967_);
lean_dec_ref(v_code_3966_);
v___x_4185_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4186_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4185_);
v_k_3979_ = v___x_4186_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
}
case 9:
{
lean_object* v_fn_4187_; lean_object* v_args_4188_; lean_object* v___y_4190_; lean_object* v___y_4191_; lean_object* v___y_4192_; lean_object* v___y_4193_; lean_object* v___y_4194_; lean_object* v___y_4195_; lean_object* v___y_4196_; lean_object* v___y_4197_; lean_object* v___y_4200_; uint8_t v___y_4201_; 
v_fn_4187_ = lean_ctor_get(v_value_3977_, 0);
v_args_4188_ = lean_ctor_get(v_value_3977_, 1);
lean_inc(v_fn_4187_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_4187_, v_a_3974_);
v___y_4200_ = _res.v0;
v___y_4201_ = _res.v1;
}
if (v___y_4201_ == 0)
{
uint8_t v___x_4202_; lean_object* v___y_4204_; lean_object* v___y_4205_; lean_object* v_value_4206_; lean_object* v___y_4207_; lean_object* v___y_4208_; lean_object* v___y_4209_; lean_object* v___y_4210_; lean_object* v___y_4211_; lean_object* v___y_4212_; lean_object* v___y_4245_; lean_object* v___y_4246_; uint8_t v___y_4247_; lean_object* v___y_4248_; lean_object* v___y_4256_; lean_object* v___y_4257_; uint8_t v___y_4258_; uint8_t v___y_4259_; lean_object* v___y_4260_; lean_object* v___y_4268_; 
v___x_4202_ = 1;
if (!lean_is_scalar(v___y_4200_))
{
lean_object* v_val_4295_; 
v_val_4295_ = lean_ctor_get(v___y_4200_, 0);
lean_inc(v_val_4295_);
lean_dec_ref_known(v___y_4200_, 1);
v___y_4268_ = v_val_4295_;
goto v___jp_4267_;
}
else
{
lean_object* v___x_4293_; lean_object* v___x_4294_; 
v___x_4293_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11);
v___x_4294_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1(v___x_4293_);
v___y_4268_ = v___x_4294_;
goto v___jp_4267_;
}
v___jp_4203_:
{
lean_object* v___y_4213_; uint8_t v___y_4214_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_4202_, v_decl_3967_, v_value_4206_, v___y_4210_);
v___y_4213_ = _res.v0;
v___y_4214_ = _res.v1;
}
if (v___y_4214_ == 0)
{
if (lean_ptr_tag(v_code_3966_) == 0)
{
lean_object* v_decl_4215_; lean_object* v_k_4216_; size_t v___x_4217_; size_t v___x_4218_; uint8_t v___x_4219_; 
v_decl_4215_ = lean_ctor_get(v_code_3966_, 0);
v_k_4216_ = lean_ctor_get(v_code_3966_, 1);
v___x_4217_ = lean_ptr_addr(v_k_4216_);
v___x_4218_ = lean_ptr_addr(v___y_4205_);
v___x_4219_ = lean_usize_dec_eq(v___x_4217_, v___x_4218_);
if (v___x_4219_ == 0)
{
lean_object* v___x_4221_; uint8_t v_isShared_4222_; uint8_t v_isSharedCheck_4226_; 
v_isSharedCheck_4226_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4226_ == 0)
{
lean_object* v_unused_4227_; lean_object* v_unused_4228_; 
v_unused_4227_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4227_);
v_unused_4228_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4228_);
v___x_4221_ = v_code_3966_;
v_isShared_4222_ = v_isSharedCheck_4226_;
goto v_resetjp_4220_;
}
else
{
lean_dec(v_code_3966_);
v___x_4221_ = lean_box(0);
v_isShared_4222_ = v_isSharedCheck_4226_;
goto v_resetjp_4220_;
}
v_resetjp_4220_:
{
lean_object* v___x_4224_; 
if (v_isShared_4222_ == 0)
{
lean_ctor_set(v___x_4221_, 1, v___y_4205_);
lean_ctor_set(v___x_4221_, 0, v___y_4213_);
v___x_4224_ = v___x_4221_;
goto v_reusejp_4223_;
}
else
{
lean_object* v_reuseFailAlloc_4225_; 
v_reuseFailAlloc_4225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4225_, 0, v___y_4213_);
lean_ctor_set(v_reuseFailAlloc_4225_, 1, v___y_4205_);
v___x_4224_ = v_reuseFailAlloc_4225_;
goto v_reusejp_4223_;
}
v_reusejp_4223_:
{
v___y_4190_ = v___y_4211_;
v___y_4191_ = v___y_4207_;
v___y_4192_ = v___y_4208_;
v___y_4193_ = v___y_4204_;
v___y_4194_ = v___y_4209_;
v___y_4195_ = v___y_4210_;
v___y_4196_ = v___y_4212_;
v___y_4197_ = v___x_4224_;
goto v___jp_4189_;
}
}
}
else
{
size_t v___x_4229_; size_t v___x_4230_; uint8_t v___x_4231_; 
v___x_4229_ = lean_ptr_addr(v_decl_4215_);
v___x_4230_ = lean_ptr_addr(v___y_4213_);
v___x_4231_ = lean_usize_dec_eq(v___x_4229_, v___x_4230_);
if (v___x_4231_ == 0)
{
lean_object* v___x_4233_; uint8_t v_isShared_4234_; uint8_t v_isSharedCheck_4238_; 
v_isSharedCheck_4238_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4238_ == 0)
{
lean_object* v_unused_4239_; lean_object* v_unused_4240_; 
v_unused_4239_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4239_);
v_unused_4240_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4240_);
v___x_4233_ = v_code_3966_;
v_isShared_4234_ = v_isSharedCheck_4238_;
goto v_resetjp_4232_;
}
else
{
lean_dec(v_code_3966_);
v___x_4233_ = lean_box(0);
v_isShared_4234_ = v_isSharedCheck_4238_;
goto v_resetjp_4232_;
}
v_resetjp_4232_:
{
lean_object* v___x_4236_; 
if (v_isShared_4234_ == 0)
{
lean_ctor_set(v___x_4233_, 1, v___y_4205_);
lean_ctor_set(v___x_4233_, 0, v___y_4213_);
v___x_4236_ = v___x_4233_;
goto v_reusejp_4235_;
}
else
{
lean_object* v_reuseFailAlloc_4237_; 
v_reuseFailAlloc_4237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4237_, 0, v___y_4213_);
lean_ctor_set(v_reuseFailAlloc_4237_, 1, v___y_4205_);
v___x_4236_ = v_reuseFailAlloc_4237_;
goto v_reusejp_4235_;
}
v_reusejp_4235_:
{
v___y_4190_ = v___y_4211_;
v___y_4191_ = v___y_4207_;
v___y_4192_ = v___y_4208_;
v___y_4193_ = v___y_4204_;
v___y_4194_ = v___y_4209_;
v___y_4195_ = v___y_4210_;
v___y_4196_ = v___y_4212_;
v___y_4197_ = v___x_4236_;
goto v___jp_4189_;
}
}
}
else
{
lean_dec(v___y_4213_);
lean_dec_ref(v___y_4205_);
v___y_4190_ = v___y_4211_;
v___y_4191_ = v___y_4207_;
v___y_4192_ = v___y_4208_;
v___y_4193_ = v___y_4204_;
v___y_4194_ = v___y_4209_;
v___y_4195_ = v___y_4210_;
v___y_4196_ = v___y_4212_;
v___y_4197_ = v_code_3966_;
goto v___jp_4189_;
}
}
}
else
{
lean_object* v___x_4241_; lean_object* v___x_4242_; 
lean_dec(v___y_4213_);
lean_dec_ref(v___y_4205_);
lean_dec_ref(v_code_3966_);
v___x_4241_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4242_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4241_);
v___y_4190_ = v___y_4211_;
v___y_4191_ = v___y_4207_;
v___y_4192_ = v___y_4208_;
v___y_4193_ = v___y_4204_;
v___y_4194_ = v___y_4209_;
v___y_4195_ = v___y_4210_;
v___y_4196_ = v___y_4212_;
v___y_4197_ = v___x_4242_;
goto v___jp_4189_;
}
}
else
{
uint8_t v_tag_4243_; 
lean_dec_ref(v___y_4205_);
lean_dec_ref(v___y_4204_);
lean_dec_ref_known(v_value_3977_, 2);
lean_dec(v_fvarId_3976_);
lean_dec_ref(v_code_3966_);
v_tag_4243_ = 1;
struct lean_results_1 _res = {v___y_4213_, v_tag_4243_};
return _res;
}
}
v___jp_4244_:
{
lean_object* v___x_4249_; lean_object* v___x_4250_; uint8_t v___x_4251_; 
v___x_4249_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__3));
lean_inc_ref(v___y_4245_);
v___x_4250_ = l_Lean_Name_mkStr2(v___y_4245_, v___x_4249_);
v___x_4251_ = lean_name_eq(v_fn_4187_, v___x_4250_);
lean_dec(v___x_4250_);
if (v___x_4251_ == 0)
{
lean_inc_ref(v_value_3977_);
v___y_4204_ = v___y_4246_;
v___y_4205_ = v___y_4248_;
v_value_4206_ = v_value_3977_;
v___y_4207_ = v_a_3969_;
v___y_4208_ = v_a_3970_;
v___y_4209_ = v_a_3971_;
v___y_4210_ = v_a_3972_;
v___y_4211_ = v_a_3973_;
v___y_4212_ = v_a_3974_;
goto v___jp_4203_;
}
else
{
if (v___y_4247_ == 0)
{
lean_inc_ref(v_value_3977_);
v___y_4204_ = v___y_4246_;
v___y_4205_ = v___y_4248_;
v_value_4206_ = v_value_3977_;
v___y_4207_ = v_a_3969_;
v___y_4208_ = v_a_3970_;
v___y_4209_ = v_a_3971_;
v___y_4210_ = v_a_3972_;
v___y_4211_ = v_a_3973_;
v___y_4212_ = v_a_3974_;
goto v___jp_4203_;
}
else
{
lean_object* v___x_4252_; lean_object* v___x_4253_; lean_object* v___x_4254_; 
v___x_4252_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__3));
lean_inc_ref(v___y_4245_);
v___x_4253_ = l_Lean_Name_mkStr2(v___y_4245_, v___x_4252_);
lean_inc_ref(v_args_4188_);
v___x_4254_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_4254_, 0, v___x_4253_);
lean_ctor_set(v___x_4254_, 1, v_args_4188_);
v___y_4204_ = v___y_4246_;
v___y_4205_ = v___y_4248_;
v_value_4206_ = v___x_4254_;
v___y_4207_ = v_a_3969_;
v___y_4208_ = v_a_3970_;
v___y_4209_ = v_a_3971_;
v___y_4210_ = v_a_3972_;
v___y_4211_ = v_a_3973_;
v___y_4212_ = v_a_3974_;
goto v___jp_4203_;
}
}
}
v___jp_4255_:
{
lean_object* v___x_4261_; lean_object* v___x_4262_; uint8_t v___x_4263_; 
v___x_4261_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__2));
lean_inc_ref(v___y_4256_);
v___x_4262_ = l_Lean_Name_mkStr2(v___y_4256_, v___x_4261_);
v___x_4263_ = lean_name_eq(v_fn_4187_, v___x_4262_);
lean_dec(v___x_4262_);
if (v___x_4263_ == 0)
{
v___y_4245_ = v___y_4256_;
v___y_4246_ = v___y_4257_;
v___y_4247_ = v___y_4259_;
v___y_4248_ = v___y_4260_;
goto v___jp_4244_;
}
else
{
if (v___y_4258_ == 0)
{
v___y_4245_ = v___y_4256_;
v___y_4246_ = v___y_4257_;
v___y_4247_ = v___y_4259_;
v___y_4248_ = v___y_4260_;
goto v___jp_4244_;
}
else
{
lean_object* v___x_4264_; lean_object* v___x_4265_; lean_object* v___x_4266_; 
v___x_4264_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__4));
lean_inc_ref(v___y_4256_);
v___x_4265_ = l_Lean_Name_mkStr2(v___y_4256_, v___x_4264_);
lean_inc_ref(v_args_4188_);
v___x_4266_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_4266_, 0, v___x_4265_);
lean_ctor_set(v___x_4266_, 1, v_args_4188_);
v___y_4204_ = v___y_4257_;
v___y_4205_ = v___y_4260_;
v_value_4206_ = v___x_4266_;
v___y_4207_ = v_a_3969_;
v___y_4208_ = v_a_3970_;
v___y_4209_ = v_a_3971_;
v___y_4210_ = v_a_3972_;
v___y_4211_ = v_a_3973_;
v___y_4212_ = v_a_3974_;
goto v___jp_4203_;
}
}
}
v___jp_4267_:
{
lean_object* v_params_4269_; lean_object* v___y_4270_; uint8_t v___y_4271_; 
v_params_4269_ = lean_ctor_get(v___y_4268_, 3);
lean_inc_ref_n(v_params_4269_, 2);
lean_dec_ref(v___y_4268_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(v_args_4188_, v_params_4269_, v___y_4039_, v_a_3969_, v_a_3970_, v_a_3971_, v_a_3972_, v_a_3973_, v_a_3974_);
v___y_4270_ = _res.v0;
v___y_4271_ = _res.v1;
}
if (v___y_4271_ == 0)
{
lean_object* v___x_4272_; lean_object* v_borrows_4273_; uint8_t v___x_4274_; lean_object* v___x_4275_; lean_object* v_borrows_4276_; uint8_t v___x_4277_; lean_object* v___x_4278_; lean_object* v_borrows_4279_; lean_object* v___x_4281_; uint8_t v_isShared_4282_; uint8_t v_isSharedCheck_4291_; 
v___x_4272_ = lean_st_ref_get(v_a_3970_);
v_borrows_4273_ = lean_ctor_get(v___x_4272_, 1);
lean_inc_ref(v_borrows_4273_);
lean_dec(v___x_4272_);
v___x_4274_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4273_, v_fvarId_3976_);
lean_dec_ref(v_borrows_4273_);
v___x_4275_ = lean_st_ref_get(v_a_3970_);
v_borrows_4276_ = lean_ctor_get(v___x_4275_, 1);
lean_inc_ref(v_borrows_4276_);
lean_dec(v___x_4275_);
v___x_4277_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4276_, v_fvarId_3976_);
lean_dec_ref(v_borrows_4276_);
v___x_4278_ = lean_st_ref_get(v_a_3970_);
v_borrows_4279_ = lean_ctor_get(v___x_4278_, 1);
v_isSharedCheck_4291_ = !lean_is_exclusive(v___x_4278_);
if (v_isSharedCheck_4291_ == 0)
{
lean_object* v_unused_4292_; 
v_unused_4292_ = lean_ctor_get(v___x_4278_, 0);
lean_dec(v_unused_4292_);
v___x_4281_ = v___x_4278_;
v_isShared_4282_ = v_isSharedCheck_4291_;
goto v_resetjp_4280_;
}
else
{
lean_inc(v_borrows_4279_);
lean_dec(v___x_4278_);
v___x_4281_ = lean_box(0);
v_isShared_4282_ = v_isSharedCheck_4291_;
goto v_resetjp_4280_;
}
v_resetjp_4280_:
{
uint8_t v___x_4283_; lean_object* v___x_4284_; lean_object* v___x_4285_; uint8_t v___x_4286_; 
v___x_4283_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4279_, v_fvarId_3976_);
lean_dec_ref(v_borrows_4279_);
v___x_4284_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__0));
v___x_4285_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__5));
v___x_4286_ = lean_name_eq(v_fn_4187_, v___x_4285_);
if (v___x_4286_ == 0)
{
lean_del_object(v___x_4281_);
v___y_4256_ = v___x_4284_;
v___y_4257_ = v_params_4269_;
v___y_4258_ = v___x_4277_;
v___y_4259_ = v___x_4283_;
v___y_4260_ = v___y_4270_;
goto v___jp_4255_;
}
else
{
if (v___x_4274_ == 0)
{
lean_del_object(v___x_4281_);
v___y_4256_ = v___x_4284_;
v___y_4257_ = v_params_4269_;
v___y_4258_ = v___x_4277_;
v___y_4259_ = v___x_4283_;
v___y_4260_ = v___y_4270_;
goto v___jp_4255_;
}
else
{
lean_object* v___x_4287_; lean_object* v___x_4289_; 
v___x_4287_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__7));
lean_inc_ref(v_args_4188_);
if (v_isShared_4282_ == 0)
{
lean_ctor_set_tag(v___x_4281_, 9);
lean_ctor_set(v___x_4281_, 1, v_args_4188_);
lean_ctor_set(v___x_4281_, 0, v___x_4287_);
v___x_4289_ = v___x_4281_;
goto v_reusejp_4288_;
}
else
{
lean_object* v_reuseFailAlloc_4290_; 
v_reuseFailAlloc_4290_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4290_, 0, v___x_4287_);
lean_ctor_set(v_reuseFailAlloc_4290_, 1, v_args_4188_);
v___x_4289_ = v_reuseFailAlloc_4290_;
goto v_reusejp_4288_;
}
v_reusejp_4288_:
{
v___y_4204_ = v_params_4269_;
v___y_4205_ = v___y_4270_;
v_value_4206_ = v___x_4289_;
v___y_4207_ = v_a_3969_;
v___y_4208_ = v_a_3970_;
v___y_4209_ = v_a_3971_;
v___y_4210_ = v_a_3972_;
v___y_4211_ = v_a_3973_;
v___y_4212_ = v_a_3974_;
goto v___jp_4203_;
}
}
}
}
}
else
{
lean_dec_ref(v_params_4269_);
lean_dec_ref_known(v_value_3977_, 2);
lean_dec(v_fvarId_3976_);
lean_dec_ref(v_decl_3967_);
lean_dec_ref(v_code_3966_);
struct lean_results_1 _res = {v___y_4270_, v___y_4271_};
return _res;
}
}
}
else
{
uint8_t v_tag_4296_; 
lean_dec_ref_known(v_value_3977_, 2);
lean_dec(v___y_4039_);
lean_dec(v_fvarId_3976_);
lean_dec_ref(v_decl_3967_);
lean_dec_ref(v_code_3966_);
v_tag_4296_ = 1;
struct lean_results_1 _res = {v___y_4200_, v_tag_4296_};
return _res;
}
v___jp_4189_:
{
lean_object* v___y_4198_; uint8_t v___y_4199_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_4188_, v___y_4193_, v___y_4197_, v___y_4191_, v___y_4192_, v___y_4194_, v___y_4195_, v___y_4190_, v___y_4196_);
v___y_4198_ = _res.v0;
v___y_4199_ = _res.v1;
}
if (v___y_4199_ == 0)
{
v_k_3979_ = v___y_4198_;
v___y_3980_ = v___y_4191_;
v___y_3981_ = v___y_4192_;
v___y_3982_ = v___y_4194_;
v___y_3983_ = v___y_4195_;
v___y_3984_ = v___y_4190_;
v___y_3985_ = v___y_4196_;
goto v___jp_3978_;
}
else
{
lean_dec_ref_known(v_value_3977_, 2);
lean_dec(v_fvarId_3976_);
struct lean_results_1 _res = {v___y_4198_, v___y_4199_};
return _res;
}
}
}
case 10:
{
lean_object* v_args_4297_; lean_object* v___y_4299_; 
v_args_4297_ = lean_ctor_get(v_value_3977_, 1);
if (lean_ptr_tag(v_code_3966_) == 0)
{
lean_object* v_decl_4302_; lean_object* v_k_4303_; size_t v___x_4304_; size_t v___x_4305_; uint8_t v___x_4306_; 
v_decl_4302_ = lean_ctor_get(v_code_3966_, 0);
v_k_4303_ = lean_ctor_get(v_code_3966_, 1);
v___x_4304_ = lean_ptr_addr(v_k_4303_);
v___x_4305_ = lean_ptr_addr(v___y_4039_);
v___x_4306_ = lean_usize_dec_eq(v___x_4304_, v___x_4305_);
if (v___x_4306_ == 0)
{
lean_object* v___x_4308_; uint8_t v_isShared_4309_; uint8_t v_isSharedCheck_4313_; 
v_isSharedCheck_4313_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4313_ == 0)
{
lean_object* v_unused_4314_; lean_object* v_unused_4315_; 
v_unused_4314_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4314_);
v_unused_4315_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4315_);
v___x_4308_ = v_code_3966_;
v_isShared_4309_ = v_isSharedCheck_4313_;
goto v_resetjp_4307_;
}
else
{
lean_dec(v_code_3966_);
v___x_4308_ = lean_box(0);
v_isShared_4309_ = v_isSharedCheck_4313_;
goto v_resetjp_4307_;
}
v_resetjp_4307_:
{
lean_object* v___x_4311_; 
if (v_isShared_4309_ == 0)
{
lean_ctor_set(v___x_4308_, 1, v___y_4039_);
lean_ctor_set(v___x_4308_, 0, v_decl_3967_);
v___x_4311_ = v___x_4308_;
goto v_reusejp_4310_;
}
else
{
lean_object* v_reuseFailAlloc_4312_; 
v_reuseFailAlloc_4312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4312_, 0, v_decl_3967_);
lean_ctor_set(v_reuseFailAlloc_4312_, 1, v___y_4039_);
v___x_4311_ = v_reuseFailAlloc_4312_;
goto v_reusejp_4310_;
}
v_reusejp_4310_:
{
v___y_4299_ = v___x_4311_;
goto v___jp_4298_;
}
}
}
else
{
size_t v___x_4316_; size_t v___x_4317_; uint8_t v___x_4318_; 
v___x_4316_ = lean_ptr_addr(v_decl_4302_);
v___x_4317_ = lean_ptr_addr(v_decl_3967_);
v___x_4318_ = lean_usize_dec_eq(v___x_4316_, v___x_4317_);
if (v___x_4318_ == 0)
{
lean_object* v___x_4320_; uint8_t v_isShared_4321_; uint8_t v_isSharedCheck_4325_; 
v_isSharedCheck_4325_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4325_ == 0)
{
lean_object* v_unused_4326_; lean_object* v_unused_4327_; 
v_unused_4326_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4326_);
v_unused_4327_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4327_);
v___x_4320_ = v_code_3966_;
v_isShared_4321_ = v_isSharedCheck_4325_;
goto v_resetjp_4319_;
}
else
{
lean_dec(v_code_3966_);
v___x_4320_ = lean_box(0);
v_isShared_4321_ = v_isSharedCheck_4325_;
goto v_resetjp_4319_;
}
v_resetjp_4319_:
{
lean_object* v___x_4323_; 
if (v_isShared_4321_ == 0)
{
lean_ctor_set(v___x_4320_, 1, v___y_4039_);
lean_ctor_set(v___x_4320_, 0, v_decl_3967_);
v___x_4323_ = v___x_4320_;
goto v_reusejp_4322_;
}
else
{
lean_object* v_reuseFailAlloc_4324_; 
v_reuseFailAlloc_4324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4324_, 0, v_decl_3967_);
lean_ctor_set(v_reuseFailAlloc_4324_, 1, v___y_4039_);
v___x_4323_ = v_reuseFailAlloc_4324_;
goto v_reusejp_4322_;
}
v_reusejp_4322_:
{
v___y_4299_ = v___x_4323_;
goto v___jp_4298_;
}
}
}
else
{
lean_dec(v___y_4039_);
lean_dec_ref(v_decl_3967_);
v___y_4299_ = v_code_3966_;
goto v___jp_4298_;
}
}
}
else
{
lean_object* v___x_4328_; lean_object* v___x_4329_; 
lean_dec(v___y_4039_);
lean_dec_ref(v_decl_3967_);
lean_dec_ref(v_code_3966_);
v___x_4328_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4329_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4328_);
v___y_4299_ = v___x_4329_;
goto v___jp_4298_;
}
v___jp_4298_:
{
lean_object* v___y_4300_; uint8_t v___y_4301_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_4297_, v___y_4299_, v_a_3969_, v_a_3970_, v_a_3971_, v_a_3972_, v_a_3973_, v_a_3974_);
v___y_4300_ = _res.v0;
v___y_4301_ = _res.v1;
}
if (v___y_4301_ == 0)
{
v_k_3979_ = v___y_4300_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
else
{
lean_dec_ref_known(v_value_3977_, 2);
lean_dec(v_fvarId_3976_);
struct lean_results_1 _res = {v___y_4300_, v___y_4301_};
return _res;
}
}
}
case 12:
{
lean_object* v_args_4330_; lean_object* v___y_4332_; 
v_args_4330_ = lean_ctor_get(v_value_3977_, 2);
if (lean_ptr_tag(v_code_3966_) == 0)
{
lean_object* v_decl_4335_; lean_object* v_k_4336_; size_t v___x_4337_; size_t v___x_4338_; uint8_t v___x_4339_; 
v_decl_4335_ = lean_ctor_get(v_code_3966_, 0);
v_k_4336_ = lean_ctor_get(v_code_3966_, 1);
v___x_4337_ = lean_ptr_addr(v_k_4336_);
v___x_4338_ = lean_ptr_addr(v___y_4039_);
v___x_4339_ = lean_usize_dec_eq(v___x_4337_, v___x_4338_);
if (v___x_4339_ == 0)
{
lean_object* v___x_4341_; uint8_t v_isShared_4342_; uint8_t v_isSharedCheck_4346_; 
v_isSharedCheck_4346_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4346_ == 0)
{
lean_object* v_unused_4347_; lean_object* v_unused_4348_; 
v_unused_4347_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4347_);
v_unused_4348_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4348_);
v___x_4341_ = v_code_3966_;
v_isShared_4342_ = v_isSharedCheck_4346_;
goto v_resetjp_4340_;
}
else
{
lean_dec(v_code_3966_);
v___x_4341_ = lean_box(0);
v_isShared_4342_ = v_isSharedCheck_4346_;
goto v_resetjp_4340_;
}
v_resetjp_4340_:
{
lean_object* v___x_4344_; 
if (v_isShared_4342_ == 0)
{
lean_ctor_set(v___x_4341_, 1, v___y_4039_);
lean_ctor_set(v___x_4341_, 0, v_decl_3967_);
v___x_4344_ = v___x_4341_;
goto v_reusejp_4343_;
}
else
{
lean_object* v_reuseFailAlloc_4345_; 
v_reuseFailAlloc_4345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4345_, 0, v_decl_3967_);
lean_ctor_set(v_reuseFailAlloc_4345_, 1, v___y_4039_);
v___x_4344_ = v_reuseFailAlloc_4345_;
goto v_reusejp_4343_;
}
v_reusejp_4343_:
{
v___y_4332_ = v___x_4344_;
goto v___jp_4331_;
}
}
}
else
{
size_t v___x_4349_; size_t v___x_4350_; uint8_t v___x_4351_; 
v___x_4349_ = lean_ptr_addr(v_decl_4335_);
v___x_4350_ = lean_ptr_addr(v_decl_3967_);
v___x_4351_ = lean_usize_dec_eq(v___x_4349_, v___x_4350_);
if (v___x_4351_ == 0)
{
lean_object* v___x_4353_; uint8_t v_isShared_4354_; uint8_t v_isSharedCheck_4358_; 
v_isSharedCheck_4358_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4358_ == 0)
{
lean_object* v_unused_4359_; lean_object* v_unused_4360_; 
v_unused_4359_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4359_);
v_unused_4360_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4360_);
v___x_4353_ = v_code_3966_;
v_isShared_4354_ = v_isSharedCheck_4358_;
goto v_resetjp_4352_;
}
else
{
lean_dec(v_code_3966_);
v___x_4353_ = lean_box(0);
v_isShared_4354_ = v_isSharedCheck_4358_;
goto v_resetjp_4352_;
}
v_resetjp_4352_:
{
lean_object* v___x_4356_; 
if (v_isShared_4354_ == 0)
{
lean_ctor_set(v___x_4353_, 1, v___y_4039_);
lean_ctor_set(v___x_4353_, 0, v_decl_3967_);
v___x_4356_ = v___x_4353_;
goto v_reusejp_4355_;
}
else
{
lean_object* v_reuseFailAlloc_4357_; 
v_reuseFailAlloc_4357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4357_, 0, v_decl_3967_);
lean_ctor_set(v_reuseFailAlloc_4357_, 1, v___y_4039_);
v___x_4356_ = v_reuseFailAlloc_4357_;
goto v_reusejp_4355_;
}
v_reusejp_4355_:
{
v___y_4332_ = v___x_4356_;
goto v___jp_4331_;
}
}
}
else
{
lean_dec(v___y_4039_);
lean_dec_ref(v_decl_3967_);
v___y_4332_ = v_code_3966_;
goto v___jp_4331_;
}
}
}
else
{
lean_object* v___x_4361_; lean_object* v___x_4362_; 
lean_dec(v___y_4039_);
lean_dec_ref(v_decl_3967_);
lean_dec_ref(v_code_3966_);
v___x_4361_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4362_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4361_);
v___y_4332_ = v___x_4362_;
goto v___jp_4331_;
}
v___jp_4331_:
{
lean_object* v___y_4333_; uint8_t v___y_4334_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_4330_, v___y_4332_, v_a_3969_, v_a_3970_, v_a_3971_, v_a_3972_, v_a_3973_, v_a_3974_);
v___y_4333_ = _res.v0;
v___y_4334_ = _res.v1;
}
if (v___y_4334_ == 0)
{
v_k_3979_ = v___y_4333_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
else
{
lean_dec_ref_known(v_value_3977_, 3);
lean_dec(v_fvarId_3976_);
struct lean_results_1 _res = {v___y_4333_, v___y_4334_};
return _res;
}
}
}
case 14:
{
lean_object* v_fvarId_4363_; lean_object* v___y_4364_; uint8_t v___y_4365_; 
v_fvarId_4363_ = lean_ctor_get(v_value_3977_, 0);
lean_inc(v_fvarId_4363_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_4363_, v___y_4039_, v_a_3969_, v_a_3970_);
v___y_4364_ = _res.v0;
v___y_4365_ = _res.v1;
}
if (lean_ptr_tag(v_code_3966_) == 0)
{
lean_object* v_decl_4366_; lean_object* v_k_4367_; size_t v___x_4368_; size_t v___x_4369_; uint8_t v___x_4370_; 
v_decl_4366_ = lean_ctor_get(v_code_3966_, 0);
v_k_4367_ = lean_ctor_get(v_code_3966_, 1);
v___x_4368_ = lean_ptr_addr(v_k_4367_);
v___x_4369_ = lean_ptr_addr(v___y_4364_);
v___x_4370_ = lean_usize_dec_eq(v___x_4368_, v___x_4369_);
if (v___x_4370_ == 0)
{
lean_object* v___x_4372_; uint8_t v_isShared_4373_; uint8_t v_isSharedCheck_4377_; 
v_isSharedCheck_4377_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4377_ == 0)
{
lean_object* v_unused_4378_; lean_object* v_unused_4379_; 
v_unused_4378_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4378_);
v_unused_4379_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4379_);
v___x_4372_ = v_code_3966_;
v_isShared_4373_ = v_isSharedCheck_4377_;
goto v_resetjp_4371_;
}
else
{
lean_dec(v_code_3966_);
v___x_4372_ = lean_box(0);
v_isShared_4373_ = v_isSharedCheck_4377_;
goto v_resetjp_4371_;
}
v_resetjp_4371_:
{
lean_object* v___x_4375_; 
if (v_isShared_4373_ == 0)
{
lean_ctor_set(v___x_4372_, 1, v___y_4364_);
lean_ctor_set(v___x_4372_, 0, v_decl_3967_);
v___x_4375_ = v___x_4372_;
goto v_reusejp_4374_;
}
else
{
lean_object* v_reuseFailAlloc_4376_; 
v_reuseFailAlloc_4376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4376_, 0, v_decl_3967_);
lean_ctor_set(v_reuseFailAlloc_4376_, 1, v___y_4364_);
v___x_4375_ = v_reuseFailAlloc_4376_;
goto v_reusejp_4374_;
}
v_reusejp_4374_:
{
v_k_3979_ = v___x_4375_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
}
}
else
{
size_t v___x_4380_; size_t v___x_4381_; uint8_t v___x_4382_; 
v___x_4380_ = lean_ptr_addr(v_decl_4366_);
v___x_4381_ = lean_ptr_addr(v_decl_3967_);
v___x_4382_ = lean_usize_dec_eq(v___x_4380_, v___x_4381_);
if (v___x_4382_ == 0)
{
lean_object* v___x_4384_; uint8_t v_isShared_4385_; uint8_t v_isSharedCheck_4389_; 
v_isSharedCheck_4389_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4389_ == 0)
{
lean_object* v_unused_4390_; lean_object* v_unused_4391_; 
v_unused_4390_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4390_);
v_unused_4391_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4391_);
v___x_4384_ = v_code_3966_;
v_isShared_4385_ = v_isSharedCheck_4389_;
goto v_resetjp_4383_;
}
else
{
lean_dec(v_code_3966_);
v___x_4384_ = lean_box(0);
v_isShared_4385_ = v_isSharedCheck_4389_;
goto v_resetjp_4383_;
}
v_resetjp_4383_:
{
lean_object* v___x_4387_; 
if (v_isShared_4385_ == 0)
{
lean_ctor_set(v___x_4384_, 1, v___y_4364_);
lean_ctor_set(v___x_4384_, 0, v_decl_3967_);
v___x_4387_ = v___x_4384_;
goto v_reusejp_4386_;
}
else
{
lean_object* v_reuseFailAlloc_4388_; 
v_reuseFailAlloc_4388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4388_, 0, v_decl_3967_);
lean_ctor_set(v_reuseFailAlloc_4388_, 1, v___y_4364_);
v___x_4387_ = v_reuseFailAlloc_4388_;
goto v_reusejp_4386_;
}
v_reusejp_4386_:
{
v_k_3979_ = v___x_4387_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
}
}
else
{
lean_dec(v___y_4364_);
lean_dec_ref(v_decl_3967_);
v_k_3979_ = v_code_3966_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
}
}
else
{
lean_object* v___x_4392_; lean_object* v___x_4393_; 
lean_dec(v___y_4364_);
lean_dec_ref(v_decl_3967_);
lean_dec_ref(v_code_3966_);
v___x_4392_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4393_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4392_);
v_k_3979_ = v___x_4393_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
}
case 15:
{
lean_object* v___x_4394_; lean_object* v___y_4395_; uint8_t v___y_4396_; 
lean_dec(v___y_4039_);
lean_dec_ref(v_decl_3967_);
lean_dec_ref(v_code_3966_);
v___x_4394_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(v___x_4394_, v_a_3969_, v_a_3970_, v_a_3971_, v_a_3972_, v_a_3973_, v_a_3974_);
v___y_4395_ = _res.v0;
v___y_4396_ = _res.v1;
}
if (v___y_4396_ == 0)
{
v_k_3979_ = v___y_4395_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
else
{
lean_dec_ref_known(v_value_3977_, 1);
lean_dec(v_fvarId_3976_);
struct lean_results_1 _res = {v___y_4395_, v___y_4396_};
return _res;
}
}
default: 
{
if (lean_ptr_tag(v_code_3966_) == 0)
{
lean_object* v_decl_4397_; lean_object* v_k_4398_; size_t v___x_4399_; size_t v___x_4400_; uint8_t v___x_4401_; 
v_decl_4397_ = lean_ctor_get(v_code_3966_, 0);
v_k_4398_ = lean_ctor_get(v_code_3966_, 1);
v___x_4399_ = lean_ptr_addr(v_k_4398_);
v___x_4400_ = lean_ptr_addr(v___y_4039_);
v___x_4401_ = lean_usize_dec_eq(v___x_4399_, v___x_4400_);
if (v___x_4401_ == 0)
{
lean_object* v___x_4403_; uint8_t v_isShared_4404_; uint8_t v_isSharedCheck_4408_; 
v_isSharedCheck_4408_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4408_ == 0)
{
lean_object* v_unused_4409_; lean_object* v_unused_4410_; 
v_unused_4409_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4409_);
v_unused_4410_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4410_);
v___x_4403_ = v_code_3966_;
v_isShared_4404_ = v_isSharedCheck_4408_;
goto v_resetjp_4402_;
}
else
{
lean_dec(v_code_3966_);
v___x_4403_ = lean_box(0);
v_isShared_4404_ = v_isSharedCheck_4408_;
goto v_resetjp_4402_;
}
v_resetjp_4402_:
{
lean_object* v___x_4406_; 
if (v_isShared_4404_ == 0)
{
lean_ctor_set(v___x_4403_, 1, v___y_4039_);
lean_ctor_set(v___x_4403_, 0, v_decl_3967_);
v___x_4406_ = v___x_4403_;
goto v_reusejp_4405_;
}
else
{
lean_object* v_reuseFailAlloc_4407_; 
v_reuseFailAlloc_4407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4407_, 0, v_decl_3967_);
lean_ctor_set(v_reuseFailAlloc_4407_, 1, v___y_4039_);
v___x_4406_ = v_reuseFailAlloc_4407_;
goto v_reusejp_4405_;
}
v_reusejp_4405_:
{
v_k_3979_ = v___x_4406_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
}
}
else
{
size_t v___x_4411_; size_t v___x_4412_; uint8_t v___x_4413_; 
v___x_4411_ = lean_ptr_addr(v_decl_4397_);
v___x_4412_ = lean_ptr_addr(v_decl_3967_);
v___x_4413_ = lean_usize_dec_eq(v___x_4411_, v___x_4412_);
if (v___x_4413_ == 0)
{
lean_object* v___x_4415_; uint8_t v_isShared_4416_; uint8_t v_isSharedCheck_4420_; 
v_isSharedCheck_4420_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4420_ == 0)
{
lean_object* v_unused_4421_; lean_object* v_unused_4422_; 
v_unused_4421_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4421_);
v_unused_4422_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4422_);
v___x_4415_ = v_code_3966_;
v_isShared_4416_ = v_isSharedCheck_4420_;
goto v_resetjp_4414_;
}
else
{
lean_dec(v_code_3966_);
v___x_4415_ = lean_box(0);
v_isShared_4416_ = v_isSharedCheck_4420_;
goto v_resetjp_4414_;
}
v_resetjp_4414_:
{
lean_object* v___x_4418_; 
if (v_isShared_4416_ == 0)
{
lean_ctor_set(v___x_4415_, 1, v___y_4039_);
lean_ctor_set(v___x_4415_, 0, v_decl_3967_);
v___x_4418_ = v___x_4415_;
goto v_reusejp_4417_;
}
else
{
lean_object* v_reuseFailAlloc_4419_; 
v_reuseFailAlloc_4419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4419_, 0, v_decl_3967_);
lean_ctor_set(v_reuseFailAlloc_4419_, 1, v___y_4039_);
v___x_4418_ = v_reuseFailAlloc_4419_;
goto v_reusejp_4417_;
}
v_reusejp_4417_:
{
v_k_3979_ = v___x_4418_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
}
}
else
{
lean_dec(v___y_4039_);
lean_dec_ref(v_decl_3967_);
v_k_3979_ = v_code_3966_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
}
}
else
{
lean_object* v___x_4423_; lean_object* v___x_4424_; 
lean_dec(v___y_4039_);
lean_dec_ref(v_decl_3967_);
lean_dec_ref(v_code_3966_);
v___x_4423_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4424_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4423_);
v_k_3979_ = v___x_4424_;
v___y_3980_ = v_a_3969_;
v___y_3981_ = v_a_3970_;
v___y_3982_ = v_a_3971_;
v___y_3983_ = v_a_3972_;
v___y_3984_ = v_a_3973_;
v___y_3985_ = v_a_3974_;
goto v___jp_3978_;
}
}
}
v___jp_3978_:
{
lean_object* v___y_3986_; uint8_t v___y_3987_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue(v_value_3977_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_, v___y_3985_);
v___y_3986_ = _res.v0;
v___y_3987_ = _res.v1;
}
if (v___y_3987_ == 0)
{
lean_object* v___x_3988_; lean_object* v_vars_3989_; lean_object* v_borrows_3990_; lean_object* v___x_3992_; uint8_t v_isShared_3993_; uint8_t v_isSharedCheck_4001_; 
lean_dec(v___y_3986_);
v___x_3988_ = lean_st_ref_take(v___y_3981_);
v_vars_3989_ = lean_ctor_get(v___x_3988_, 0);
v_borrows_3990_ = lean_ctor_get(v___x_3988_, 1);
v_isSharedCheck_4001_ = !lean_is_exclusive(v___x_3988_);
if (v_isSharedCheck_4001_ == 0)
{
v___x_3992_ = v___x_3988_;
v_isShared_3993_ = v_isSharedCheck_4001_;
goto v_resetjp_3991_;
}
else
{
lean_inc(v_borrows_3990_);
lean_inc(v_vars_3989_);
lean_dec(v___x_3988_);
v___x_3992_ = lean_box(0);
v_isShared_3993_ = v_isSharedCheck_4001_;
goto v_resetjp_3991_;
}
v_resetjp_3991_:
{
lean_object* v_vars_3994_; lean_object* v_borrows_3995_; lean_object* v___x_3997_; 
v_vars_3994_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_vars_3989_, v_fvarId_3976_);
v_borrows_3995_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_borrows_3990_, v_fvarId_3976_);
lean_dec(v_fvarId_3976_);
if (v_isShared_3993_ == 0)
{
lean_ctor_set(v___x_3992_, 1, v_borrows_3995_);
lean_ctor_set(v___x_3992_, 0, v_vars_3994_);
v___x_3997_ = v___x_3992_;
goto v_reusejp_3996_;
}
else
{
lean_object* v_reuseFailAlloc_4000_; 
v_reuseFailAlloc_4000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4000_, 0, v_vars_3994_);
lean_ctor_set(v_reuseFailAlloc_4000_, 1, v_borrows_3995_);
v___x_3997_ = v_reuseFailAlloc_4000_;
goto v_reusejp_3996_;
}
v_reusejp_3996_:
{
lean_object* v___x_3998_; uint8_t v_tag_3999_; 
v___x_3998_ = lean_st_ref_put(v___y_3981_, v___x_3997_);
v_tag_3999_ = 0;
struct lean_results_1 _res = {v_k_3979_, v_tag_3999_};
return _res;
}
}
}
else
{
uint8_t v_tag_4002_; 
lean_dec_ref(v_k_3979_);
lean_dec(v_fvarId_3976_);
v_tag_4002_ = 1;
struct lean_results_1 _res = {v___y_3986_, v_tag_4002_};
return _res;
}
}
v___jp_4003_:
{
if (lean_ptr_tag(v_code_3966_) == 0)
{
lean_object* v_decl_4011_; lean_object* v_k_4012_; size_t v___x_4013_; size_t v___x_4014_; uint8_t v___x_4015_; 
v_decl_4011_ = lean_ctor_get(v_code_3966_, 0);
v_k_4012_ = lean_ctor_get(v_code_3966_, 1);
v___x_4013_ = lean_ptr_addr(v_k_4012_);
v___x_4014_ = lean_ptr_addr(v_k_4004_);
v___x_4015_ = lean_usize_dec_eq(v___x_4013_, v___x_4014_);
if (v___x_4015_ == 0)
{
lean_object* v___x_4017_; uint8_t v_isShared_4018_; uint8_t v_isSharedCheck_4022_; 
v_isSharedCheck_4022_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4022_ == 0)
{
lean_object* v_unused_4023_; lean_object* v_unused_4024_; 
v_unused_4023_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4023_);
v_unused_4024_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4024_);
v___x_4017_ = v_code_3966_;
v_isShared_4018_ = v_isSharedCheck_4022_;
goto v_resetjp_4016_;
}
else
{
lean_dec(v_code_3966_);
v___x_4017_ = lean_box(0);
v_isShared_4018_ = v_isSharedCheck_4022_;
goto v_resetjp_4016_;
}
v_resetjp_4016_:
{
lean_object* v___x_4020_; 
if (v_isShared_4018_ == 0)
{
lean_ctor_set(v___x_4017_, 1, v_k_4004_);
lean_ctor_set(v___x_4017_, 0, v_decl_3967_);
v___x_4020_ = v___x_4017_;
goto v_reusejp_4019_;
}
else
{
lean_object* v_reuseFailAlloc_4021_; 
v_reuseFailAlloc_4021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4021_, 0, v_decl_3967_);
lean_ctor_set(v_reuseFailAlloc_4021_, 1, v_k_4004_);
v___x_4020_ = v_reuseFailAlloc_4021_;
goto v_reusejp_4019_;
}
v_reusejp_4019_:
{
v_k_3979_ = v___x_4020_;
v___y_3980_ = v___y_4005_;
v___y_3981_ = v___y_4006_;
v___y_3982_ = v___y_4007_;
v___y_3983_ = v___y_4008_;
v___y_3984_ = v___y_4009_;
v___y_3985_ = v___y_4010_;
goto v___jp_3978_;
}
}
}
else
{
size_t v___x_4025_; size_t v___x_4026_; uint8_t v___x_4027_; 
v___x_4025_ = lean_ptr_addr(v_decl_4011_);
v___x_4026_ = lean_ptr_addr(v_decl_3967_);
v___x_4027_ = lean_usize_dec_eq(v___x_4025_, v___x_4026_);
if (v___x_4027_ == 0)
{
lean_object* v___x_4029_; uint8_t v_isShared_4030_; uint8_t v_isSharedCheck_4034_; 
v_isSharedCheck_4034_ = !lean_is_exclusive(v_code_3966_);
if (v_isSharedCheck_4034_ == 0)
{
lean_object* v_unused_4035_; lean_object* v_unused_4036_; 
v_unused_4035_ = lean_ctor_get(v_code_3966_, 1);
lean_dec(v_unused_4035_);
v_unused_4036_ = lean_ctor_get(v_code_3966_, 0);
lean_dec(v_unused_4036_);
v___x_4029_ = v_code_3966_;
v_isShared_4030_ = v_isSharedCheck_4034_;
goto v_resetjp_4028_;
}
else
{
lean_dec(v_code_3966_);
v___x_4029_ = lean_box(0);
v_isShared_4030_ = v_isSharedCheck_4034_;
goto v_resetjp_4028_;
}
v_resetjp_4028_:
{
lean_object* v___x_4032_; 
if (v_isShared_4030_ == 0)
{
lean_ctor_set(v___x_4029_, 1, v_k_4004_);
lean_ctor_set(v___x_4029_, 0, v_decl_3967_);
v___x_4032_ = v___x_4029_;
goto v_reusejp_4031_;
}
else
{
lean_object* v_reuseFailAlloc_4033_; 
v_reuseFailAlloc_4033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4033_, 0, v_decl_3967_);
lean_ctor_set(v_reuseFailAlloc_4033_, 1, v_k_4004_);
v___x_4032_ = v_reuseFailAlloc_4033_;
goto v_reusejp_4031_;
}
v_reusejp_4031_:
{
v_k_3979_ = v___x_4032_;
v___y_3980_ = v___y_4005_;
v___y_3981_ = v___y_4006_;
v___y_3982_ = v___y_4007_;
v___y_3983_ = v___y_4008_;
v___y_3984_ = v___y_4009_;
v___y_3985_ = v___y_4010_;
goto v___jp_3978_;
}
}
}
else
{
lean_dec_ref(v_k_4004_);
lean_dec_ref(v_decl_3967_);
v_k_3979_ = v_code_3966_;
v___y_3980_ = v___y_4005_;
v___y_3981_ = v___y_4006_;
v___y_3982_ = v___y_4007_;
v___y_3983_ = v___y_4008_;
v___y_3984_ = v___y_4009_;
v___y_3985_ = v___y_4010_;
goto v___jp_3978_;
}
}
}
else
{
lean_object* v___x_4037_; lean_object* v___x_4038_; 
lean_dec_ref(v_k_4004_);
lean_dec_ref(v_decl_3967_);
lean_dec_ref(v_code_3966_);
v___x_4037_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4038_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4037_);
v_k_3979_ = v___x_4038_;
v___y_3980_ = v___y_4005_;
v___y_3981_ = v___y_4006_;
v___y_3982_ = v___y_4007_;
v___y_3983_ = v___y_4008_;
v___y_3984_ = v___y_4009_;
v___y_3985_ = v___y_4010_;
goto v___jp_3978_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___boxed(lean_object* v_code_4425_, lean_object* v_decl_4426_, lean_object* v_k_4427_, lean_object* v_a_4428_, lean_object* v_a_4429_, lean_object* v_a_4430_, lean_object* v_a_4431_, lean_object* v_a_4432_, lean_object* v_a_4433_, lean_object* v_a_4434_){
_start:
{
lean_object* v_res_4435_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(v_code_4425_, v_decl_4426_, v_k_4427_, v_a_4428_, v_a_4429_, v_a_4430_, v_a_4431_, v_a_4432_, v_a_4433_);
v_res_4435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4435_, 0, _res.v0);
}
lean_dec(v_a_4433_);
lean_dec_ref(v_a_4432_);
lean_dec(v_a_4431_);
lean_dec_ref(v_a_4430_);
lean_dec(v_a_4429_);
lean_dec_ref(v_a_4428_);
return v_res_4435_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0(void){
_start:
{
lean_object* v___x_4436_; 
v___x_4436_ = l_Lean_Compiler_LCNF_instInhabitedFunDecl_default__1___redArg();
return v___x_4436_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5(lean_object* v_msg_4437_){
_start:
{
lean_object* v___x_4438_; lean_object* v___x_4439_; 
v___x_4438_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0);
v___x_4439_ = lean_panic_fn_borrowed(v___x_4438_, v_msg_4437_);
return v___x_4439_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(lean_object* v_a_4440_, lean_object* v_b_4441_, lean_object* v_x_4442_){
_start:
{
if (!lean_is_scalar(v_x_4442_))
{
lean_object* v_key_4443_; lean_object* v_value_4444_; lean_object* v_tail_4445_; lean_object* v___x_4447_; uint8_t v_isShared_4448_; uint8_t v_isSharedCheck_4457_; 
v_key_4443_ = lean_ctor_get(v_x_4442_, 0);
v_value_4444_ = lean_ctor_get(v_x_4442_, 1);
v_tail_4445_ = lean_ctor_get(v_x_4442_, 2);
v_isSharedCheck_4457_ = !lean_is_exclusive(v_x_4442_);
if (v_isSharedCheck_4457_ == 0)
{
v___x_4447_ = v_x_4442_;
v_isShared_4448_ = v_isSharedCheck_4457_;
goto v_resetjp_4446_;
}
else
{
lean_inc(v_tail_4445_);
lean_inc(v_value_4444_);
lean_inc(v_key_4443_);
lean_dec(v_x_4442_);
v___x_4447_ = lean_box(0);
v_isShared_4448_ = v_isSharedCheck_4457_;
goto v_resetjp_4446_;
}
v_resetjp_4446_:
{
uint8_t v___x_4449_; 
v___x_4449_ = l_Lean_instBEqFVarId_beq(v_key_4443_, v_a_4440_);
if (v___x_4449_ == 0)
{
lean_object* v___x_4450_; lean_object* v___x_4452_; 
v___x_4450_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(v_a_4440_, v_b_4441_, v_tail_4445_);
if (v_isShared_4448_ == 0)
{
lean_ctor_set(v___x_4447_, 2, v___x_4450_);
v___x_4452_ = v___x_4447_;
goto v_reusejp_4451_;
}
else
{
lean_object* v_reuseFailAlloc_4453_; 
v_reuseFailAlloc_4453_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4453_, 0, v_key_4443_);
lean_ctor_set(v_reuseFailAlloc_4453_, 1, v_value_4444_);
lean_ctor_set(v_reuseFailAlloc_4453_, 2, v___x_4450_);
v___x_4452_ = v_reuseFailAlloc_4453_;
goto v_reusejp_4451_;
}
v_reusejp_4451_:
{
return v___x_4452_;
}
}
else
{
lean_object* v___x_4455_; 
lean_dec(v_value_4444_);
lean_dec(v_key_4443_);
if (v_isShared_4448_ == 0)
{
lean_ctor_set(v___x_4447_, 1, v_b_4441_);
lean_ctor_set(v___x_4447_, 0, v_a_4440_);
v___x_4455_ = v___x_4447_;
goto v_reusejp_4454_;
}
else
{
lean_object* v_reuseFailAlloc_4456_; 
v_reuseFailAlloc_4456_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4456_, 0, v_a_4440_);
lean_ctor_set(v_reuseFailAlloc_4456_, 1, v_b_4441_);
lean_ctor_set(v_reuseFailAlloc_4456_, 2, v_tail_4445_);
v___x_4455_ = v_reuseFailAlloc_4456_;
goto v_reusejp_4454_;
}
v_reusejp_4454_:
{
return v___x_4455_;
}
}
}
}
else
{
lean_dec(v_b_4441_);
lean_dec(v_a_4440_);
return v_x_4442_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(lean_object* v_m_4458_, lean_object* v_a_4459_, lean_object* v_b_4460_){
_start:
{
lean_object* v_size_4461_; lean_object* v_buckets_4462_; lean_object* v___x_4464_; uint8_t v_isShared_4465_; uint8_t v_isSharedCheck_4505_; 
v_size_4461_ = lean_ctor_get(v_m_4458_, 0);
v_buckets_4462_ = lean_ctor_get(v_m_4458_, 1);
v_isSharedCheck_4505_ = !lean_is_exclusive(v_m_4458_);
if (v_isSharedCheck_4505_ == 0)
{
v___x_4464_ = v_m_4458_;
v_isShared_4465_ = v_isSharedCheck_4505_;
goto v_resetjp_4463_;
}
else
{
lean_inc(v_buckets_4462_);
lean_inc(v_size_4461_);
lean_dec(v_m_4458_);
v___x_4464_ = lean_box(0);
v_isShared_4465_ = v_isSharedCheck_4505_;
goto v_resetjp_4463_;
}
v_resetjp_4463_:
{
lean_object* v___x_4466_; uint64_t v___x_4467_; uint64_t v___x_4468_; uint64_t v___x_4469_; uint64_t v_fold_4470_; uint64_t v___x_4471_; uint64_t v___x_4472_; uint64_t v___x_4473_; size_t v___x_4474_; size_t v___x_4475_; size_t v___x_4476_; size_t v___x_4477_; size_t v___x_4478_; lean_object* v_bkt_4479_; uint8_t v___x_4480_; 
v___x_4466_ = lean_array_get_size(v_buckets_4462_);
v___x_4467_ = l_Lean_instHashableFVarId_hash(v_a_4459_);
v___x_4468_ = 32ULL;
v___x_4469_ = lean_uint64_shift_right(v___x_4467_, v___x_4468_);
v_fold_4470_ = lean_uint64_xor(v___x_4467_, v___x_4469_);
v___x_4471_ = 16ULL;
v___x_4472_ = lean_uint64_shift_right(v_fold_4470_, v___x_4471_);
v___x_4473_ = lean_uint64_xor(v_fold_4470_, v___x_4472_);
v___x_4474_ = lean_uint64_to_usize(v___x_4473_);
v___x_4475_ = lean_usize_of_nat(v___x_4466_);
v___x_4476_ = ((size_t)1ULL);
v___x_4477_ = lean_usize_sub(v___x_4475_, v___x_4476_);
v___x_4478_ = lean_usize_land(v___x_4474_, v___x_4477_);
v_bkt_4479_ = lean_array_uget_borrowed(v_buckets_4462_, v___x_4478_);
v___x_4480_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_4459_, v_bkt_4479_);
if (v___x_4480_ == 0)
{
lean_object* v___x_4481_; lean_object* v_size_x27_4482_; lean_object* v___x_4483_; lean_object* v_buckets_x27_4484_; lean_object* v___x_4485_; lean_object* v___x_4486_; lean_object* v___x_4487_; lean_object* v___x_4488_; lean_object* v___x_4489_; uint8_t v___x_4490_; 
v___x_4481_ = lean_unsigned_to_nat(1u);
v_size_x27_4482_ = lean_nat_add(v_size_4461_, v___x_4481_);
lean_dec(v_size_4461_);
lean_inc(v_bkt_4479_);
v___x_4483_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4483_, 0, v_a_4459_);
lean_ctor_set(v___x_4483_, 1, v_b_4460_);
lean_ctor_set(v___x_4483_, 2, v_bkt_4479_);
v_buckets_x27_4484_ = lean_array_uset(v_buckets_4462_, v___x_4478_, v___x_4483_);
v___x_4485_ = lean_unsigned_to_nat(4u);
v___x_4486_ = lean_nat_mul(v_size_x27_4482_, v___x_4485_);
v___x_4487_ = lean_unsigned_to_nat(3u);
v___x_4488_ = lean_nat_div(v___x_4486_, v___x_4487_);
lean_dec(v___x_4486_);
v___x_4489_ = lean_array_get_size(v_buckets_x27_4484_);
v___x_4490_ = lean_nat_dec_le(v___x_4488_, v___x_4489_);
lean_dec(v___x_4488_);
if (v___x_4490_ == 0)
{
lean_object* v_val_4491_; lean_object* v___x_4493_; 
v_val_4491_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1___redArg(v_buckets_x27_4484_);
if (v_isShared_4465_ == 0)
{
lean_ctor_set(v___x_4464_, 1, v_val_4491_);
lean_ctor_set(v___x_4464_, 0, v_size_x27_4482_);
v___x_4493_ = v___x_4464_;
goto v_reusejp_4492_;
}
else
{
lean_object* v_reuseFailAlloc_4494_; 
v_reuseFailAlloc_4494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4494_, 0, v_size_x27_4482_);
lean_ctor_set(v_reuseFailAlloc_4494_, 1, v_val_4491_);
v___x_4493_ = v_reuseFailAlloc_4494_;
goto v_reusejp_4492_;
}
v_reusejp_4492_:
{
return v___x_4493_;
}
}
else
{
lean_object* v___x_4496_; 
if (v_isShared_4465_ == 0)
{
lean_ctor_set(v___x_4464_, 1, v_buckets_x27_4484_);
lean_ctor_set(v___x_4464_, 0, v_size_x27_4482_);
v___x_4496_ = v___x_4464_;
goto v_reusejp_4495_;
}
else
{
lean_object* v_reuseFailAlloc_4497_; 
v_reuseFailAlloc_4497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4497_, 0, v_size_x27_4482_);
lean_ctor_set(v_reuseFailAlloc_4497_, 1, v_buckets_x27_4484_);
v___x_4496_ = v_reuseFailAlloc_4497_;
goto v_reusejp_4495_;
}
v_reusejp_4495_:
{
return v___x_4496_;
}
}
}
else
{
lean_object* v___x_4498_; lean_object* v_buckets_x27_4499_; lean_object* v___x_4500_; lean_object* v___x_4501_; lean_object* v___x_4503_; 
lean_inc(v_bkt_4479_);
v___x_4498_ = lean_box(0);
v_buckets_x27_4499_ = lean_array_uset(v_buckets_4462_, v___x_4478_, v___x_4498_);
v___x_4500_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(v_a_4459_, v_b_4460_, v_bkt_4479_);
v___x_4501_ = lean_array_uset(v_buckets_x27_4499_, v___x_4478_, v___x_4500_);
if (v_isShared_4465_ == 0)
{
lean_ctor_set(v___x_4464_, 1, v___x_4501_);
v___x_4503_ = v___x_4464_;
goto v_reusejp_4502_;
}
else
{
lean_object* v_reuseFailAlloc_4504_; 
v_reuseFailAlloc_4504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4504_, 0, v_size_4461_);
lean_ctor_set(v_reuseFailAlloc_4504_, 1, v___x_4501_);
v___x_4503_ = v_reuseFailAlloc_4504_;
goto v_reusejp_4502_;
}
v_reusejp_4502_:
{
return v___x_4503_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__2(lean_object* v_a_4506_, lean_object* v_a_4507_){
_start:
{
if (!lean_is_scalar(v_a_4506_))
{
lean_object* v_key_4509_; lean_object* v_value_4510_; lean_object* v_tail_4511_; lean_object* v_r_4512_; 
v_key_4509_ = lean_ctor_get(v_a_4506_, 0);
lean_inc(v_key_4509_);
v_value_4510_ = lean_ctor_get(v_a_4506_, 1);
lean_inc(v_value_4510_);
v_tail_4511_ = lean_ctor_get(v_a_4506_, 2);
lean_inc(v_tail_4511_);
lean_dec_ref_known(v_a_4506_, 3);
v_r_4512_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(v_a_4507_, v_key_4509_, v_value_4510_);
v_a_4506_ = v_tail_4511_;
v_a_4507_ = v_r_4512_;
goto _start;
}
else
{
lean_object* v___x_4508_; 
v___x_4508_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4508_, 0, v_a_4507_);
return v___x_4508_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(lean_object* v_as_4514_, size_t v_sz_4515_, size_t v_i_4516_, lean_object* v_b_4517_){
_start:
{
uint8_t v___x_4518_; 
v___x_4518_ = lean_usize_dec_lt(v_i_4516_, v_sz_4515_);
if (v___x_4518_ == 0)
{
return v_b_4517_;
}
else
{
lean_object* v_a_4519_; lean_object* v___x_4520_; 
v_a_4519_ = lean_array_uget_borrowed(v_as_4514_, v_i_4516_);
lean_inc(v_a_4519_);
v___x_4520_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__2(v_a_4519_, v_b_4517_);
if (lean_ptr_tag(v___x_4520_) == 0)
{
lean_object* v_a_4521_; 
v_a_4521_ = lean_ctor_get(v___x_4520_, 0);
lean_inc(v_a_4521_);
lean_dec_ref_known(v___x_4520_, 1);
return v_a_4521_;
}
else
{
lean_object* v_a_4522_; size_t v___x_4523_; size_t v___x_4524_; 
v_a_4522_ = lean_ctor_get(v___x_4520_, 0);
lean_inc(v_a_4522_);
lean_dec_ref_known(v___x_4520_, 1);
v___x_4523_ = ((size_t)1ULL);
v___x_4524_ = lean_usize_add(v_i_4516_, v___x_4523_);
v_i_4516_ = v___x_4524_;
v_b_4517_ = v_a_4522_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3___boxed(lean_object* v_as_4526_, lean_object* v_sz_4527_, lean_object* v_i_4528_, lean_object* v_b_4529_){
_start:
{
size_t v_sz_boxed_4530_; size_t v_i_boxed_4531_; lean_object* v_res_4532_; 
v_sz_boxed_4530_ = lean_unbox_usize(v_sz_4527_);
lean_dec(v_sz_4527_);
v_i_boxed_4531_ = lean_unbox_usize(v_i_4528_);
lean_dec(v_i_4528_);
v_res_4532_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(v_as_4526_, v_sz_boxed_4530_, v_i_boxed_4531_, v_b_4529_);
lean_dec_ref(v_as_4526_);
return v_res_4532_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(lean_object* v_m_4533_, lean_object* v_l_4534_){
_start:
{
lean_object* v_buckets_4535_; size_t v_sz_4536_; size_t v___x_4537_; lean_object* v___x_4538_; 
v_buckets_4535_ = lean_ctor_get(v_l_4534_, 1);
v_sz_4536_ = lean_array_size(v_buckets_4535_);
v___x_4537_ = ((size_t)0ULL);
v___x_4538_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(v_buckets_4535_, v_sz_4536_, v___x_4537_, v_m_4533_);
return v___x_4538_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1___boxed(lean_object* v_m_4539_, lean_object* v_l_4540_){
_start:
{
lean_object* v_res_4541_; 
v_res_4541_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(v_m_4539_, v_l_4540_);
lean_dec_ref(v_l_4540_);
return v_res_4541_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__0(lean_object* v_a_4542_, lean_object* v_a_4543_){
_start:
{
if (!lean_is_scalar(v_a_4542_))
{
lean_object* v_key_4545_; lean_object* v_value_4546_; lean_object* v_tail_4547_; lean_object* v_r_4548_; 
v_key_4545_ = lean_ctor_get(v_a_4542_, 0);
lean_inc(v_key_4545_);
v_value_4546_ = lean_ctor_get(v_a_4542_, 1);
lean_inc(v_value_4546_);
v_tail_4547_ = lean_ctor_get(v_a_4542_, 2);
lean_inc(v_tail_4547_);
lean_dec_ref_known(v_a_4542_, 3);
v_r_4548_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_a_4543_, v_key_4545_, v_value_4546_);
v_a_4542_ = v_tail_4547_;
v_a_4543_ = v_r_4548_;
goto _start;
}
else
{
lean_object* v___x_4544_; 
v___x_4544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4544_, 0, v_a_4543_);
return v___x_4544_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(lean_object* v_as_4550_, size_t v_sz_4551_, size_t v_i_4552_, lean_object* v_b_4553_){
_start:
{
uint8_t v___x_4554_; 
v___x_4554_ = lean_usize_dec_lt(v_i_4552_, v_sz_4551_);
if (v___x_4554_ == 0)
{
return v_b_4553_;
}
else
{
lean_object* v_a_4555_; lean_object* v___x_4556_; 
v_a_4555_ = lean_array_uget_borrowed(v_as_4550_, v_i_4552_);
lean_inc(v_a_4555_);
v___x_4556_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__0(v_a_4555_, v_b_4553_);
if (lean_ptr_tag(v___x_4556_) == 0)
{
lean_object* v_a_4557_; 
v_a_4557_ = lean_ctor_get(v___x_4556_, 0);
lean_inc(v_a_4557_);
lean_dec_ref_known(v___x_4556_, 1);
return v_a_4557_;
}
else
{
lean_object* v_a_4558_; size_t v___x_4559_; size_t v___x_4560_; 
v_a_4558_ = lean_ctor_get(v___x_4556_, 0);
lean_inc(v_a_4558_);
lean_dec_ref_known(v___x_4556_, 1);
v___x_4559_ = ((size_t)1ULL);
v___x_4560_ = lean_usize_add(v_i_4552_, v___x_4559_);
v_i_4552_ = v___x_4560_;
v_b_4553_ = v_a_4558_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2___boxed(lean_object* v_as_4562_, lean_object* v_sz_4563_, lean_object* v_i_4564_, lean_object* v_b_4565_){
_start:
{
size_t v_sz_boxed_4566_; size_t v_i_boxed_4567_; lean_object* v_res_4568_; 
v_sz_boxed_4566_ = lean_unbox_usize(v_sz_4563_);
lean_dec(v_sz_4563_);
v_i_boxed_4567_ = lean_unbox_usize(v_i_4564_);
lean_dec(v_i_4564_);
v_res_4568_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(v_as_4562_, v_sz_boxed_4566_, v_i_boxed_4567_, v_b_4565_);
lean_dec_ref(v_as_4562_);
return v_res_4568_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(lean_object* v_as_4569_, size_t v_i_4570_, size_t v_stop_4571_, lean_object* v_b_4572_){
_start:
{
lean_object* v___y_4574_; lean_object* v___y_4575_; uint8_t v___x_4580_; 
v___x_4580_ = lean_usize_dec_eq(v_i_4570_, v_stop_4571_);
if (v___x_4580_ == 0)
{
lean_object* v___x_4581_; lean_object* v_snd_4582_; lean_object* v_vars_4583_; lean_object* v_borrows_4584_; lean_object* v_vars_4585_; lean_object* v_borrows_4586_; lean_object* v___y_4588_; lean_object* v_size_4601_; lean_object* v_buckets_4602_; lean_object* v_size_4603_; uint8_t v___x_4604_; 
v___x_4581_ = lean_array_uget_borrowed(v_as_4569_, v_i_4570_);
v_snd_4582_ = lean_ctor_get(v___x_4581_, 1);
v_vars_4583_ = lean_ctor_get(v_b_4572_, 0);
lean_inc_ref(v_vars_4583_);
v_borrows_4584_ = lean_ctor_get(v_b_4572_, 1);
lean_inc_ref(v_borrows_4584_);
lean_dec_ref(v_b_4572_);
v_vars_4585_ = lean_ctor_get(v_snd_4582_, 0);
v_borrows_4586_ = lean_ctor_get(v_snd_4582_, 1);
v_size_4601_ = lean_ctor_get(v_vars_4583_, 0);
v_buckets_4602_ = lean_ctor_get(v_vars_4583_, 1);
v_size_4603_ = lean_ctor_get(v_vars_4585_, 0);
v___x_4604_ = lean_nat_dec_le(v_size_4601_, v_size_4603_);
if (v___x_4604_ == 0)
{
lean_object* v___x_4605_; uint8_t v___x_4606_; 
v___x_4605_ = lean_unsigned_to_nat(0u);
v___x_4606_ = lean_nat_dec_eq(v_size_4603_, v___x_4605_);
if (v___x_4606_ == 0)
{
lean_object* v___x_4607_; 
v___x_4607_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(v_vars_4583_, v_vars_4585_);
v___y_4588_ = v___x_4607_;
goto v___jp_4587_;
}
else
{
v___y_4588_ = v_vars_4583_;
goto v___jp_4587_;
}
}
else
{
lean_object* v___x_4608_; uint8_t v___x_4609_; 
lean_inc_ref(v_buckets_4602_);
lean_inc(v_size_4601_);
lean_dec_ref(v_vars_4583_);
v___x_4608_ = lean_unsigned_to_nat(0u);
v___x_4609_ = lean_nat_dec_eq(v_size_4601_, v___x_4608_);
lean_dec(v_size_4601_);
if (v___x_4609_ == 0)
{
size_t v_sz_4610_; size_t v___x_4611_; lean_object* v___x_4612_; 
v_sz_4610_ = lean_array_size(v_buckets_4602_);
v___x_4611_ = ((size_t)0ULL);
lean_inc_ref(v_vars_4585_);
v___x_4612_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(v_buckets_4602_, v_sz_4610_, v___x_4611_, v_vars_4585_);
lean_dec_ref(v_buckets_4602_);
v___y_4588_ = v___x_4612_;
goto v___jp_4587_;
}
else
{
lean_dec_ref(v_buckets_4602_);
lean_inc_ref(v_vars_4585_);
v___y_4588_ = v_vars_4585_;
goto v___jp_4587_;
}
}
v___jp_4587_:
{
lean_object* v_size_4589_; lean_object* v_buckets_4590_; lean_object* v_size_4591_; uint8_t v___x_4592_; 
v_size_4589_ = lean_ctor_get(v_borrows_4584_, 0);
v_buckets_4590_ = lean_ctor_get(v_borrows_4584_, 1);
v_size_4591_ = lean_ctor_get(v_borrows_4586_, 0);
v___x_4592_ = lean_nat_dec_le(v_size_4589_, v_size_4591_);
if (v___x_4592_ == 0)
{
lean_object* v___x_4593_; uint8_t v___x_4594_; 
v___x_4593_ = lean_unsigned_to_nat(0u);
v___x_4594_ = lean_nat_dec_eq(v_size_4591_, v___x_4593_);
if (v___x_4594_ == 0)
{
lean_object* v___x_4595_; 
v___x_4595_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(v_borrows_4584_, v_borrows_4586_);
v___y_4574_ = v___y_4588_;
v___y_4575_ = v___x_4595_;
goto v___jp_4573_;
}
else
{
v___y_4574_ = v___y_4588_;
v___y_4575_ = v_borrows_4584_;
goto v___jp_4573_;
}
}
else
{
lean_object* v___x_4596_; uint8_t v___x_4597_; 
lean_inc_ref(v_buckets_4590_);
lean_inc(v_size_4589_);
lean_dec_ref(v_borrows_4584_);
v___x_4596_ = lean_unsigned_to_nat(0u);
v___x_4597_ = lean_nat_dec_eq(v_size_4589_, v___x_4596_);
lean_dec(v_size_4589_);
if (v___x_4597_ == 0)
{
size_t v_sz_4598_; size_t v___x_4599_; lean_object* v___x_4600_; 
v_sz_4598_ = lean_array_size(v_buckets_4590_);
v___x_4599_ = ((size_t)0ULL);
lean_inc_ref(v_borrows_4586_);
v___x_4600_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(v_buckets_4590_, v_sz_4598_, v___x_4599_, v_borrows_4586_);
lean_dec_ref(v_buckets_4590_);
v___y_4574_ = v___y_4588_;
v___y_4575_ = v___x_4600_;
goto v___jp_4573_;
}
else
{
lean_dec_ref(v_buckets_4590_);
lean_inc_ref(v_borrows_4586_);
v___y_4574_ = v___y_4588_;
v___y_4575_ = v_borrows_4586_;
goto v___jp_4573_;
}
}
}
}
else
{
return v_b_4572_;
}
v___jp_4573_:
{
lean_object* v___x_4576_; size_t v___x_4577_; size_t v___x_4578_; 
v___x_4576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4576_, 0, v___y_4574_);
lean_ctor_set(v___x_4576_, 1, v___y_4575_);
v___x_4577_ = ((size_t)1ULL);
v___x_4578_ = lean_usize_add(v_i_4570_, v___x_4577_);
v_i_4570_ = v___x_4578_;
v_b_4572_ = v___x_4576_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8___boxed(lean_object* v_as_4613_, lean_object* v_i_4614_, lean_object* v_stop_4615_, lean_object* v_b_4616_){
_start:
{
size_t v_i_boxed_4617_; size_t v_stop_boxed_4618_; lean_object* v_res_4619_; 
v_i_boxed_4617_ = lean_unbox_usize(v_i_4614_);
lean_dec(v_i_4614_);
v_stop_boxed_4618_ = lean_unbox_usize(v_stop_4615_);
lean_dec(v_stop_4615_);
v_res_4619_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(v_as_4613_, v_i_boxed_4617_, v_stop_boxed_4618_, v_b_4616_);
lean_dec_ref(v_as_4613_);
return v_res_4619_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(lean_object* v_as_4620_, size_t v_i_4621_, size_t v_stop_4622_, lean_object* v_b_4623_){
_start:
{
lean_object* v___y_4625_; uint8_t v___x_4629_; 
v___x_4629_ = lean_usize_dec_eq(v_i_4621_, v_stop_4622_);
if (v___x_4629_ == 0)
{
lean_object* v_resetTargets_4630_; lean_object* v_unconditionalBorrows_4631_; lean_object* v_derivedValMap_4632_; lean_object* v_varMap_4633_; lean_object* v_jpLiveVarMap_4634_; lean_object* v_idx_4635_; lean_object* v___x_4637_; uint8_t v_isShared_4638_; uint8_t v_isSharedCheck_4656_; 
v_resetTargets_4630_ = lean_ctor_get(v_b_4623_, 0);
v_unconditionalBorrows_4631_ = lean_ctor_get(v_b_4623_, 1);
v_derivedValMap_4632_ = lean_ctor_get(v_b_4623_, 2);
v_varMap_4633_ = lean_ctor_get(v_b_4623_, 3);
v_jpLiveVarMap_4634_ = lean_ctor_get(v_b_4623_, 4);
v_idx_4635_ = lean_ctor_get(v_b_4623_, 5);
v_isSharedCheck_4656_ = !lean_is_exclusive(v_b_4623_);
if (v_isSharedCheck_4656_ == 0)
{
v___x_4637_ = v_b_4623_;
v_isShared_4638_ = v_isSharedCheck_4656_;
goto v_resetjp_4636_;
}
else
{
lean_inc(v_idx_4635_);
lean_inc(v_jpLiveVarMap_4634_);
lean_inc(v_varMap_4633_);
lean_inc(v_derivedValMap_4632_);
lean_inc(v_unconditionalBorrows_4631_);
lean_inc(v_resetTargets_4630_);
lean_dec(v_b_4623_);
v___x_4637_ = lean_box(0);
v_isShared_4638_ = v_isSharedCheck_4656_;
goto v_resetjp_4636_;
}
v_resetjp_4636_:
{
lean_object* v___x_4639_; lean_object* v_fvarId_4640_; lean_object* v_type_4641_; uint8_t v_borrow_4642_; uint8_t v___x_4643_; uint8_t v___x_4644_; lean_object* v___x_4645_; lean_object* v___x_4646_; lean_object* v_varMap_4647_; lean_object* v___x_4648_; lean_object* v___x_4649_; lean_object* v_ctx_4651_; 
v___x_4639_ = lean_array_uget_borrowed(v_as_4620_, v_i_4621_);
v_fvarId_4640_ = lean_ctor_get(v___x_4639_, 0);
v_type_4641_ = lean_ctor_get(v___x_4639_, 2);
v_borrow_4642_ = lean_ctor_get_uint8(v___x_4639_, sizeof(void*)*3);
v___x_4643_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_4641_);
v___x_4644_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_4641_);
v___x_4645_ = lean_box(0);
lean_inc(v_idx_4635_);
v___x_4646_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_4646_, 0, v_idx_4635_);
lean_ctor_set(v___x_4646_, 1, v___x_4645_);
lean_ctor_set_uint8(v___x_4646_, sizeof(void*)*2, v___x_4643_);
lean_ctor_set_uint8(v___x_4646_, sizeof(void*)*2 + 1, v___x_4644_);
lean_ctor_set_uint8(v___x_4646_, sizeof(void*)*2 + 2, v___x_4629_);
lean_inc(v_fvarId_4640_);
v_varMap_4647_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_4640_, v___x_4646_, v_varMap_4633_);
v___x_4648_ = lean_unsigned_to_nat(1u);
v___x_4649_ = lean_nat_add(v_idx_4635_, v___x_4648_);
lean_dec(v_idx_4635_);
if (v_isShared_4638_ == 0)
{
lean_ctor_set(v___x_4637_, 5, v___x_4649_);
lean_ctor_set(v___x_4637_, 3, v_varMap_4647_);
v_ctx_4651_ = v___x_4637_;
goto v_reusejp_4650_;
}
else
{
lean_object* v_reuseFailAlloc_4655_; 
v_reuseFailAlloc_4655_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_4655_, 0, v_resetTargets_4630_);
lean_ctor_set(v_reuseFailAlloc_4655_, 1, v_unconditionalBorrows_4631_);
lean_ctor_set(v_reuseFailAlloc_4655_, 2, v_derivedValMap_4632_);
lean_ctor_set(v_reuseFailAlloc_4655_, 3, v_varMap_4647_);
lean_ctor_set(v_reuseFailAlloc_4655_, 4, v_jpLiveVarMap_4634_);
lean_ctor_set(v_reuseFailAlloc_4655_, 5, v___x_4649_);
v_ctx_4651_ = v_reuseFailAlloc_4655_;
goto v_reusejp_4650_;
}
v_reusejp_4650_:
{
lean_object* v___x_4652_; lean_object* v_ctx_4653_; 
v___x_4652_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
lean_inc(v_fvarId_4640_);
v_ctx_4653_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_4651_, v___x_4652_, v_fvarId_4640_);
if (v_borrow_4642_ == 0)
{
v___y_4625_ = v_ctx_4653_;
goto v___jp_4624_;
}
else
{
if (v___x_4643_ == 0)
{
v___y_4625_ = v_ctx_4653_;
goto v___jp_4624_;
}
else
{
lean_object* v___x_4654_; 
lean_inc(v_fvarId_4640_);
v___x_4654_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(v_ctx_4653_, v_fvarId_4640_);
v___y_4625_ = v___x_4654_;
goto v___jp_4624_;
}
}
}
}
}
else
{
return v_b_4623_;
}
v___jp_4624_:
{
size_t v___x_4626_; size_t v___x_4627_; 
v___x_4626_ = ((size_t)1ULL);
v___x_4627_ = lean_usize_add(v_i_4621_, v___x_4626_);
v_i_4621_ = v___x_4627_;
v_b_4623_ = v___y_4625_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3___boxed(lean_object* v_as_4657_, lean_object* v_i_4658_, lean_object* v_stop_4659_, lean_object* v_b_4660_){
_start:
{
size_t v_i_boxed_4661_; size_t v_stop_boxed_4662_; lean_object* v_res_4663_; 
v_i_boxed_4661_ = lean_unbox_usize(v_i_4658_);
lean_dec(v_i_4658_);
v_stop_boxed_4662_ = lean_unbox_usize(v_stop_4659_);
lean_dec(v_stop_4659_);
v_res_4663_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_as_4657_, v_i_boxed_4661_, v_stop_boxed_4662_, v_b_4660_);
lean_dec_ref(v_as_4657_);
return v_res_4663_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4_spec__7(lean_object* v_msg_4664_){
_start:
{
lean_object* v___x_4665_; lean_object* v___x_4666_; 
v___x_4665_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
v___x_4666_ = lean_panic_fn_borrowed(v___x_4665_, v_msg_4664_);
return v___x_4666_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(lean_object* v_t_4667_, lean_object* v_k_4668_){
_start:
{
if (!lean_is_scalar(v_t_4667_))
{
lean_object* v_k_4669_; lean_object* v_v_4670_; lean_object* v_l_4671_; lean_object* v_r_4672_; uint8_t v___x_4673_; 
v_k_4669_ = lean_ctor_get(v_t_4667_, 1);
v_v_4670_ = lean_ctor_get(v_t_4667_, 2);
v_l_4671_ = lean_ctor_get(v_t_4667_, 3);
v_r_4672_ = lean_ctor_get(v_t_4667_, 4);
v___x_4673_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4668_, v_k_4669_);
switch(v___x_4673_)
{
case 0:
{
v_t_4667_ = v_l_4671_;
goto _start;
}
case 1:
{
lean_inc(v_v_4670_);
return v_v_4670_;
}
case 2:
{
v_t_4667_ = v_r_4672_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_4676_; lean_object* v___x_4677_; 
v___x_4676_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3);
v___x_4677_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4_spec__7(v___x_4676_);
return v___x_4677_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4___boxed(lean_object* v_t_4678_, lean_object* v_k_4679_){
_start:
{
lean_object* v_res_4680_; 
v_res_4680_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(v_t_4678_, v_k_4679_);
lean_dec(v_k_4679_);
lean_dec(v_t_4678_);
return v_res_4680_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(lean_object* v_discr_4681_, size_t v_sz_4682_, size_t v_i_4683_, lean_object* v_bs_4684_, lean_object* v___y_4685_, lean_object* v___y_4686_, lean_object* v___y_4687_, lean_object* v___y_4688_, lean_object* v___y_4689_, lean_object* v___y_4690_){
_start:
{
uint8_t v___x_4692_; 
v___x_4692_ = lean_usize_dec_lt(v_i_4683_, v_sz_4682_);
if (v___x_4692_ == 0)
{
uint8_t v_tag_4693_; 
lean_dec(v_discr_4681_);
v_tag_4693_ = 0;
struct lean_results_1 _res = {v_bs_4684_, v_tag_4693_};
return _res;
}
else
{
lean_object* v_v_4694_; lean_object* v_fst_4695_; lean_object* v_snd_4696_; lean_object* v___x_4697_; lean_object* v_bs_x27_4698_; lean_object* v_a_4700_; 
v_v_4694_ = lean_array_uget_borrowed(v_bs_4684_, v_i_4683_);
v_fst_4695_ = lean_ctor_get(v_v_4694_, 0);
lean_inc(v_fst_4695_);
v_snd_4696_ = lean_ctor_get(v_v_4694_, 1);
lean_inc(v_snd_4696_);
v___x_4697_ = lean_unsigned_to_nat(0u);
v_bs_x27_4698_ = lean_array_uset(v_bs_4684_, v_i_4683_, v___x_4697_);
if (lean_obj_tag(v_fst_4695_) == 1)
{
lean_object* v_info_4706_; lean_object* v_code_4707_; lean_object* v_resetTargets_4708_; lean_object* v_unconditionalBorrows_4709_; lean_object* v_derivedValMap_4710_; lean_object* v_varMap_4711_; lean_object* v_jpLiveVarMap_4712_; lean_object* v_idx_4713_; lean_object* v___y_4715_; lean_object* v___x_4723_; 
v_info_4706_ = lean_ctor_get(v_fst_4695_, 0);
v_code_4707_ = lean_ctor_get(v_fst_4695_, 1);
v_resetTargets_4708_ = lean_ctor_get(v___y_4685_, 0);
v_unconditionalBorrows_4709_ = lean_ctor_get(v___y_4685_, 1);
v_derivedValMap_4710_ = lean_ctor_get(v___y_4685_, 2);
v_varMap_4711_ = lean_ctor_get(v___y_4685_, 3);
v_jpLiveVarMap_4712_ = lean_ctor_get(v___y_4685_, 4);
v_idx_4713_ = lean_ctor_get(v___y_4685_, 5);
v___x_4723_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_varMap_4711_, v_discr_4681_);
if (!lean_is_scalar(v___x_4723_))
{
lean_object* v_val_4724_; lean_object* v___x_4726_; uint8_t v_isShared_4727_; uint8_t v_isSharedCheck_4745_; 
v_val_4724_ = lean_ctor_get(v___x_4723_, 0);
v_isSharedCheck_4745_ = !lean_is_exclusive(v___x_4723_);
if (v_isSharedCheck_4745_ == 0)
{
v___x_4726_ = v___x_4723_;
v_isShared_4727_ = v_isSharedCheck_4745_;
goto v_resetjp_4725_;
}
else
{
lean_inc(v_val_4724_);
lean_dec(v___x_4723_);
v___x_4726_ = lean_box(0);
v_isShared_4727_ = v_isSharedCheck_4745_;
goto v_resetjp_4725_;
}
v_resetjp_4725_:
{
uint8_t v_persistent_4728_; lean_object* v___x_4730_; uint8_t v_isShared_4731_; uint8_t v_isSharedCheck_4742_; 
v_persistent_4728_ = lean_ctor_get_uint8(v_val_4724_, sizeof(void*)*2 + 2);
v_isSharedCheck_4742_ = !lean_is_exclusive(v_val_4724_);
if (v_isSharedCheck_4742_ == 0)
{
lean_object* v_unused_4743_; lean_object* v_unused_4744_; 
v_unused_4743_ = lean_ctor_get(v_val_4724_, 1);
lean_dec(v_unused_4743_);
v_unused_4744_ = lean_ctor_get(v_val_4724_, 0);
lean_dec(v_unused_4744_);
v___x_4730_ = v_val_4724_;
v_isShared_4731_ = v_isSharedCheck_4742_;
goto v_resetjp_4729_;
}
else
{
lean_dec(v_val_4724_);
v___x_4730_ = lean_box(0);
v_isShared_4731_ = v_isSharedCheck_4742_;
goto v_resetjp_4729_;
}
v_resetjp_4729_:
{
uint8_t v___x_4732_; lean_object* v___x_4733_; lean_object* v___x_4734_; lean_object* v___x_4736_; 
v___x_4732_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_info_4706_);
v___x_4733_ = lean_unsigned_to_nat(1u);
v___x_4734_ = lean_nat_add(v_idx_4713_, v___x_4733_);
lean_inc_ref(v_info_4706_);
if (v_isShared_4727_ == 0)
{
lean_ctor_set(v___x_4726_, 0, v_info_4706_);
v___x_4736_ = v___x_4726_;
goto v_reusejp_4735_;
}
else
{
lean_object* v_reuseFailAlloc_4741_; 
v_reuseFailAlloc_4741_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4741_, 0, v_info_4706_);
v___x_4736_ = v_reuseFailAlloc_4741_;
goto v_reusejp_4735_;
}
v_reusejp_4735_:
{
lean_object* v___x_4738_; 
if (v_isShared_4731_ == 0)
{
lean_ctor_set(v___x_4730_, 1, v___x_4736_);
lean_ctor_set(v___x_4730_, 0, v___x_4734_);
v___x_4738_ = v___x_4730_;
goto v_reusejp_4737_;
}
else
{
lean_object* v_reuseFailAlloc_4740_; 
v_reuseFailAlloc_4740_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_4740_, 0, v___x_4734_);
lean_ctor_set(v_reuseFailAlloc_4740_, 1, v___x_4736_);
lean_ctor_set_uint8(v_reuseFailAlloc_4740_, sizeof(void*)*2 + 2, v_persistent_4728_);
v___x_4738_ = v_reuseFailAlloc_4740_;
goto v_reusejp_4737_;
}
v_reusejp_4737_:
{
lean_object* v___x_4739_; 
lean_ctor_set_uint8(v___x_4738_, sizeof(void*)*2, v___x_4732_);
lean_ctor_set_uint8(v___x_4738_, sizeof(void*)*2 + 1, v___x_4732_);
lean_inc(v_varMap_4711_);
lean_inc(v_discr_4681_);
v___x_4739_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_4681_, v___x_4738_, v_varMap_4711_);
v___y_4715_ = v___x_4739_;
goto v___jp_4714_;
}
}
}
}
}
else
{
lean_inc(v_varMap_4711_);
v___y_4715_ = v_varMap_4711_;
goto v___jp_4714_;
}
v___jp_4714_:
{
lean_object* v___x_4716_; lean_object* v___x_4717_; lean_object* v___x_4718_; lean_object* v___y_4719_; uint8_t v___y_4720_; 
v___x_4716_ = lean_unsigned_to_nat(1u);
v___x_4717_ = lean_nat_add(v_idx_4713_, v___x_4716_);
lean_inc(v_jpLiveVarMap_4712_);
lean_inc(v_derivedValMap_4710_);
lean_inc(v_unconditionalBorrows_4709_);
lean_inc_ref(v_resetTargets_4708_);
v___x_4718_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4718_, 0, v_resetTargets_4708_);
lean_ctor_set(v___x_4718_, 1, v_unconditionalBorrows_4709_);
lean_ctor_set(v___x_4718_, 2, v_derivedValMap_4710_);
lean_ctor_set(v___x_4718_, 3, v___y_4715_);
lean_ctor_set(v___x_4718_, 4, v_jpLiveVarMap_4712_);
lean_ctor_set(v___x_4718_, 5, v___x_4717_);
lean_inc_ref(v_code_4707_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(v_snd_4696_, v_code_4707_, v___x_4718_, v___y_4686_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_);
v___y_4719_ = _res.v0;
v___y_4720_ = _res.v1;
}
lean_dec_ref_known(v___x_4718_, 6);
lean_dec(v_snd_4696_);
if (v___y_4720_ == 0)
{
lean_object* v___x_4721_; 
v___x_4721_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_fst_4695_, v___y_4719_);
v_a_4700_ = v___x_4721_;
goto v___jp_4699_;
}
else
{
uint8_t v_tag_4722_; 
lean_dec_ref_known(v_fst_4695_, 2);
lean_dec_ref(v_bs_x27_4698_);
lean_dec(v_discr_4681_);
v_tag_4722_ = 1;
struct lean_results_1 _res = {v___y_4719_, v_tag_4722_};
return _res;
}
}
}
else
{
lean_object* v_code_4746_; lean_object* v___y_4747_; uint8_t v___y_4748_; 
v_code_4746_ = lean_ctor_get(v_fst_4695_, 0);
lean_inc_ref(v_code_4746_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(v_snd_4696_, v_code_4746_, v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_);
v___y_4747_ = _res.v0;
v___y_4748_ = _res.v1;
}
lean_dec(v_snd_4696_);
if (v___y_4748_ == 0)
{
lean_object* v___x_4749_; 
v___x_4749_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_fst_4695_, v___y_4747_);
v_a_4700_ = v___x_4749_;
goto v___jp_4699_;
}
else
{
uint8_t v_tag_4750_; 
lean_dec_ref_known(v_fst_4695_, 1);
lean_dec_ref(v_bs_x27_4698_);
lean_dec(v_discr_4681_);
v_tag_4750_ = 1;
struct lean_results_1 _res = {v___y_4747_, v_tag_4750_};
return _res;
}
}
v___jp_4699_:
{
size_t v___x_4701_; size_t v___x_4702_; lean_object* v___x_4703_; 
v___x_4701_ = ((size_t)1ULL);
v___x_4702_ = lean_usize_add(v_i_4683_, v___x_4701_);
v___x_4703_ = lean_array_uset(v_bs_x27_4698_, v_i_4683_, v_a_4700_);
v_i_4683_ = v___x_4702_;
v_bs_4684_ = v___x_4703_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7___boxed(lean_object* v_discr_4751_, lean_object* v_sz_4752_, lean_object* v_i_4753_, lean_object* v_bs_4754_, lean_object* v___y_4755_, lean_object* v___y_4756_, lean_object* v___y_4757_, lean_object* v___y_4758_, lean_object* v___y_4759_, lean_object* v___y_4760_, lean_object* v___y_4761_){
_start:
{
size_t v_sz_boxed_4762_; size_t v_i_boxed_4763_; lean_object* v_res_4764_; 
v_sz_boxed_4762_ = lean_unbox_usize(v_sz_4752_);
lean_dec(v_sz_4752_);
v_i_boxed_4763_ = lean_unbox_usize(v_i_4753_);
lean_dec(v_i_4753_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(v_discr_4751_, v_sz_boxed_4762_, v_i_boxed_4763_, v_bs_4754_, v___y_4755_, v___y_4756_, v___y_4757_, v___y_4758_, v___y_4759_, v___y_4760_);
v_res_4764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4764_, 0, _res.v0);
}
lean_dec(v___y_4760_);
lean_dec_ref(v___y_4759_);
lean_dec(v___y_4758_);
lean_dec_ref(v___y_4757_);
lean_dec(v___y_4756_);
lean_dec_ref(v___y_4755_);
return v_res_4764_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1(void){
_start:
{
lean_object* v___x_4766_; lean_object* v___x_4767_; lean_object* v___x_4768_; lean_object* v___x_4769_; lean_object* v___x_4770_; lean_object* v___x_4771_; 
v___x_4766_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_4767_ = lean_unsigned_to_nat(59u);
v___x_4768_ = lean_unsigned_to_nat(668u);
v___x_4769_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__0));
v___x_4770_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_4771_ = l_mkPanicMessageWithDecl(v___x_4770_, v___x_4769_, v___x_4768_, v___x_4767_, v___x_4766_);
return v___x_4771_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(lean_object* v_code_4772_, lean_object* v_a_4773_, lean_object* v_a_4774_, lean_object* v_a_4775_, lean_object* v_a_4776_, lean_object* v_a_4777_, lean_object* v_a_4778_){
_start:
{
switch(lean_ptr_tag(v_code_4772_))
{
case 0:
{
lean_object* v_decl_4780_; lean_object* v_k_4781_; lean_object* v_fvarId_4782_; lean_object* v_type_4783_; lean_object* v_value_4784_; lean_object* v___y_4786_; 
v_decl_4780_ = lean_ctor_get(v_code_4772_, 0);
lean_inc_ref(v_decl_4780_);
v_k_4781_ = lean_ctor_get(v_code_4772_, 1);
v_fvarId_4782_ = lean_ctor_get(v_decl_4780_, 0);
v_type_4783_ = lean_ctor_get(v_decl_4780_, 2);
v_value_4784_ = lean_ctor_get(v_decl_4780_, 3);
if (lean_obj_tag(v_value_4784_) == 5)
{
lean_object* v_i_4806_; lean_object* v___x_4807_; 
v_i_4806_ = lean_ctor_get(v_value_4784_, 0);
lean_inc_ref(v_i_4806_);
v___x_4807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4807_, 0, v_i_4806_);
v___y_4786_ = v___x_4807_;
goto v___jp_4785_;
}
else
{
lean_object* v___x_4808_; 
v___x_4808_ = lean_box(0);
v___y_4786_ = v___x_4808_;
goto v___jp_4785_;
}
v___jp_4785_:
{
lean_object* v_resetTargets_4787_; lean_object* v_unconditionalBorrows_4788_; lean_object* v_derivedValMap_4789_; lean_object* v_varMap_4790_; lean_object* v_jpLiveVarMap_4791_; lean_object* v_idx_4792_; uint8_t v___x_4793_; uint8_t v___x_4794_; uint8_t v___x_4795_; lean_object* v_varInfo_4796_; lean_object* v___x_4797_; lean_object* v___x_4798_; lean_object* v___x_4799_; lean_object* v_ctx_4800_; lean_object* v___x_4801_; lean_object* v___y_4802_; uint8_t v___y_4803_; 
v_resetTargets_4787_ = lean_ctor_get(v_a_4773_, 0);
v_unconditionalBorrows_4788_ = lean_ctor_get(v_a_4773_, 1);
v_derivedValMap_4789_ = lean_ctor_get(v_a_4773_, 2);
v_varMap_4790_ = lean_ctor_get(v_a_4773_, 3);
v_jpLiveVarMap_4791_ = lean_ctor_get(v_a_4773_, 4);
v_idx_4792_ = lean_ctor_get(v_a_4773_, 5);
v___x_4793_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_4783_);
v___x_4794_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_4783_);
v___x_4795_ = l_Lean_Compiler_LCNF_LetValue_isPersistent(v_value_4784_);
lean_inc(v_idx_4792_);
v_varInfo_4796_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_varInfo_4796_, 0, v_idx_4792_);
lean_ctor_set(v_varInfo_4796_, 1, v___y_4786_);
lean_ctor_set_uint8(v_varInfo_4796_, sizeof(void*)*2, v___x_4793_);
lean_ctor_set_uint8(v_varInfo_4796_, sizeof(void*)*2 + 1, v___x_4794_);
lean_ctor_set_uint8(v_varInfo_4796_, sizeof(void*)*2 + 2, v___x_4795_);
lean_inc(v_varMap_4790_);
lean_inc(v_fvarId_4782_);
v___x_4797_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_4782_, v_varInfo_4796_, v_varMap_4790_);
v___x_4798_ = lean_unsigned_to_nat(1u);
v___x_4799_ = lean_nat_add(v_idx_4792_, v___x_4798_);
lean_inc(v_jpLiveVarMap_4791_);
lean_inc(v_derivedValMap_4789_);
lean_inc(v_unconditionalBorrows_4788_);
lean_inc_ref(v_resetTargets_4787_);
v_ctx_4800_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_ctx_4800_, 0, v_resetTargets_4787_);
lean_ctor_set(v_ctx_4800_, 1, v_unconditionalBorrows_4788_);
lean_ctor_set(v_ctx_4800_, 2, v_derivedValMap_4789_);
lean_ctor_set(v_ctx_4800_, 3, v___x_4797_);
lean_ctor_set(v_ctx_4800_, 4, v_jpLiveVarMap_4791_);
lean_ctor_set(v_ctx_4800_, 5, v___x_4799_);
lean_inc_ref(v_decl_4780_);
v___x_4801_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(v_ctx_4800_, v_decl_4780_);
lean_inc_ref(v_k_4781_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_4781_, v___x_4801_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_4802_ = _res.v0;
v___y_4803_ = _res.v1;
}
if (v___y_4803_ == 0)
{
lean_object* v___y_4804_; uint8_t v___y_4805_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(v_code_4772_, v_decl_4780_, v___y_4802_, v___x_4801_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_4804_ = _res.v0;
v___y_4805_ = _res.v1;
}
lean_dec_ref(v___x_4801_);
struct lean_results_1 _res = {v___y_4804_, v___y_4805_};
return _res;
}
else
{
lean_dec_ref(v___x_4801_);
lean_dec_ref(v_decl_4780_);
lean_dec_ref_known(v_code_4772_, 2);
struct lean_results_1 _res = {v___y_4802_, v___y_4803_};
return _res;
}
}
}
case 2:
{
lean_object* v_decl_4809_; lean_object* v_k_4810_; lean_object* v_fst_4812_; lean_object* v_snd_4813_; lean_object* v_params_4852_; lean_object* v_type_4853_; lean_object* v_value_4854_; uint8_t v___x_4855_; lean_object* v___x_4856_; lean_object* v___x_4857_; uint8_t v___x_4858_; 
v_decl_4809_ = lean_ctor_get(v_code_4772_, 0);
v_k_4810_ = lean_ctor_get(v_code_4772_, 1);
v_params_4852_ = lean_ctor_get(v_decl_4809_, 2);
v_type_4853_ = lean_ctor_get(v_decl_4809_, 3);
v_value_4854_ = lean_ctor_get(v_decl_4809_, 4);
v___x_4855_ = 1;
v___x_4856_ = lean_unsigned_to_nat(0u);
v___x_4857_ = lean_array_get_size(v_params_4852_);
v___x_4858_ = lean_nat_dec_lt(v___x_4856_, v___x_4857_);
if (v___x_4858_ == 0)
{
lean_object* v___x_4859_; lean_object* v___x_4860_; lean_object* v___x_4861_; lean_object* v___x_4862_; lean_object* v___y_4863_; uint8_t v___y_4864_; 
v___x_4859_ = lean_st_ref_get(v_a_4774_);
v___x_4860_ = lean_st_ref_take(v_a_4774_);
lean_dec(v___x_4860_);
v___x_4861_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_4862_ = lean_st_ref_put(v_a_4774_, v___x_4861_);
lean_inc_ref(v_value_4854_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_value_4854_, v_a_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_4863_ = _res.v0;
v___y_4864_ = _res.v1;
}
if (v___y_4864_ == 0)
{
lean_object* v___y_4865_; uint8_t v___y_4866_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_4852_, v___y_4863_, v_a_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_4865_ = _res.v0;
v___y_4866_ = _res.v1;
}
if (v___y_4866_ == 0)
{
lean_object* v___y_4867_; uint8_t v___y_4868_; 
lean_inc_ref(v_params_4852_);
lean_inc_ref(v_type_4853_);
lean_inc_ref(v_decl_4809_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_4855_, v_decl_4809_, v_type_4853_, v_params_4852_, v___y_4865_, v_a_4776_);
v___y_4867_ = _res.v0;
v___y_4868_ = _res.v1;
}
if (v___y_4868_ == 0)
{
lean_object* v___x_4869_; lean_object* v___x_4870_; lean_object* v___x_4871_; 
v___x_4869_ = lean_st_ref_get(v_a_4774_);
v___x_4870_ = lean_st_ref_take(v_a_4774_);
lean_dec(v___x_4870_);
v___x_4871_ = lean_st_ref_put(v_a_4774_, v___x_4859_);
v_fst_4812_ = v___y_4867_;
v_snd_4813_ = v___x_4869_;
goto v___jp_4811_;
}
else
{
uint8_t v_tag_4872_; 
lean_dec(v___x_4859_);
lean_dec_ref_known(v_code_4772_, 2);
v_tag_4872_ = 1;
struct lean_results_1 _res = {v___y_4867_, v_tag_4872_};
return _res;
}
}
else
{
lean_dec(v___x_4859_);
lean_dec_ref_known(v_code_4772_, 2);
struct lean_results_1 _res = {v___y_4865_, v___y_4866_};
return _res;
}
}
else
{
lean_dec(v___x_4859_);
lean_dec_ref_known(v_code_4772_, 2);
struct lean_results_1 _res = {v___y_4863_, v___y_4864_};
return _res;
}
}
else
{
size_t v___x_4873_; size_t v___x_4874_; lean_object* v___x_4875_; lean_object* v___x_4876_; lean_object* v___x_4877_; lean_object* v___x_4878_; lean_object* v___x_4879_; lean_object* v___y_4880_; uint8_t v___y_4881_; 
v___x_4873_ = ((size_t)0ULL);
v___x_4874_ = lean_usize_of_nat(v___x_4857_);
lean_inc_ref(v_a_4773_);
v___x_4875_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_params_4852_, v___x_4873_, v___x_4874_, v_a_4773_);
v___x_4876_ = lean_st_ref_get(v_a_4774_);
v___x_4877_ = lean_st_ref_take(v_a_4774_);
lean_dec(v___x_4877_);
v___x_4878_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_4879_ = lean_st_ref_put(v_a_4774_, v___x_4878_);
lean_inc_ref(v_value_4854_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_value_4854_, v___x_4875_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_4880_ = _res.v0;
v___y_4881_ = _res.v1;
}
if (v___y_4881_ == 0)
{
lean_object* v___y_4882_; uint8_t v___y_4883_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_4852_, v___y_4880_, v___x_4875_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_4882_ = _res.v0;
v___y_4883_ = _res.v1;
}
lean_dec_ref(v___x_4875_);
if (v___y_4883_ == 0)
{
lean_object* v___y_4884_; uint8_t v___y_4885_; 
lean_inc_ref(v_params_4852_);
lean_inc_ref(v_type_4853_);
lean_inc_ref(v_decl_4809_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_4855_, v_decl_4809_, v_type_4853_, v_params_4852_, v___y_4882_, v_a_4776_);
v___y_4884_ = _res.v0;
v___y_4885_ = _res.v1;
}
if (v___y_4885_ == 0)
{
lean_object* v___x_4886_; lean_object* v___x_4887_; lean_object* v___x_4888_; 
v___x_4886_ = lean_st_ref_get(v_a_4774_);
v___x_4887_ = lean_st_ref_take(v_a_4774_);
lean_dec(v___x_4887_);
v___x_4888_ = lean_st_ref_put(v_a_4774_, v___x_4876_);
v_fst_4812_ = v___y_4884_;
v_snd_4813_ = v___x_4886_;
goto v___jp_4811_;
}
else
{
uint8_t v_tag_4889_; 
lean_dec(v___x_4876_);
lean_dec_ref_known(v_code_4772_, 2);
v_tag_4889_ = 1;
struct lean_results_1 _res = {v___y_4884_, v_tag_4889_};
return _res;
}
}
else
{
lean_dec(v___x_4876_);
lean_dec_ref_known(v_code_4772_, 2);
struct lean_results_1 _res = {v___y_4882_, v___y_4883_};
return _res;
}
}
else
{
lean_dec(v___x_4876_);
lean_dec_ref(v___x_4875_);
lean_dec_ref_known(v_code_4772_, 2);
struct lean_results_1 _res = {v___y_4880_, v___y_4881_};
return _res;
}
}
v___jp_4811_:
{
lean_object* v_fvarId_4814_; lean_object* v_resetTargets_4815_; lean_object* v_unconditionalBorrows_4816_; lean_object* v_derivedValMap_4817_; lean_object* v_varMap_4818_; lean_object* v_jpLiveVarMap_4819_; lean_object* v_idx_4820_; lean_object* v___x_4821_; lean_object* v___x_4822_; lean_object* v___y_4823_; uint8_t v___y_4824_; 
v_fvarId_4814_ = lean_ctor_get(v_fst_4812_, 0);
v_resetTargets_4815_ = lean_ctor_get(v_a_4773_, 0);
v_unconditionalBorrows_4816_ = lean_ctor_get(v_a_4773_, 1);
v_derivedValMap_4817_ = lean_ctor_get(v_a_4773_, 2);
v_varMap_4818_ = lean_ctor_get(v_a_4773_, 3);
v_jpLiveVarMap_4819_ = lean_ctor_get(v_a_4773_, 4);
v_idx_4820_ = lean_ctor_get(v_a_4773_, 5);
lean_inc(v_jpLiveVarMap_4819_);
lean_inc(v_fvarId_4814_);
v___x_4821_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_4814_, v_snd_4813_, v_jpLiveVarMap_4819_);
lean_inc(v_idx_4820_);
lean_inc(v_varMap_4818_);
lean_inc(v_derivedValMap_4817_);
lean_inc(v_unconditionalBorrows_4816_);
lean_inc_ref(v_resetTargets_4815_);
v___x_4822_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4822_, 0, v_resetTargets_4815_);
lean_ctor_set(v___x_4822_, 1, v_unconditionalBorrows_4816_);
lean_ctor_set(v___x_4822_, 2, v_derivedValMap_4817_);
lean_ctor_set(v___x_4822_, 3, v_varMap_4818_);
lean_ctor_set(v___x_4822_, 4, v___x_4821_);
lean_ctor_set(v___x_4822_, 5, v_idx_4820_);
lean_inc_ref(v_k_4810_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_4810_, v___x_4822_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_4823_ = _res.v0;
v___y_4824_ = _res.v1;
}
lean_dec_ref_known(v___x_4822_, 6);
if (v___y_4824_ == 0)
{
size_t v___x_4825_; size_t v___x_4826_; uint8_t v___x_4827_; 
v___x_4825_ = lean_ptr_addr(v_k_4810_);
v___x_4826_ = lean_ptr_addr(v___y_4823_);
v___x_4827_ = lean_usize_dec_eq(v___x_4825_, v___x_4826_);
if (v___x_4827_ == 0)
{
lean_object* v___x_4829_; uint8_t v_isShared_4830_; uint8_t v_isSharedCheck_4835_; 
v_isSharedCheck_4835_ = !lean_is_exclusive(v_code_4772_);
if (v_isSharedCheck_4835_ == 0)
{
lean_object* v_unused_4836_; lean_object* v_unused_4837_; 
v_unused_4836_ = lean_ctor_get(v_code_4772_, 1);
lean_dec(v_unused_4836_);
v_unused_4837_ = lean_ctor_get(v_code_4772_, 0);
lean_dec(v_unused_4837_);
v___x_4829_ = v_code_4772_;
v_isShared_4830_ = v_isSharedCheck_4835_;
goto v_resetjp_4828_;
}
else
{
lean_dec(v_code_4772_);
v___x_4829_ = lean_box(0);
v_isShared_4830_ = v_isSharedCheck_4835_;
goto v_resetjp_4828_;
}
v_resetjp_4828_:
{
lean_object* v___x_4832_; 
if (v_isShared_4830_ == 0)
{
lean_ctor_set(v___x_4829_, 1, v___y_4823_);
lean_ctor_set(v___x_4829_, 0, v_fst_4812_);
v___x_4832_ = v___x_4829_;
goto v_reusejp_4831_;
}
else
{
lean_object* v_reuseFailAlloc_4834_; 
v_reuseFailAlloc_4834_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4834_, 0, v_fst_4812_);
lean_ctor_set(v_reuseFailAlloc_4834_, 1, v___y_4823_);
v___x_4832_ = v_reuseFailAlloc_4834_;
goto v_reusejp_4831_;
}
v_reusejp_4831_:
{
uint8_t v_tag_4833_; 
v_tag_4833_ = 0;
struct lean_results_1 _res = {v___x_4832_, v_tag_4833_};
return _res;
}
}
}
else
{
size_t v___x_4838_; size_t v___x_4839_; uint8_t v___x_4840_; 
v___x_4838_ = lean_ptr_addr(v_decl_4809_);
v___x_4839_ = lean_ptr_addr(v_fst_4812_);
v___x_4840_ = lean_usize_dec_eq(v___x_4838_, v___x_4839_);
if (v___x_4840_ == 0)
{
lean_object* v___x_4842_; uint8_t v_isShared_4843_; uint8_t v_isSharedCheck_4848_; 
v_isSharedCheck_4848_ = !lean_is_exclusive(v_code_4772_);
if (v_isSharedCheck_4848_ == 0)
{
lean_object* v_unused_4849_; lean_object* v_unused_4850_; 
v_unused_4849_ = lean_ctor_get(v_code_4772_, 1);
lean_dec(v_unused_4849_);
v_unused_4850_ = lean_ctor_get(v_code_4772_, 0);
lean_dec(v_unused_4850_);
v___x_4842_ = v_code_4772_;
v_isShared_4843_ = v_isSharedCheck_4848_;
goto v_resetjp_4841_;
}
else
{
lean_dec(v_code_4772_);
v___x_4842_ = lean_box(0);
v_isShared_4843_ = v_isSharedCheck_4848_;
goto v_resetjp_4841_;
}
v_resetjp_4841_:
{
lean_object* v___x_4845_; 
if (v_isShared_4843_ == 0)
{
lean_ctor_set(v___x_4842_, 1, v___y_4823_);
lean_ctor_set(v___x_4842_, 0, v_fst_4812_);
v___x_4845_ = v___x_4842_;
goto v_reusejp_4844_;
}
else
{
lean_object* v_reuseFailAlloc_4847_; 
v_reuseFailAlloc_4847_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4847_, 0, v_fst_4812_);
lean_ctor_set(v_reuseFailAlloc_4847_, 1, v___y_4823_);
v___x_4845_ = v_reuseFailAlloc_4847_;
goto v_reusejp_4844_;
}
v_reusejp_4844_:
{
uint8_t v_tag_4846_; 
v_tag_4846_ = 0;
struct lean_results_1 _res = {v___x_4845_, v_tag_4846_};
return _res;
}
}
}
else
{
uint8_t v_tag_4851_; 
lean_dec(v___y_4823_);
lean_dec_ref(v_fst_4812_);
v_tag_4851_ = 0;
struct lean_results_1 _res = {v_code_4772_, v_tag_4851_};
return _res;
}
}
}
else
{
lean_dec_ref(v_fst_4812_);
lean_dec_ref_known(v_code_4772_, 2);
struct lean_results_1 _res = {v___y_4823_, v___y_4824_};
return _res;
}
}
}
case 3:
{
lean_object* v_fvarId_4890_; lean_object* v_args_4891_; lean_object* v_jpLiveVarMap_4892_; lean_object* v___x_4893_; lean_object* v___y_4894_; uint8_t v___y_4895_; 
v_fvarId_4890_ = lean_ctor_get(v_code_4772_, 0);
v_args_4891_ = lean_ctor_get(v_code_4772_, 1);
lean_inc_ref(v_args_4891_);
v_jpLiveVarMap_4892_ = lean_ctor_get(v_a_4773_, 4);
v___x_4893_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(v_jpLiveVarMap_4892_, v_fvarId_4890_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_4893_, v_a_4773_);
v___y_4894_ = _res.v0;
v___y_4895_ = _res.v1;
}
if (v___y_4895_ == 0)
{
lean_object* v___x_4896_; lean_object* v___x_4897_; uint8_t v___x_4898_; lean_object* v___y_4899_; uint8_t v___y_4900_; 
v___x_4896_ = lean_st_ref_take(v_a_4774_);
lean_dec(v___x_4896_);
v___x_4897_ = lean_st_ref_put(v_a_4774_, v___y_4894_);
v___x_4898_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_4898_, v_fvarId_4890_, v_a_4776_);
v___y_4899_ = _res.v0;
v___y_4900_ = _res.v1;
}
if (v___y_4900_ == 0)
{
lean_object* v___y_4902_; 
if (!lean_is_scalar(v___y_4899_))
{
lean_object* v_val_4912_; 
v_val_4912_ = lean_ctor_get(v___y_4899_, 0);
lean_inc(v_val_4912_);
lean_dec_ref_known(v___y_4899_, 1);
v___y_4902_ = v_val_4912_;
goto v___jp_4901_;
}
else
{
lean_object* v___x_4910_; lean_object* v___x_4911_; 
v___x_4910_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11);
v___x_4911_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5(v___x_4910_);
v___y_4902_ = v___x_4911_;
goto v___jp_4901_;
}
v___jp_4901_:
{
lean_object* v_params_4903_; lean_object* v___y_4904_; uint8_t v___y_4905_; 
v_params_4903_ = lean_ctor_get(v___y_4902_, 2);
lean_inc_ref(v_params_4903_);
lean_dec_ref(v___y_4902_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_4891_, v_params_4903_, v_code_4772_, v_a_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_4904_ = _res.v0;
v___y_4905_ = _res.v1;
}
if (v___y_4905_ == 0)
{
lean_object* v___y_4906_; uint8_t v___y_4907_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_4891_, v_a_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_4906_ = _res.v0;
v___y_4907_ = _res.v1;
}
lean_dec_ref(v_args_4891_);
if (v___y_4907_ == 0)
{
uint8_t v_tag_4908_; 
lean_dec(v___y_4906_);
v_tag_4908_ = 0;
struct lean_results_1 _res = {v___y_4904_, v_tag_4908_};
return _res;
}
else
{
uint8_t v_tag_4909_; 
lean_dec(v___y_4904_);
v_tag_4909_ = 1;
struct lean_results_1 _res = {v___y_4906_, v_tag_4909_};
return _res;
}
}
else
{
lean_dec_ref(v_args_4891_);
struct lean_results_1 _res = {v___y_4904_, v___y_4905_};
return _res;
}
}
}
else
{
uint8_t v_tag_4913_; 
lean_dec_ref(v_args_4891_);
lean_dec_ref_known(v_code_4772_, 2);
v_tag_4913_ = 1;
struct lean_results_1 _res = {v___y_4899_, v_tag_4913_};
return _res;
}
}
else
{
uint8_t v_tag_4914_; 
lean_dec_ref(v_args_4891_);
lean_dec_ref_known(v_code_4772_, 2);
v_tag_4914_ = 1;
struct lean_results_1 _res = {v___y_4894_, v_tag_4914_};
return _res;
}
}
case 4:
{
lean_object* v_cases_4915_; lean_object* v_typeName_4916_; lean_object* v_resultType_4917_; lean_object* v_discr_4918_; lean_object* v_alts_4919_; size_t v_sz_4920_; size_t v___x_4921_; lean_object* v___y_4922_; uint8_t v___y_4923_; 
v_cases_4915_ = lean_ctor_get(v_code_4772_, 0);
v_typeName_4916_ = lean_ctor_get(v_cases_4915_, 0);
v_resultType_4917_ = lean_ctor_get(v_cases_4915_, 1);
v_discr_4918_ = lean_ctor_get(v_cases_4915_, 2);
v_alts_4919_ = lean_ctor_get(v_cases_4915_, 3);
v_sz_4920_ = lean_array_size(v_alts_4919_);
v___x_4921_ = ((size_t)0ULL);
lean_inc_ref(v_alts_4919_);
lean_inc_ref(v_cases_4915_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(v_cases_4915_, v_sz_4920_, v___x_4921_, v_alts_4919_, v_a_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_4922_ = _res.v0;
v___y_4923_ = _res.v1;
}
if (v___y_4923_ == 0)
{
lean_object* v___y_4925_; lean_object* v___x_4949_; lean_object* v___x_4950_; lean_object* v___x_4951_; uint8_t v___x_4952_; 
v___x_4949_ = lean_unsigned_to_nat(0u);
v___x_4950_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_4951_ = lean_array_get_size(v___y_4922_);
v___x_4952_ = lean_nat_dec_lt(v___x_4949_, v___x_4951_);
if (v___x_4952_ == 0)
{
v___y_4925_ = v___x_4950_;
goto v___jp_4924_;
}
else
{
size_t v___x_4953_; lean_object* v___x_4954_; 
v___x_4953_ = lean_usize_of_nat(v___x_4951_);
v___x_4954_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(v___y_4922_, v___x_4921_, v___x_4953_, v___x_4950_);
v___y_4925_ = v___x_4954_;
goto v___jp_4924_;
}
v___jp_4924_:
{
lean_object* v___x_4926_; lean_object* v___x_4927_; lean_object* v___y_4928_; uint8_t v___y_4929_; 
v___x_4926_ = lean_st_ref_take(v_a_4774_);
lean_dec(v___x_4926_);
v___x_4927_ = lean_st_ref_put(v_a_4774_, v___y_4925_);
lean_inc(v_discr_4918_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_discr_4918_, v_a_4773_, v_a_4774_);
v___y_4928_ = _res.v0;
v___y_4929_ = _res.v1;
}
if (v___y_4929_ == 0)
{
size_t v_sz_4930_; lean_object* v___y_4931_; uint8_t v___y_4932_; 
lean_dec(v___y_4928_);
v_sz_4930_ = lean_array_size(v___y_4922_);
lean_inc(v_discr_4918_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(v_discr_4918_, v_sz_4930_, v___x_4921_, v___y_4922_, v_a_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_4931_ = _res.v0;
v___y_4932_ = _res.v1;
}
if (v___y_4932_ == 0)
{
size_t v___x_4933_; size_t v___x_4934_; uint8_t v___x_4935_; 
v___x_4933_ = lean_ptr_addr(v_alts_4919_);
v___x_4934_ = lean_ptr_addr(v___y_4931_);
v___x_4935_ = lean_usize_dec_eq(v___x_4933_, v___x_4934_);
if (v___x_4935_ == 0)
{
lean_object* v___x_4937_; uint8_t v_isShared_4938_; uint8_t v_isSharedCheck_4944_; 
lean_inc(v_discr_4918_);
lean_inc_ref(v_resultType_4917_);
lean_inc(v_typeName_4916_);
v_isSharedCheck_4944_ = !lean_is_exclusive(v_code_4772_);
if (v_isSharedCheck_4944_ == 0)
{
lean_object* v_unused_4945_; 
v_unused_4945_ = lean_ctor_get(v_code_4772_, 0);
lean_dec(v_unused_4945_);
v___x_4937_ = v_code_4772_;
v_isShared_4938_ = v_isSharedCheck_4944_;
goto v_resetjp_4936_;
}
else
{
lean_dec(v_code_4772_);
v___x_4937_ = lean_box(0);
v_isShared_4938_ = v_isSharedCheck_4944_;
goto v_resetjp_4936_;
}
v_resetjp_4936_:
{
lean_object* v___x_4939_; lean_object* v___x_4941_; 
v___x_4939_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4939_, 0, v_typeName_4916_);
lean_ctor_set(v___x_4939_, 1, v_resultType_4917_);
lean_ctor_set(v___x_4939_, 2, v_discr_4918_);
lean_ctor_set(v___x_4939_, 3, v___y_4931_);
if (v_isShared_4938_ == 0)
{
lean_ctor_set(v___x_4937_, 0, v___x_4939_);
v___x_4941_ = v___x_4937_;
goto v_reusejp_4940_;
}
else
{
lean_object* v_reuseFailAlloc_4943_; 
v_reuseFailAlloc_4943_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4943_, 0, v___x_4939_);
v___x_4941_ = v_reuseFailAlloc_4943_;
goto v_reusejp_4940_;
}
v_reusejp_4940_:
{
uint8_t v_tag_4942_; 
v_tag_4942_ = 0;
struct lean_results_1 _res = {v___x_4941_, v_tag_4942_};
return _res;
}
}
}
else
{
uint8_t v_tag_4946_; 
lean_dec(v___y_4931_);
v_tag_4946_ = 0;
struct lean_results_1 _res = {v_code_4772_, v_tag_4946_};
return _res;
}
}
else
{
uint8_t v_tag_4947_; 
lean_dec_ref_known(v_code_4772_, 1);
v_tag_4947_ = 1;
struct lean_results_1 _res = {v___y_4931_, v_tag_4947_};
return _res;
}
}
else
{
uint8_t v_tag_4948_; 
lean_dec(v___y_4922_);
lean_dec_ref_known(v_code_4772_, 1);
v_tag_4948_ = 1;
struct lean_results_1 _res = {v___y_4928_, v_tag_4948_};
return _res;
}
}
}
else
{
uint8_t v_tag_4955_; 
lean_dec_ref_known(v_code_4772_, 1);
v_tag_4955_ = 1;
struct lean_results_1 _res = {v___y_4922_, v_tag_4955_};
return _res;
}
}
case 5:
{
lean_object* v_fvarId_4956_; lean_object* v___x_4957_; lean_object* v___y_4958_; uint8_t v___y_4959_; 
v_fvarId_4956_ = lean_ctor_get(v_code_4772_, 0);
v___x_4957_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_4957_, v_a_4773_);
v___y_4958_ = _res.v0;
v___y_4959_ = _res.v1;
}
if (v___y_4959_ == 0)
{
lean_object* v___x_4960_; lean_object* v___x_4961_; lean_object* v_varMap_4962_; lean_object* v___x_4963_; lean_object* v___y_4964_; uint8_t v___y_4965_; 
v___x_4960_ = lean_st_ref_take(v_a_4774_);
lean_dec(v___x_4960_);
v___x_4961_ = lean_st_ref_put(v_a_4774_, v___y_4958_);
v_varMap_4962_ = lean_ctor_get(v_a_4773_, 3);
v___x_4963_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_4962_, v_fvarId_4956_);
lean_inc(v_fvarId_4956_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_4956_, v_a_4773_, v_a_4774_);
v___y_4964_ = _res.v0;
v___y_4965_ = _res.v1;
}
if (v___y_4965_ == 0)
{
lean_object* v___x_4966_; uint8_t v_isPossibleRef_4967_; 
lean_dec(v___y_4964_);
v___x_4966_ = lean_st_ref_get(v_a_4774_);
v_isPossibleRef_4967_ = lean_ctor_get_uint8(v___x_4963_, sizeof(void*)*2);
if (v_isPossibleRef_4967_ == 0)
{
uint8_t v_tag_4968_; 
lean_dec(v___x_4966_);
lean_dec_ref(v___x_4963_);
v_tag_4968_ = 0;
struct lean_results_1 _res = {v_code_4772_, v_tag_4968_};
return _res;
}
else
{
uint8_t v_isDefiniteRef_4969_; uint8_t v_persistent_4970_; lean_object* v_borrows_4971_; uint8_t v___x_4972_; 
v_isDefiniteRef_4969_ = lean_ctor_get_uint8(v___x_4963_, sizeof(void*)*2 + 1);
v_persistent_4970_ = lean_ctor_get_uint8(v___x_4963_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_4963_);
v_borrows_4971_ = lean_ctor_get(v___x_4966_, 1);
lean_inc_ref(v_borrows_4971_);
lean_dec(v___x_4966_);
v___x_4972_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4971_, v_fvarId_4956_);
lean_dec_ref(v_borrows_4971_);
if (v___x_4972_ == 0)
{
uint8_t v_tag_4973_; 
v_tag_4973_ = 0;
struct lean_results_1 _res = {v_code_4772_, v_tag_4973_};
return _res;
}
else
{
lean_object* v___x_4974_; uint8_t v___y_4976_; 
lean_inc(v_fvarId_4956_);
v___x_4974_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_4969_ == 0)
{
v___y_4976_ = v___x_4972_;
goto v___jp_4975_;
}
else
{
uint8_t v___x_4979_; 
v___x_4979_ = 0;
v___y_4976_ = v___x_4979_;
goto v___jp_4975_;
}
v___jp_4975_:
{
lean_object* v___x_4977_; uint8_t v_tag_4978_; 
v___x_4977_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_4977_, 0, v_fvarId_4956_);
lean_ctor_set(v___x_4977_, 1, v___x_4974_);
lean_ctor_set(v___x_4977_, 2, v_code_4772_);
lean_ctor_set_uint8(v___x_4977_, sizeof(void*)*3, v___y_4976_);
lean_ctor_set_uint8(v___x_4977_, sizeof(void*)*3 + 1, v_persistent_4970_);
v_tag_4978_ = 0;
struct lean_results_1 _res = {v___x_4977_, v_tag_4978_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4980_; 
lean_dec_ref(v___x_4963_);
lean_dec_ref_known(v_code_4772_, 1);
v_tag_4980_ = 1;
struct lean_results_1 _res = {v___y_4964_, v_tag_4980_};
return _res;
}
}
else
{
uint8_t v_tag_4981_; 
lean_dec_ref_known(v_code_4772_, 1);
v_tag_4981_ = 1;
struct lean_results_1 _res = {v___y_4958_, v_tag_4981_};
return _res;
}
}
case 6:
{
lean_object* v___x_4982_; lean_object* v___y_4983_; uint8_t v___y_4984_; 
v___x_4982_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_4982_, v_a_4773_);
v___y_4983_ = _res.v0;
v___y_4984_ = _res.v1;
}
if (v___y_4984_ == 0)
{
lean_object* v___x_4985_; lean_object* v___x_4986_; uint8_t v_tag_4987_; 
v___x_4985_ = lean_st_ref_take(v_a_4774_);
lean_dec(v___x_4985_);
v___x_4986_ = lean_st_ref_put(v_a_4774_, v___y_4983_);
v_tag_4987_ = 0;
struct lean_results_1 _res = {v_code_4772_, v_tag_4987_};
return _res;
}
else
{
uint8_t v_tag_4988_; 
lean_dec_ref_known(v_code_4772_, 1);
v_tag_4988_ = 1;
struct lean_results_1 _res = {v___y_4983_, v_tag_4988_};
return _res;
}
}
case 8:
{
lean_object* v_fvarId_4989_; lean_object* v_i_4990_; lean_object* v_y_4991_; lean_object* v_k_4992_; lean_object* v___y_4993_; uint8_t v___y_4994_; 
v_fvarId_4989_ = lean_ctor_get(v_code_4772_, 0);
v_i_4990_ = lean_ctor_get(v_code_4772_, 1);
v_y_4991_ = lean_ctor_get(v_code_4772_, 2);
v_k_4992_ = lean_ctor_get(v_code_4772_, 3);
lean_inc_ref(v_k_4992_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_4992_, v_a_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_4993_ = _res.v0;
v___y_4994_ = _res.v1;
}
if (v___y_4994_ == 0)
{
lean_object* v___y_4995_; uint8_t v___y_4996_; 
lean_inc(v_fvarId_4989_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_4989_, v_a_4773_, v_a_4774_);
v___y_4995_ = _res.v0;
v___y_4996_ = _res.v1;
}
if (v___y_4996_ == 0)
{
size_t v___x_4997_; size_t v___x_4998_; uint8_t v___x_4999_; 
lean_dec(v___y_4995_);
v___x_4997_ = lean_ptr_addr(v_k_4992_);
v___x_4998_ = lean_ptr_addr(v___y_4993_);
v___x_4999_ = lean_usize_dec_eq(v___x_4997_, v___x_4998_);
if (v___x_4999_ == 0)
{
lean_object* v___x_5001_; uint8_t v_isShared_5002_; uint8_t v_isSharedCheck_5007_; 
lean_inc(v_y_4991_);
lean_inc(v_i_4990_);
lean_inc(v_fvarId_4989_);
v_isSharedCheck_5007_ = !lean_is_exclusive(v_code_4772_);
if (v_isSharedCheck_5007_ == 0)
{
lean_object* v_unused_5008_; lean_object* v_unused_5009_; lean_object* v_unused_5010_; lean_object* v_unused_5011_; 
v_unused_5008_ = lean_ctor_get(v_code_4772_, 3);
lean_dec(v_unused_5008_);
v_unused_5009_ = lean_ctor_get(v_code_4772_, 2);
lean_dec(v_unused_5009_);
v_unused_5010_ = lean_ctor_get(v_code_4772_, 1);
lean_dec(v_unused_5010_);
v_unused_5011_ = lean_ctor_get(v_code_4772_, 0);
lean_dec(v_unused_5011_);
v___x_5001_ = v_code_4772_;
v_isShared_5002_ = v_isSharedCheck_5007_;
goto v_resetjp_5000_;
}
else
{
lean_dec(v_code_4772_);
v___x_5001_ = lean_box(0);
v_isShared_5002_ = v_isSharedCheck_5007_;
goto v_resetjp_5000_;
}
v_resetjp_5000_:
{
lean_object* v___x_5004_; 
if (v_isShared_5002_ == 0)
{
lean_ctor_set(v___x_5001_, 3, v___y_4993_);
v___x_5004_ = v___x_5001_;
goto v_reusejp_5003_;
}
else
{
lean_object* v_reuseFailAlloc_5006_; 
v_reuseFailAlloc_5006_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5006_, 0, v_fvarId_4989_);
lean_ctor_set(v_reuseFailAlloc_5006_, 1, v_i_4990_);
lean_ctor_set(v_reuseFailAlloc_5006_, 2, v_y_4991_);
lean_ctor_set(v_reuseFailAlloc_5006_, 3, v___y_4993_);
v___x_5004_ = v_reuseFailAlloc_5006_;
goto v_reusejp_5003_;
}
v_reusejp_5003_:
{
uint8_t v_tag_5005_; 
v_tag_5005_ = 0;
struct lean_results_1 _res = {v___x_5004_, v_tag_5005_};
return _res;
}
}
}
else
{
uint8_t v_tag_5012_; 
lean_dec(v___y_4993_);
v_tag_5012_ = 0;
struct lean_results_1 _res = {v_code_4772_, v_tag_5012_};
return _res;
}
}
else
{
uint8_t v_tag_5013_; 
lean_dec(v___y_4993_);
lean_dec_ref_known(v_code_4772_, 4);
v_tag_5013_ = 1;
struct lean_results_1 _res = {v___y_4995_, v_tag_5013_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_4772_, 4);
struct lean_results_1 _res = {v___y_4993_, v___y_4994_};
return _res;
}
}
case 9:
{
lean_object* v_fvarId_5014_; lean_object* v_i_5015_; lean_object* v_offset_5016_; lean_object* v_y_5017_; lean_object* v_ty_5018_; lean_object* v_k_5019_; lean_object* v___y_5020_; uint8_t v___y_5021_; 
v_fvarId_5014_ = lean_ctor_get(v_code_4772_, 0);
v_i_5015_ = lean_ctor_get(v_code_4772_, 1);
v_offset_5016_ = lean_ctor_get(v_code_4772_, 2);
v_y_5017_ = lean_ctor_get(v_code_4772_, 3);
v_ty_5018_ = lean_ctor_get(v_code_4772_, 4);
v_k_5019_ = lean_ctor_get(v_code_4772_, 5);
lean_inc_ref(v_k_5019_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_5019_, v_a_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_5020_ = _res.v0;
v___y_5021_ = _res.v1;
}
if (v___y_5021_ == 0)
{
lean_object* v___y_5022_; uint8_t v___y_5023_; 
lean_inc(v_fvarId_5014_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_5014_, v_a_4773_, v_a_4774_);
v___y_5022_ = _res.v0;
v___y_5023_ = _res.v1;
}
if (v___y_5023_ == 0)
{
size_t v___x_5024_; size_t v___x_5025_; uint8_t v___x_5026_; 
lean_dec(v___y_5022_);
v___x_5024_ = lean_ptr_addr(v_k_5019_);
v___x_5025_ = lean_ptr_addr(v___y_5020_);
v___x_5026_ = lean_usize_dec_eq(v___x_5024_, v___x_5025_);
if (v___x_5026_ == 0)
{
lean_object* v___x_5028_; uint8_t v_isShared_5029_; uint8_t v_isSharedCheck_5034_; 
lean_inc_ref(v_ty_5018_);
lean_inc(v_y_5017_);
lean_inc(v_offset_5016_);
lean_inc(v_i_5015_);
lean_inc(v_fvarId_5014_);
v_isSharedCheck_5034_ = !lean_is_exclusive(v_code_4772_);
if (v_isSharedCheck_5034_ == 0)
{
lean_object* v_unused_5035_; lean_object* v_unused_5036_; lean_object* v_unused_5037_; lean_object* v_unused_5038_; lean_object* v_unused_5039_; lean_object* v_unused_5040_; 
v_unused_5035_ = lean_ctor_get(v_code_4772_, 5);
lean_dec(v_unused_5035_);
v_unused_5036_ = lean_ctor_get(v_code_4772_, 4);
lean_dec(v_unused_5036_);
v_unused_5037_ = lean_ctor_get(v_code_4772_, 3);
lean_dec(v_unused_5037_);
v_unused_5038_ = lean_ctor_get(v_code_4772_, 2);
lean_dec(v_unused_5038_);
v_unused_5039_ = lean_ctor_get(v_code_4772_, 1);
lean_dec(v_unused_5039_);
v_unused_5040_ = lean_ctor_get(v_code_4772_, 0);
lean_dec(v_unused_5040_);
v___x_5028_ = v_code_4772_;
v_isShared_5029_ = v_isSharedCheck_5034_;
goto v_resetjp_5027_;
}
else
{
lean_dec(v_code_4772_);
v___x_5028_ = lean_box(0);
v_isShared_5029_ = v_isSharedCheck_5034_;
goto v_resetjp_5027_;
}
v_resetjp_5027_:
{
lean_object* v___x_5031_; 
if (v_isShared_5029_ == 0)
{
lean_ctor_set(v___x_5028_, 5, v___y_5020_);
v___x_5031_ = v___x_5028_;
goto v_reusejp_5030_;
}
else
{
lean_object* v_reuseFailAlloc_5033_; 
v_reuseFailAlloc_5033_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5033_, 0, v_fvarId_5014_);
lean_ctor_set(v_reuseFailAlloc_5033_, 1, v_i_5015_);
lean_ctor_set(v_reuseFailAlloc_5033_, 2, v_offset_5016_);
lean_ctor_set(v_reuseFailAlloc_5033_, 3, v_y_5017_);
lean_ctor_set(v_reuseFailAlloc_5033_, 4, v_ty_5018_);
lean_ctor_set(v_reuseFailAlloc_5033_, 5, v___y_5020_);
v___x_5031_ = v_reuseFailAlloc_5033_;
goto v_reusejp_5030_;
}
v_reusejp_5030_:
{
uint8_t v_tag_5032_; 
v_tag_5032_ = 0;
struct lean_results_1 _res = {v___x_5031_, v_tag_5032_};
return _res;
}
}
}
else
{
uint8_t v_tag_5041_; 
lean_dec(v___y_5020_);
v_tag_5041_ = 0;
struct lean_results_1 _res = {v_code_4772_, v_tag_5041_};
return _res;
}
}
else
{
uint8_t v_tag_5042_; 
lean_dec(v___y_5020_);
lean_dec_ref_known(v_code_4772_, 6);
v_tag_5042_ = 1;
struct lean_results_1 _res = {v___y_5022_, v_tag_5042_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_4772_, 6);
struct lean_results_1 _res = {v___y_5020_, v___y_5021_};
return _res;
}
}
case 14:
{
lean_object* v_results_5043_; lean_object* v_fn_5044_; lean_object* v_args_5045_; lean_object* v_k_5046_; lean_object* v___y_5048_; lean_object* v___y_5049_; lean_object* v___x_5056_; lean_object* v___x_5057_; uint8_t v___x_5058_; 
v_results_5043_ = lean_ctor_get(v_code_4772_, 0);
v_fn_5044_ = lean_ctor_get(v_code_4772_, 1);
v_args_5045_ = lean_ctor_get(v_code_4772_, 2);
lean_inc_ref(v_args_5045_);
v_k_5046_ = lean_ctor_get(v_code_4772_, 3);
v___x_5056_ = lean_unsigned_to_nat(0u);
v___x_5057_ = lean_array_get_size(v_results_5043_);
v___x_5058_ = lean_nat_dec_lt(v___x_5056_, v___x_5057_);
if (v___x_5058_ == 0)
{
lean_object* v___y_5059_; uint8_t v___y_5060_; 
lean_inc_ref(v_k_5046_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_5046_, v_a_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_5059_ = _res.v0;
v___y_5060_ = _res.v1;
}
if (v___y_5060_ == 0)
{
lean_object* v___y_5061_; uint8_t v___y_5062_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_results_5043_, v___y_5059_, v_a_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_5061_ = _res.v0;
v___y_5062_ = _res.v1;
}
if (v___y_5062_ == 0)
{
lean_object* v___y_5063_; uint8_t v___y_5064_; 
lean_inc(v_fn_5044_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_5044_, v_a_4778_);
v___y_5063_ = _res.v0;
v___y_5064_ = _res.v1;
}
if (v___y_5064_ == 0)
{
lean_object* v___y_5066_; 
if (!lean_is_scalar(v___y_5063_))
{
lean_object* v_val_5086_; 
v_val_5086_ = lean_ctor_get(v___y_5063_, 0);
lean_inc(v_val_5086_);
lean_dec_ref_known(v___y_5063_, 1);
v___y_5066_ = v_val_5086_;
goto v___jp_5065_;
}
else
{
lean_object* v___x_5084_; lean_object* v___x_5085_; 
v___x_5084_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11);
v___x_5085_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1(v___x_5084_);
v___y_5066_ = v___x_5085_;
goto v___jp_5065_;
}
v___jp_5065_:
{
lean_object* v_params_5067_; lean_object* v___y_5068_; uint8_t v___y_5069_; 
v_params_5067_ = lean_ctor_get(v___y_5066_, 3);
lean_inc_ref_n(v_params_5067_, 2);
lean_dec_ref(v___y_5066_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(v_args_5045_, v_params_5067_, v___y_5061_, v_a_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_5068_ = _res.v0;
v___y_5069_ = _res.v1;
}
if (v___y_5069_ == 0)
{
size_t v___x_5070_; size_t v___x_5071_; uint8_t v___x_5072_; 
v___x_5070_ = lean_ptr_addr(v_k_5046_);
v___x_5071_ = lean_ptr_addr(v___y_5068_);
v___x_5072_ = lean_usize_dec_eq(v___x_5070_, v___x_5071_);
if (v___x_5072_ == 0)
{
lean_object* v___x_5074_; uint8_t v_isShared_5075_; uint8_t v_isSharedCheck_5079_; 
lean_inc(v_fn_5044_);
lean_inc_ref(v_results_5043_);
v_isSharedCheck_5079_ = !lean_is_exclusive(v_code_4772_);
if (v_isSharedCheck_5079_ == 0)
{
lean_object* v_unused_5080_; lean_object* v_unused_5081_; lean_object* v_unused_5082_; lean_object* v_unused_5083_; 
v_unused_5080_ = lean_ctor_get(v_code_4772_, 3);
lean_dec(v_unused_5080_);
v_unused_5081_ = lean_ctor_get(v_code_4772_, 2);
lean_dec(v_unused_5081_);
v_unused_5082_ = lean_ctor_get(v_code_4772_, 1);
lean_dec(v_unused_5082_);
v_unused_5083_ = lean_ctor_get(v_code_4772_, 0);
lean_dec(v_unused_5083_);
v___x_5074_ = v_code_4772_;
v_isShared_5075_ = v_isSharedCheck_5079_;
goto v_resetjp_5073_;
}
else
{
lean_dec(v_code_4772_);
v___x_5074_ = lean_box(0);
v_isShared_5075_ = v_isSharedCheck_5079_;
goto v_resetjp_5073_;
}
v_resetjp_5073_:
{
lean_object* v___x_5077_; 
lean_inc_ref(v_args_5045_);
if (v_isShared_5075_ == 0)
{
lean_ctor_set(v___x_5074_, 3, v___y_5068_);
v___x_5077_ = v___x_5074_;
goto v_reusejp_5076_;
}
else
{
lean_object* v_reuseFailAlloc_5078_; 
v_reuseFailAlloc_5078_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5078_, 0, v_results_5043_);
lean_ctor_set(v_reuseFailAlloc_5078_, 1, v_fn_5044_);
lean_ctor_set(v_reuseFailAlloc_5078_, 2, v_args_5045_);
lean_ctor_set(v_reuseFailAlloc_5078_, 3, v___y_5068_);
v___x_5077_ = v_reuseFailAlloc_5078_;
goto v_reusejp_5076_;
}
v_reusejp_5076_:
{
v___y_5048_ = v_params_5067_;
v___y_5049_ = v___x_5077_;
goto v___jp_5047_;
}
}
}
else
{
lean_dec(v___y_5068_);
v___y_5048_ = v_params_5067_;
v___y_5049_ = v_code_4772_;
goto v___jp_5047_;
}
}
else
{
lean_dec_ref(v_params_5067_);
lean_dec_ref(v_args_5045_);
lean_dec_ref_known(v_code_4772_, 4);
struct lean_results_1 _res = {v___y_5068_, v___y_5069_};
return _res;
}
}
}
else
{
uint8_t v_tag_5087_; 
lean_dec(v___y_5061_);
lean_dec_ref(v_args_5045_);
lean_dec_ref_known(v_code_4772_, 4);
v_tag_5087_ = 1;
struct lean_results_1 _res = {v___y_5063_, v_tag_5087_};
return _res;
}
}
else
{
lean_dec_ref(v_args_5045_);
lean_dec_ref_known(v_code_4772_, 4);
struct lean_results_1 _res = {v___y_5061_, v___y_5062_};
return _res;
}
}
else
{
lean_dec_ref(v_args_5045_);
lean_dec_ref_known(v_code_4772_, 4);
struct lean_results_1 _res = {v___y_5059_, v___y_5060_};
return _res;
}
}
else
{
size_t v___x_5088_; size_t v___x_5089_; lean_object* v___x_5090_; lean_object* v___y_5092_; lean_object* v___y_5093_; lean_object* v___y_5100_; uint8_t v___y_5101_; 
v___x_5088_ = ((size_t)0ULL);
v___x_5089_ = lean_usize_of_nat(v___x_5057_);
lean_inc_ref(v_a_4773_);
v___x_5090_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_results_5043_, v___x_5088_, v___x_5089_, v_a_4773_);
lean_inc_ref(v_k_5046_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_5046_, v___x_5090_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_5100_ = _res.v0;
v___y_5101_ = _res.v1;
}
if (v___y_5101_ == 0)
{
lean_object* v___y_5102_; uint8_t v___y_5103_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_results_5043_, v___y_5100_, v___x_5090_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_5102_ = _res.v0;
v___y_5103_ = _res.v1;
}
if (v___y_5103_ == 0)
{
lean_object* v___y_5104_; uint8_t v___y_5105_; 
lean_inc(v_fn_5044_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_5044_, v_a_4778_);
v___y_5104_ = _res.v0;
v___y_5105_ = _res.v1;
}
if (v___y_5105_ == 0)
{
lean_object* v___y_5107_; 
if (!lean_is_scalar(v___y_5104_))
{
lean_object* v_val_5127_; 
v_val_5127_ = lean_ctor_get(v___y_5104_, 0);
lean_inc(v_val_5127_);
lean_dec_ref_known(v___y_5104_, 1);
v___y_5107_ = v_val_5127_;
goto v___jp_5106_;
}
else
{
lean_object* v___x_5125_; lean_object* v___x_5126_; 
v___x_5125_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11);
v___x_5126_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1(v___x_5125_);
v___y_5107_ = v___x_5126_;
goto v___jp_5106_;
}
v___jp_5106_:
{
lean_object* v_params_5108_; lean_object* v___y_5109_; uint8_t v___y_5110_; 
v_params_5108_ = lean_ctor_get(v___y_5107_, 3);
lean_inc_ref_n(v_params_5108_, 2);
lean_dec_ref(v___y_5107_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(v_args_5045_, v_params_5108_, v___y_5102_, v___x_5090_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_5109_ = _res.v0;
v___y_5110_ = _res.v1;
}
if (v___y_5110_ == 0)
{
size_t v___x_5111_; size_t v___x_5112_; uint8_t v___x_5113_; 
v___x_5111_ = lean_ptr_addr(v_k_5046_);
v___x_5112_ = lean_ptr_addr(v___y_5109_);
v___x_5113_ = lean_usize_dec_eq(v___x_5111_, v___x_5112_);
if (v___x_5113_ == 0)
{
lean_object* v___x_5115_; uint8_t v_isShared_5116_; uint8_t v_isSharedCheck_5120_; 
lean_inc(v_fn_5044_);
lean_inc_ref(v_results_5043_);
v_isSharedCheck_5120_ = !lean_is_exclusive(v_code_4772_);
if (v_isSharedCheck_5120_ == 0)
{
lean_object* v_unused_5121_; lean_object* v_unused_5122_; lean_object* v_unused_5123_; lean_object* v_unused_5124_; 
v_unused_5121_ = lean_ctor_get(v_code_4772_, 3);
lean_dec(v_unused_5121_);
v_unused_5122_ = lean_ctor_get(v_code_4772_, 2);
lean_dec(v_unused_5122_);
v_unused_5123_ = lean_ctor_get(v_code_4772_, 1);
lean_dec(v_unused_5123_);
v_unused_5124_ = lean_ctor_get(v_code_4772_, 0);
lean_dec(v_unused_5124_);
v___x_5115_ = v_code_4772_;
v_isShared_5116_ = v_isSharedCheck_5120_;
goto v_resetjp_5114_;
}
else
{
lean_dec(v_code_4772_);
v___x_5115_ = lean_box(0);
v_isShared_5116_ = v_isSharedCheck_5120_;
goto v_resetjp_5114_;
}
v_resetjp_5114_:
{
lean_object* v___x_5118_; 
lean_inc_ref(v_args_5045_);
if (v_isShared_5116_ == 0)
{
lean_ctor_set(v___x_5115_, 3, v___y_5109_);
v___x_5118_ = v___x_5115_;
goto v_reusejp_5117_;
}
else
{
lean_object* v_reuseFailAlloc_5119_; 
v_reuseFailAlloc_5119_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5119_, 0, v_results_5043_);
lean_ctor_set(v_reuseFailAlloc_5119_, 1, v_fn_5044_);
lean_ctor_set(v_reuseFailAlloc_5119_, 2, v_args_5045_);
lean_ctor_set(v_reuseFailAlloc_5119_, 3, v___y_5109_);
v___x_5118_ = v_reuseFailAlloc_5119_;
goto v_reusejp_5117_;
}
v_reusejp_5117_:
{
v___y_5092_ = v_params_5108_;
v___y_5093_ = v___x_5118_;
goto v___jp_5091_;
}
}
}
else
{
lean_dec(v___y_5109_);
v___y_5092_ = v_params_5108_;
v___y_5093_ = v_code_4772_;
goto v___jp_5091_;
}
}
else
{
lean_dec_ref(v_params_5108_);
lean_dec_ref(v___x_5090_);
lean_dec_ref(v_args_5045_);
lean_dec_ref_known(v_code_4772_, 4);
struct lean_results_1 _res = {v___y_5109_, v___y_5110_};
return _res;
}
}
}
else
{
uint8_t v_tag_5128_; 
lean_dec(v___y_5102_);
lean_dec_ref(v___x_5090_);
lean_dec_ref(v_args_5045_);
lean_dec_ref_known(v_code_4772_, 4);
v_tag_5128_ = 1;
struct lean_results_1 _res = {v___y_5104_, v_tag_5128_};
return _res;
}
}
else
{
lean_dec_ref(v___x_5090_);
lean_dec_ref(v_args_5045_);
lean_dec_ref_known(v_code_4772_, 4);
struct lean_results_1 _res = {v___y_5102_, v___y_5103_};
return _res;
}
}
else
{
lean_dec_ref(v___x_5090_);
lean_dec_ref(v_args_5045_);
lean_dec_ref_known(v_code_4772_, 4);
struct lean_results_1 _res = {v___y_5100_, v___y_5101_};
return _res;
}
v___jp_5091_:
{
lean_object* v___y_5094_; uint8_t v___y_5095_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_5045_, v___y_5092_, v___y_5093_, v___x_5090_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_5094_ = _res.v0;
v___y_5095_ = _res.v1;
}
if (v___y_5095_ == 0)
{
lean_object* v___y_5096_; uint8_t v___y_5097_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_5045_, v___x_5090_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_5096_ = _res.v0;
v___y_5097_ = _res.v1;
}
lean_dec_ref(v___x_5090_);
lean_dec_ref(v_args_5045_);
if (v___y_5097_ == 0)
{
uint8_t v_tag_5098_; 
lean_dec(v___y_5096_);
v_tag_5098_ = 0;
struct lean_results_1 _res = {v___y_5094_, v_tag_5098_};
return _res;
}
else
{
uint8_t v_tag_5099_; 
lean_dec(v___y_5094_);
v_tag_5099_ = 1;
struct lean_results_1 _res = {v___y_5096_, v_tag_5099_};
return _res;
}
}
else
{
lean_dec_ref(v___x_5090_);
lean_dec_ref(v_args_5045_);
struct lean_results_1 _res = {v___y_5094_, v___y_5095_};
return _res;
}
}
}
v___jp_5047_:
{
lean_object* v___y_5050_; uint8_t v___y_5051_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_5045_, v___y_5048_, v___y_5049_, v_a_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_5050_ = _res.v0;
v___y_5051_ = _res.v1;
}
if (v___y_5051_ == 0)
{
lean_object* v___y_5052_; uint8_t v___y_5053_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_5045_, v_a_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_5052_ = _res.v0;
v___y_5053_ = _res.v1;
}
lean_dec_ref(v_args_5045_);
if (v___y_5053_ == 0)
{
uint8_t v_tag_5054_; 
lean_dec(v___y_5052_);
v_tag_5054_ = 0;
struct lean_results_1 _res = {v___y_5050_, v_tag_5054_};
return _res;
}
else
{
uint8_t v_tag_5055_; 
lean_dec(v___y_5050_);
v_tag_5055_ = 1;
struct lean_results_1 _res = {v___y_5052_, v_tag_5055_};
return _res;
}
}
else
{
lean_dec_ref(v_args_5045_);
struct lean_results_1 _res = {v___y_5050_, v___y_5051_};
return _res;
}
}
}
case 15:
{
lean_object* v_args_5129_; lean_object* v___x_5130_; lean_object* v___y_5131_; uint8_t v___y_5132_; 
v_args_5129_ = lean_ctor_get(v_code_4772_, 0);
lean_inc_ref(v_args_5129_);
v___x_5130_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_5130_, v_a_4773_);
v___y_5131_ = _res.v0;
v___y_5132_ = _res.v1;
}
if (v___y_5132_ == 0)
{
lean_object* v___x_5133_; lean_object* v___x_5134_; lean_object* v___y_5135_; uint8_t v___y_5136_; 
v___x_5133_ = lean_st_ref_take(v_a_4774_);
lean_dec(v___x_5133_);
v___x_5134_ = lean_st_ref_put(v_a_4774_, v___y_5131_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_5129_, v_code_4772_, v_a_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_5135_ = _res.v0;
v___y_5136_ = _res.v1;
}
if (v___y_5136_ == 0)
{
lean_object* v___y_5137_; uint8_t v___y_5138_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_5129_, v_a_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
v___y_5137_ = _res.v0;
v___y_5138_ = _res.v1;
}
lean_dec_ref(v_args_5129_);
if (v___y_5138_ == 0)
{
uint8_t v_tag_5139_; 
lean_dec(v___y_5137_);
v_tag_5139_ = 0;
struct lean_results_1 _res = {v___y_5135_, v_tag_5139_};
return _res;
}
else
{
uint8_t v_tag_5140_; 
lean_dec(v___y_5135_);
v_tag_5140_ = 1;
struct lean_results_1 _res = {v___y_5137_, v_tag_5140_};
return _res;
}
}
else
{
lean_dec_ref(v_args_5129_);
struct lean_results_1 _res = {v___y_5135_, v___y_5136_};
return _res;
}
}
else
{
uint8_t v_tag_5141_; 
lean_dec_ref(v_args_5129_);
lean_dec_ref_known(v_code_4772_, 1);
v_tag_5141_ = 1;
struct lean_results_1 _res = {v___y_5131_, v_tag_5141_};
return _res;
}
}
default: 
{
lean_object* v___x_5142_; 
lean_dec_ref(v_code_4772_);
v___x_5142_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(v___x_5142_, v_a_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(lean_object* v_cases_5145_, size_t v_sz_5146_, size_t v_i_5147_, lean_object* v_bs_5148_, lean_object* v___y_5149_, lean_object* v___y_5150_, lean_object* v___y_5151_, lean_object* v___y_5152_, lean_object* v___y_5153_, lean_object* v___y_5154_){
_start:
{
uint8_t v___x_5156_; 
v___x_5156_ = lean_usize_dec_lt(v_i_5147_, v_sz_5146_);
if (v___x_5156_ == 0)
{
uint8_t v_tag_5157_; 
lean_dec_ref(v_cases_5145_);
v_tag_5157_ = 0;
struct lean_results_1 _res = {v_bs_5148_, v_tag_5157_};
return _res;
}
else
{
lean_object* v_v_5158_; lean_object* v___x_5159_; lean_object* v_bs_x27_5160_; lean_object* v___x_5161_; lean_object* v_a_5163_; lean_object* v___x_5173_; lean_object* v___x_5174_; lean_object* v___x_5175_; 
v_v_5158_ = lean_array_uget(v_bs_5148_, v_i_5147_);
v___x_5159_ = lean_unsigned_to_nat(0u);
v_bs_x27_5160_ = lean_array_uset(v_bs_5148_, v_i_5147_, v___x_5159_);
v___x_5161_ = lean_st_ref_get(v___y_5150_);
v___x_5173_ = lean_st_ref_take(v___y_5150_);
lean_dec(v___x_5173_);
v___x_5174_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5175_ = lean_st_ref_put(v___y_5150_, v___x_5174_);
if (lean_obj_tag(v_v_5158_) == 1)
{
lean_object* v_info_5176_; lean_object* v_code_5177_; lean_object* v_discr_5178_; lean_object* v_resetTargets_5179_; lean_object* v_unconditionalBorrows_5180_; lean_object* v_derivedValMap_5181_; lean_object* v_varMap_5182_; lean_object* v_jpLiveVarMap_5183_; lean_object* v_idx_5184_; lean_object* v___y_5186_; lean_object* v___x_5194_; 
v_info_5176_ = lean_ctor_get(v_v_5158_, 0);
v_code_5177_ = lean_ctor_get(v_v_5158_, 1);
v_discr_5178_ = lean_ctor_get(v_cases_5145_, 2);
v_resetTargets_5179_ = lean_ctor_get(v___y_5149_, 0);
v_unconditionalBorrows_5180_ = lean_ctor_get(v___y_5149_, 1);
v_derivedValMap_5181_ = lean_ctor_get(v___y_5149_, 2);
v_varMap_5182_ = lean_ctor_get(v___y_5149_, 3);
v_jpLiveVarMap_5183_ = lean_ctor_get(v___y_5149_, 4);
v_idx_5184_ = lean_ctor_get(v___y_5149_, 5);
v___x_5194_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_varMap_5182_, v_discr_5178_);
if (!lean_is_scalar(v___x_5194_))
{
lean_object* v_val_5195_; lean_object* v___x_5197_; uint8_t v_isShared_5198_; uint8_t v_isSharedCheck_5216_; 
v_val_5195_ = lean_ctor_get(v___x_5194_, 0);
v_isSharedCheck_5216_ = !lean_is_exclusive(v___x_5194_);
if (v_isSharedCheck_5216_ == 0)
{
v___x_5197_ = v___x_5194_;
v_isShared_5198_ = v_isSharedCheck_5216_;
goto v_resetjp_5196_;
}
else
{
lean_inc(v_val_5195_);
lean_dec(v___x_5194_);
v___x_5197_ = lean_box(0);
v_isShared_5198_ = v_isSharedCheck_5216_;
goto v_resetjp_5196_;
}
v_resetjp_5196_:
{
uint8_t v_persistent_5199_; lean_object* v___x_5201_; uint8_t v_isShared_5202_; uint8_t v_isSharedCheck_5213_; 
v_persistent_5199_ = lean_ctor_get_uint8(v_val_5195_, sizeof(void*)*2 + 2);
v_isSharedCheck_5213_ = !lean_is_exclusive(v_val_5195_);
if (v_isSharedCheck_5213_ == 0)
{
lean_object* v_unused_5214_; lean_object* v_unused_5215_; 
v_unused_5214_ = lean_ctor_get(v_val_5195_, 1);
lean_dec(v_unused_5214_);
v_unused_5215_ = lean_ctor_get(v_val_5195_, 0);
lean_dec(v_unused_5215_);
v___x_5201_ = v_val_5195_;
v_isShared_5202_ = v_isSharedCheck_5213_;
goto v_resetjp_5200_;
}
else
{
lean_dec(v_val_5195_);
v___x_5201_ = lean_box(0);
v_isShared_5202_ = v_isSharedCheck_5213_;
goto v_resetjp_5200_;
}
v_resetjp_5200_:
{
uint8_t v___x_5203_; lean_object* v___x_5204_; lean_object* v___x_5205_; lean_object* v___x_5207_; 
v___x_5203_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_info_5176_);
v___x_5204_ = lean_unsigned_to_nat(1u);
v___x_5205_ = lean_nat_add(v_idx_5184_, v___x_5204_);
lean_inc_ref(v_info_5176_);
if (v_isShared_5198_ == 0)
{
lean_ctor_set(v___x_5197_, 0, v_info_5176_);
v___x_5207_ = v___x_5197_;
goto v_reusejp_5206_;
}
else
{
lean_object* v_reuseFailAlloc_5212_; 
v_reuseFailAlloc_5212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5212_, 0, v_info_5176_);
v___x_5207_ = v_reuseFailAlloc_5212_;
goto v_reusejp_5206_;
}
v_reusejp_5206_:
{
lean_object* v___x_5209_; 
if (v_isShared_5202_ == 0)
{
lean_ctor_set(v___x_5201_, 1, v___x_5207_);
lean_ctor_set(v___x_5201_, 0, v___x_5205_);
v___x_5209_ = v___x_5201_;
goto v_reusejp_5208_;
}
else
{
lean_object* v_reuseFailAlloc_5211_; 
v_reuseFailAlloc_5211_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_5211_, 0, v___x_5205_);
lean_ctor_set(v_reuseFailAlloc_5211_, 1, v___x_5207_);
lean_ctor_set_uint8(v_reuseFailAlloc_5211_, sizeof(void*)*2 + 2, v_persistent_5199_);
v___x_5209_ = v_reuseFailAlloc_5211_;
goto v_reusejp_5208_;
}
v_reusejp_5208_:
{
lean_object* v___x_5210_; 
lean_ctor_set_uint8(v___x_5209_, sizeof(void*)*2, v___x_5203_);
lean_ctor_set_uint8(v___x_5209_, sizeof(void*)*2 + 1, v___x_5203_);
lean_inc(v_varMap_5182_);
lean_inc(v_discr_5178_);
v___x_5210_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_5178_, v___x_5209_, v_varMap_5182_);
v___y_5186_ = v___x_5210_;
goto v___jp_5185_;
}
}
}
}
}
else
{
lean_inc(v_varMap_5182_);
v___y_5186_ = v_varMap_5182_;
goto v___jp_5185_;
}
v___jp_5185_:
{
lean_object* v___x_5187_; lean_object* v___x_5188_; lean_object* v___x_5189_; lean_object* v___y_5190_; uint8_t v___y_5191_; 
v___x_5187_ = lean_unsigned_to_nat(1u);
v___x_5188_ = lean_nat_add(v_idx_5184_, v___x_5187_);
lean_inc(v_jpLiveVarMap_5183_);
lean_inc(v_derivedValMap_5181_);
lean_inc(v_unconditionalBorrows_5180_);
lean_inc_ref(v_resetTargets_5179_);
v___x_5189_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5189_, 0, v_resetTargets_5179_);
lean_ctor_set(v___x_5189_, 1, v_unconditionalBorrows_5180_);
lean_ctor_set(v___x_5189_, 2, v_derivedValMap_5181_);
lean_ctor_set(v___x_5189_, 3, v___y_5186_);
lean_ctor_set(v___x_5189_, 4, v_jpLiveVarMap_5183_);
lean_ctor_set(v___x_5189_, 5, v___x_5188_);
lean_inc_ref(v_code_5177_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5177_, v___x_5189_, v___y_5150_, v___y_5151_, v___y_5152_, v___y_5153_, v___y_5154_);
v___y_5190_ = _res.v0;
v___y_5191_ = _res.v1;
}
lean_dec_ref_known(v___x_5189_, 6);
if (v___y_5191_ == 0)
{
lean_object* v___x_5192_; 
v___x_5192_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_5158_, v___y_5190_);
v_a_5163_ = v___x_5192_;
goto v___jp_5162_;
}
else
{
uint8_t v_tag_5193_; 
lean_dec_ref_known(v_v_5158_, 2);
lean_dec(v___x_5161_);
lean_dec_ref(v_bs_x27_5160_);
lean_dec_ref(v_cases_5145_);
v_tag_5193_ = 1;
struct lean_results_1 _res = {v___y_5190_, v_tag_5193_};
return _res;
}
}
}
else
{
lean_object* v_code_5217_; lean_object* v___y_5218_; uint8_t v___y_5219_; 
v_code_5217_ = lean_ctor_get(v_v_5158_, 0);
lean_inc_ref(v_code_5217_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5217_, v___y_5149_, v___y_5150_, v___y_5151_, v___y_5152_, v___y_5153_, v___y_5154_);
v___y_5218_ = _res.v0;
v___y_5219_ = _res.v1;
}
if (v___y_5219_ == 0)
{
lean_object* v___x_5220_; 
v___x_5220_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_5158_, v___y_5218_);
v_a_5163_ = v___x_5220_;
goto v___jp_5162_;
}
else
{
uint8_t v_tag_5221_; 
lean_dec_ref_known(v_v_5158_, 1);
lean_dec(v___x_5161_);
lean_dec_ref(v_bs_x27_5160_);
lean_dec_ref(v_cases_5145_);
v_tag_5221_ = 1;
struct lean_results_1 _res = {v___y_5218_, v_tag_5221_};
return _res;
}
}
v___jp_5162_:
{
lean_object* v___x_5164_; lean_object* v___x_5165_; lean_object* v___x_5166_; lean_object* v___x_5167_; size_t v___x_5168_; size_t v___x_5169_; lean_object* v___x_5170_; 
v___x_5164_ = lean_st_ref_get(v___y_5150_);
v___x_5165_ = lean_st_ref_take(v___y_5150_);
lean_dec(v___x_5165_);
v___x_5166_ = lean_st_ref_put(v___y_5150_, v___x_5161_);
v___x_5167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5167_, 0, v_a_5163_);
lean_ctor_set(v___x_5167_, 1, v___x_5164_);
v___x_5168_ = ((size_t)1ULL);
v___x_5169_ = lean_usize_add(v_i_5147_, v___x_5168_);
v___x_5170_ = lean_array_uset(v_bs_x27_5160_, v_i_5147_, v___x_5167_);
v_i_5147_ = v___x_5169_;
v_bs_5148_ = v___x_5170_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6___boxed(lean_object* v_cases_5222_, lean_object* v_sz_5223_, lean_object* v_i_5224_, lean_object* v_bs_5225_, lean_object* v___y_5226_, lean_object* v___y_5227_, lean_object* v___y_5228_, lean_object* v___y_5229_, lean_object* v___y_5230_, lean_object* v___y_5231_, lean_object* v___y_5232_){
_start:
{
size_t v_sz_boxed_5233_; size_t v_i_boxed_5234_; lean_object* v_res_5235_; 
v_sz_boxed_5233_ = lean_unbox_usize(v_sz_5223_);
lean_dec(v_sz_5223_);
v_i_boxed_5234_ = lean_unbox_usize(v_i_5224_);
lean_dec(v_i_5224_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(v_cases_5222_, v_sz_boxed_5233_, v_i_boxed_5234_, v_bs_5225_, v___y_5226_, v___y_5227_, v___y_5228_, v___y_5229_, v___y_5230_, v___y_5231_);
v_res_5235_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5235_, 0, _res.v0);
}
lean_dec(v___y_5231_);
lean_dec_ref(v___y_5230_);
lean_dec(v___y_5229_);
lean_dec_ref(v___y_5228_);
lean_dec(v___y_5227_);
lean_dec_ref(v___y_5226_);
return v_res_5235_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___boxed(lean_object* v_code_5236_, lean_object* v_a_5237_, lean_object* v_a_5238_, lean_object* v_a_5239_, lean_object* v_a_5240_, lean_object* v_a_5241_, lean_object* v_a_5242_, lean_object* v_a_5243_){
_start:
{
lean_object* v_res_5244_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5236_, v_a_5237_, v_a_5238_, v_a_5239_, v_a_5240_, v_a_5241_, v_a_5242_);
v_res_5244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5244_, 0, _res.v0);
}
lean_dec(v_a_5242_);
lean_dec_ref(v_a_5241_);
lean_dec(v_a_5240_);
lean_dec_ref(v_a_5239_);
lean_dec(v_a_5238_);
lean_dec_ref(v_a_5237_);
return v_res_5244_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1(lean_object* v_00_u03b2_5245_, lean_object* v_m_5246_, lean_object* v_a_5247_, lean_object* v_b_5248_){
_start:
{
lean_object* v___x_5249_; 
v___x_5249_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(v_m_5246_, v_a_5247_, v_b_5248_);
return v___x_5249_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_5250_, lean_object* v_a_5251_, lean_object* v_b_5252_, lean_object* v_x_5253_){
_start:
{
lean_object* v___x_5254_; 
v___x_5254_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(v_a_5251_, v_b_5252_, v_x_5253_);
return v___x_5254_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(lean_object* v_decl_5255_, lean_object* v_code_5256_, lean_object* v_a_5257_, lean_object* v_a_5258_, lean_object* v_a_5259_, lean_object* v_a_5260_, lean_object* v_a_5261_, lean_object* v_a_5262_){
_start:
{
lean_object* v_toSignature_5264_; lean_object* v_params_5265_; lean_object* v___x_5266_; lean_object* v___x_5267_; uint8_t v___x_5268_; 
v_toSignature_5264_ = lean_ctor_get(v_decl_5255_, 0);
v_params_5265_ = lean_ctor_get(v_toSignature_5264_, 3);
v___x_5266_ = lean_unsigned_to_nat(0u);
v___x_5267_ = lean_array_get_size(v_params_5265_);
v___x_5268_ = lean_nat_dec_lt(v___x_5266_, v___x_5267_);
if (v___x_5268_ == 0)
{
lean_object* v___y_5269_; uint8_t v___y_5270_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5256_, v_a_5257_, v_a_5258_, v_a_5259_, v_a_5260_, v_a_5261_, v_a_5262_);
v___y_5269_ = _res.v0;
v___y_5270_ = _res.v1;
}
if (v___y_5270_ == 0)
{
return l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_5265_, v___y_5269_, v_a_5257_, v_a_5258_, v_a_5259_, v_a_5260_, v_a_5261_, v_a_5262_);
}
else
{
struct lean_results_1 _res = {v___y_5269_, v___y_5270_};
return _res;
}
}
else
{
size_t v___x_5273_; size_t v___x_5274_; lean_object* v___x_5275_; lean_object* v___y_5276_; uint8_t v___y_5277_; 
v___x_5273_ = ((size_t)0ULL);
v___x_5274_ = lean_usize_of_nat(v___x_5267_);
lean_inc_ref(v_a_5257_);
v___x_5275_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_params_5265_, v___x_5273_, v___x_5274_, v_a_5257_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5256_, v___x_5275_, v_a_5258_, v_a_5259_, v_a_5260_, v_a_5261_, v_a_5262_);
v___y_5276_ = _res.v0;
v___y_5277_ = _res.v1;
}
if (v___y_5277_ == 0)
{
lean_object* v___y_5278_; uint8_t v___y_5279_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_5265_, v___y_5276_, v___x_5275_, v_a_5258_, v_a_5259_, v_a_5260_, v_a_5261_, v_a_5262_);
v___y_5278_ = _res.v0;
v___y_5279_ = _res.v1;
}
lean_dec_ref(v___x_5275_);
struct lean_results_1 _res = {v___y_5278_, v___y_5279_};
return _res;
}
else
{
lean_dec_ref(v___x_5275_);
struct lean_results_1 _res = {v___y_5276_, v___y_5277_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go___boxed(lean_object* v_decl_5280_, lean_object* v_code_5281_, lean_object* v_a_5282_, lean_object* v_a_5283_, lean_object* v_a_5284_, lean_object* v_a_5285_, lean_object* v_a_5286_, lean_object* v_a_5287_, lean_object* v_a_5288_){
_start:
{
lean_object* v_res_5289_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(v_decl_5280_, v_code_5281_, v_a_5282_, v_a_5283_, v_a_5284_, v_a_5285_, v_a_5286_, v_a_5287_);
v_res_5289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5289_, 0, _res.v0);
}
lean_dec(v_a_5287_);
lean_dec_ref(v_a_5286_);
lean_dec(v_a_5285_);
lean_dec_ref(v_a_5284_);
lean_dec(v_a_5283_);
lean_dec_ref(v_a_5282_);
lean_dec_ref(v_decl_5280_);
return v_res_5289_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(lean_object* v_f_5290_, lean_object* v_v_5291_, lean_object* v___y_5292_, lean_object* v___y_5293_, lean_object* v___y_5294_, lean_object* v___y_5295_){
_start:
{
if (lean_ptr_tag(v_v_5291_) == 0)
{
lean_object* v_code_5297_; lean_object* v___x_5299_; uint8_t v_isShared_5300_; uint8_t v_isSharedCheck_5309_; 
v_code_5297_ = lean_ctor_get(v_v_5291_, 0);
v_isSharedCheck_5309_ = !lean_is_exclusive(v_v_5291_);
if (v_isSharedCheck_5309_ == 0)
{
v___x_5299_ = v_v_5291_;
v_isShared_5300_ = v_isSharedCheck_5309_;
goto v_resetjp_5298_;
}
else
{
lean_inc(v_code_5297_);
lean_dec(v_v_5291_);
v___x_5299_ = lean_box(0);
v_isShared_5300_ = v_isSharedCheck_5309_;
goto v_resetjp_5298_;
}
v_resetjp_5298_:
{
lean_object* v___x_5301_; 
lean_inc(v___y_5295_);
lean_inc_ref(v___y_5294_);
lean_inc(v___y_5293_);
lean_inc_ref(v___y_5292_);
v___x_5301_ = lean_apply_6(v_f_5290_, v_code_5297_, v___y_5292_, v___y_5293_, v___y_5294_, v___y_5295_, lean_box(0));
if (lean_ptr_tag(v___x_5301_) == 0)
{
lean_object* v_a_5302_; lean_object* v___x_5304_; 
v_a_5302_ = lean_ctor_get(v___x_5301_, 0);
lean_inc(v_a_5302_);
lean_dec_ref_known(v___x_5301_, 1);
if (v_isShared_5300_ == 0)
{
lean_ctor_set(v___x_5299_, 0, v_a_5302_);
v___x_5304_ = v___x_5299_;
goto v_reusejp_5303_;
}
else
{
lean_object* v_reuseFailAlloc_5306_; 
v_reuseFailAlloc_5306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5306_, 0, v_a_5302_);
v___x_5304_ = v_reuseFailAlloc_5306_;
goto v_reusejp_5303_;
}
v_reusejp_5303_:
{
uint8_t v_tag_5305_; 
v_tag_5305_ = 0;
struct lean_results_1 _res = {v___x_5304_, v_tag_5305_};
return _res;
}
}
else
{
lean_object* v_a_5307_; uint8_t v_tag_5308_; 
lean_del_object(v___x_5299_);
v_a_5307_ = lean_ctor_get(v___x_5301_, 0);
lean_inc(v_a_5307_);
lean_dec_ref_known(v___x_5301_, 1);
v_tag_5308_ = 1;
struct lean_results_1 _res = {v_a_5307_, v_tag_5308_};
return _res;
}
}
}
else
{
uint8_t v_tag_5310_; 
lean_dec_ref(v_f_5290_);
v_tag_5310_ = 0;
struct lean_results_1 _res = {v_v_5291_, v_tag_5310_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg___boxed(lean_object* v_f_5311_, lean_object* v_v_5312_, lean_object* v___y_5313_, lean_object* v___y_5314_, lean_object* v___y_5315_, lean_object* v___y_5316_, lean_object* v___y_5317_){
_start:
{
lean_object* v_res_5318_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(v_f_5311_, v_v_5312_, v___y_5313_, v___y_5314_, v___y_5315_, v___y_5316_);
v_res_5318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5318_, 0, _res.v0);
}
lean_dec(v___y_5316_);
lean_dec_ref(v___y_5315_);
lean_dec(v___y_5314_);
lean_dec_ref(v___y_5313_);
return v_res_5318_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0(uint8_t v_pu_5319_, lean_object* v_f_5320_, lean_object* v_v_5321_, lean_object* v___y_5322_, lean_object* v___y_5323_, lean_object* v___y_5324_, lean_object* v___y_5325_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(v_f_5320_, v_v_5321_, v___y_5322_, v___y_5323_, v___y_5324_, v___y_5325_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___boxed(lean_object* v_pu_5329_, lean_object* v_f_5330_, lean_object* v_v_5331_, lean_object* v___y_5332_, lean_object* v___y_5333_, lean_object* v___y_5334_, lean_object* v___y_5335_, lean_object* v___y_5336_){
_start:
{
uint8_t v_pu_boxed_5337_; lean_object* v_res_5338_; 
v_pu_boxed_5337_ = lean_unbox(v_pu_5329_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0(v_pu_boxed_5337_, v_f_5330_, v_v_5331_, v___y_5332_, v___y_5333_, v___y_5334_, v___y_5335_);
v_res_5338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5338_, 0, _res.v0);
}
lean_dec(v___y_5335_);
lean_dec_ref(v___y_5334_);
lean_dec(v___y_5333_);
lean_dec_ref(v___y_5332_);
return v_res_5338_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0(lean_object* v_decl_5339_, lean_object* v_code_5340_, lean_object* v___y_5341_, lean_object* v___y_5342_, lean_object* v___y_5343_, lean_object* v___y_5344_){
_start:
{
lean_object* v___x_5346_; lean_object* v___x_5347_; lean_object* v___x_5348_; lean_object* v___x_5349_; lean_object* v___x_5350_; lean_object* v___x_5351_; lean_object* v___x_5352_; lean_object* v___y_5353_; uint8_t v___y_5354_; 
lean_inc_ref(v_code_5340_);
v___x_5346_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets(v_code_5340_);
v___x_5347_ = lean_box(0);
v___x_5348_ = lean_box(1);
v___x_5349_ = lean_unsigned_to_nat(0u);
v___x_5350_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5350_, 0, v___x_5346_);
lean_ctor_set(v___x_5350_, 1, v___x_5347_);
lean_ctor_set(v___x_5350_, 2, v___x_5348_);
lean_ctor_set(v___x_5350_, 3, v___x_5348_);
lean_ctor_set(v___x_5350_, 4, v___x_5348_);
lean_ctor_set(v___x_5350_, 5, v___x_5349_);
v___x_5351_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5352_ = lean_st_mk_ref(v___x_5351_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(v_decl_5339_, v_code_5340_, v___x_5350_, v___x_5352_, v___y_5341_, v___y_5342_, v___y_5343_, v___y_5344_);
v___y_5353_ = _res.v0;
v___y_5354_ = _res.v1;
}
lean_dec_ref_known(v___x_5350_, 6);
if (v___y_5354_ == 0)
{
lean_object* v___x_5355_; uint8_t v_tag_5356_; 
v___x_5355_ = lean_st_ref_get(v___x_5352_);
lean_dec(v___x_5352_);
lean_dec(v___x_5355_);
v_tag_5356_ = 0;
struct lean_results_1 _res = {v___y_5353_, v_tag_5356_};
return _res;
}
else
{
lean_dec(v___x_5352_);
struct lean_results_1 _res = {v___y_5353_, v___y_5354_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0___boxed(lean_object* v_decl_5357_, lean_object* v_code_5358_, lean_object* v___y_5359_, lean_object* v___y_5360_, lean_object* v___y_5361_, lean_object* v___y_5362_, lean_object* v___y_5363_){
_start:
{
lean_object* v_res_5364_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0(v_decl_5357_, v_code_5358_, v___y_5359_, v___y_5360_, v___y_5361_, v___y_5362_);
v_res_5364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5364_, 0, _res.v0);
}
lean_dec(v___y_5362_);
lean_dec_ref(v___y_5361_);
lean_dec(v___y_5360_);
lean_dec_ref(v___y_5359_);
lean_dec_ref(v_decl_5357_);
return v_res_5364_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(lean_object* v_decl_5365_, lean_object* v_a_5366_, lean_object* v_a_5367_, lean_object* v_a_5368_, lean_object* v_a_5369_){
_start:
{
lean_object* v_toSignature_5371_; lean_object* v_value_5372_; uint8_t v_recursive_5373_; lean_object* v_inlineAttr_x3f_5374_; lean_object* v___f_5375_; lean_object* v___y_5376_; uint8_t v___y_5377_; 
v_toSignature_5371_ = lean_ctor_get(v_decl_5365_, 0);
lean_inc_ref(v_toSignature_5371_);
v_value_5372_ = lean_ctor_get(v_decl_5365_, 1);
lean_inc_ref(v_value_5372_);
v_recursive_5373_ = lean_ctor_get_uint8(v_decl_5365_, sizeof(void*)*3);
v_inlineAttr_x3f_5374_ = lean_ctor_get(v_decl_5365_, 2);
lean_inc(v_inlineAttr_x3f_5374_);
v___f_5375_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0___boxed), 7, 1);
lean_closure_set(v___f_5375_, 0, v_decl_5365_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(v___f_5375_, v_value_5372_, v_a_5366_, v_a_5367_, v_a_5368_, v_a_5369_);
v___y_5376_ = _res.v0;
v___y_5377_ = _res.v1;
}
if (v___y_5377_ == 0)
{
lean_object* v___x_5378_; uint8_t v_tag_5379_; 
v___x_5378_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_5378_, 0, v_toSignature_5371_);
lean_ctor_set(v___x_5378_, 1, v___y_5376_);
lean_ctor_set(v___x_5378_, 2, v_inlineAttr_x3f_5374_);
lean_ctor_set_uint8(v___x_5378_, sizeof(void*)*3, v_recursive_5373_);
v_tag_5379_ = 0;
struct lean_results_1 _res = {v___x_5378_, v_tag_5379_};
return _res;
}
else
{
uint8_t v_tag_5380_; 
lean_dec(v_inlineAttr_x3f_5374_);
lean_dec_ref(v_toSignature_5371_);
v_tag_5380_ = 1;
struct lean_results_1 _res = {v___y_5376_, v_tag_5380_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___boxed(lean_object* v_decl_5381_, lean_object* v_a_5382_, lean_object* v_a_5383_, lean_object* v_a_5384_, lean_object* v_a_5385_, lean_object* v_a_5386_){
_start:
{
lean_object* v_res_5387_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(v_decl_5381_, v_a_5382_, v_a_5383_, v_a_5384_, v_a_5385_);
v_res_5387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5387_, 0, _res.v0);
}
lean_dec(v_a_5385_);
lean_dec_ref(v_a_5384_);
lean_dec(v_a_5383_);
lean_dec_ref(v_a_5382_);
return v_res_5387_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(size_t v_sz_5388_, size_t v_i_5389_, lean_object* v_bs_5390_, lean_object* v___y_5391_, lean_object* v___y_5392_, lean_object* v___y_5393_, lean_object* v___y_5394_){
_start:
{
uint8_t v___x_5396_; 
v___x_5396_ = lean_usize_dec_lt(v_i_5389_, v_sz_5388_);
if (v___x_5396_ == 0)
{
uint8_t v_tag_5397_; 
v_tag_5397_ = 0;
struct lean_results_1 _res = {v_bs_5390_, v_tag_5397_};
return _res;
}
else
{
lean_object* v_v_5398_; lean_object* v___x_5399_; lean_object* v_bs_x27_5400_; lean_object* v___y_5401_; uint8_t v___y_5402_; 
v_v_5398_ = lean_array_uget(v_bs_5390_, v_i_5389_);
v___x_5399_ = lean_unsigned_to_nat(0u);
v_bs_x27_5400_ = lean_array_uset(v_bs_5390_, v_i_5389_, v___x_5399_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(v_v_5398_, v___y_5391_, v___y_5392_, v___y_5393_, v___y_5394_);
v___y_5401_ = _res.v0;
v___y_5402_ = _res.v1;
}
if (v___y_5402_ == 0)
{
size_t v___x_5403_; size_t v___x_5404_; lean_object* v___x_5405_; 
v___x_5403_ = ((size_t)1ULL);
v___x_5404_ = lean_usize_add(v_i_5389_, v___x_5403_);
v___x_5405_ = lean_array_uset(v_bs_x27_5400_, v_i_5389_, v___y_5401_);
v_i_5389_ = v___x_5404_;
v_bs_5390_ = v___x_5405_;
goto _start;
}
else
{
uint8_t v_tag_5408_; 
lean_dec_ref(v_bs_x27_5400_);
v_tag_5408_ = 1;
struct lean_results_1 _res = {v___y_5401_, v_tag_5408_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0___boxed(lean_object* v_sz_5409_, lean_object* v_i_5410_, lean_object* v_bs_5411_, lean_object* v___y_5412_, lean_object* v___y_5413_, lean_object* v___y_5414_, lean_object* v___y_5415_, lean_object* v___y_5416_){
_start:
{
size_t v_sz_boxed_5417_; size_t v_i_boxed_5418_; lean_object* v_res_5419_; 
v_sz_boxed_5417_ = lean_unbox_usize(v_sz_5409_);
lean_dec(v_sz_5409_);
v_i_boxed_5418_ = lean_unbox_usize(v_i_5410_);
lean_dec(v_i_5410_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(v_sz_boxed_5417_, v_i_boxed_5418_, v_bs_5411_, v___y_5412_, v___y_5413_, v___y_5414_, v___y_5415_);
v_res_5419_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5419_, 0, _res.v0);
}
lean_dec(v___y_5415_);
lean_dec_ref(v___y_5414_);
lean_dec(v___y_5413_);
lean_dec_ref(v___y_5412_);
return v_res_5419_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_runExplicitRc(lean_object* v_decls_5420_, lean_object* v_a_5421_, lean_object* v_a_5422_, lean_object* v_a_5423_, lean_object* v_a_5424_){
_start:
{
size_t v_sz_5426_; size_t v___x_5427_; 
v_sz_5426_ = lean_array_size(v_decls_5420_);
v___x_5427_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(v_sz_5426_, v___x_5427_, v_decls_5420_, v_a_5421_, v_a_5422_, v_a_5423_, v_a_5424_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runExplicitRc___boxed(lean_object* v_decls_5430_, lean_object* v_a_5431_, lean_object* v_a_5432_, lean_object* v_a_5433_, lean_object* v_a_5434_, lean_object* v_a_5435_){
_start:
{
lean_object* v_res_5436_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_runExplicitRc(v_decls_5430_, v_a_5431_, v_a_5432_, v_a_5433_, v_a_5434_);
v_res_5436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5436_, 0, _res.v0);
}
lean_dec(v_a_5434_);
lean_dec_ref(v_a_5433_);
lean_dec(v_a_5432_);
lean_dec_ref(v_a_5431_);
return v_res_5436_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_explicitRc___closed__3(void){
_start:
{
lean_object* v___x_5441_; lean_object* v___x_5442_; uint8_t v___x_5443_; lean_object* v___x_5444_; lean_object* v___x_5445_; 
v___x_5441_ = lean_unsigned_to_nat(0u);
v___x_5442_ = ((lean_object*)(l_Lean_Compiler_LCNF_explicitRc___closed__2));
v___x_5443_ = 2;
v___x_5444_ = ((lean_object*)(l_Lean_Compiler_LCNF_explicitRc___closed__1));
v___x_5445_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_5444_, v___x_5443_, v___x_5442_, v___x_5441_);
return v___x_5445_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_explicitRc(void){
_start:
{
lean_object* v___x_5446_; 
v___x_5446_ = lean_obj_once(&l_Lean_Compiler_LCNF_explicitRc___closed__3, &l_Lean_Compiler_LCNF_explicitRc___closed__3_once, _init_l_Lean_Compiler_LCNF_explicitRc___closed__3);
return v___x_5446_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5502_; lean_object* v___x_5503_; lean_object* v___x_5504_; 
v___x_5502_ = lean_unsigned_to_nat(3791338971u);
v___x_5503_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5504_ = l_Lean_Name_num___override(v___x_5503_, v___x_5502_);
return v___x_5504_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5506_; lean_object* v___x_5507_; lean_object* v___x_5508_; 
v___x_5506_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5507_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5508_ = l_Lean_Name_str___override(v___x_5507_, v___x_5506_);
return v___x_5508_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5510_; lean_object* v___x_5511_; lean_object* v___x_5512_; 
v___x_5510_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5511_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5512_ = l_Lean_Name_str___override(v___x_5511_, v___x_5510_);
return v___x_5512_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5513_; lean_object* v___x_5514_; lean_object* v___x_5515_; 
v___x_5513_ = lean_unsigned_to_nat(2u);
v___x_5514_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5515_ = l_Lean_Name_num___override(v___x_5514_, v___x_5513_);
return v___x_5515_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5517_; uint8_t v___x_5518_; lean_object* v___x_5519_; 
v___x_5517_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5518_ = 1;
v___x_5519_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_5517_, v___x_5518_, v___x_5519_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2____boxed(lean_object* v_a_5522_){
_start:
{
lean_object* v_res_5523_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_();
v_res_5523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5523_, 0, _res.v0);
}
return v_res_5523_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PrettyPrinter(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_ExplicitRC(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PrettyPrinter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Compiler_LCNF_instInhabitedLiveVars_default = _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default();
lean_mark_persistent(l_Lean_Compiler_LCNF_instInhabitedLiveVars_default);
l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_instInhabitedLiveVars = _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_instInhabitedLiveVars();
lean_mark_persistent(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_instInhabitedLiveVars);
l_Lean_Compiler_LCNF_explicitRc = _init_l_Lean_Compiler_LCNF_explicitRc();
lean_mark_persistent(l_Lean_Compiler_LCNF_explicitRc);
res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_ExplicitRC(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PrettyPrinter(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_ExplicitRC(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PrettyPrinter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ExplicitRC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_ExplicitRC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_ExplicitRC(builtin);
}
#ifdef __cplusplus
}
#endif
