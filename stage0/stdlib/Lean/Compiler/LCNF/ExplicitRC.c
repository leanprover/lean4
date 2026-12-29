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
lean_object* l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedSignature_default___redArg();
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedFunDecl_default__1___redArg();
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
lean_object* l_List_foldl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "_private.Lean.Compiler.LCNF.ExplicitRC.0.Lean.Compiler.LCNF.useLetValue"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__0_value;
static const lean_array_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__1_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__1_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__1_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 76, .m_capacity = 76, .m_length = 75, .m_data = "_private.Lean.Compiler.LCNF.ExplicitRC.0.Lean.Compiler.LCNF.Code.explicitRc"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runExplicitRc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_();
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
default: 
{
lean_object* v___x_145_; lean_object* v___x_146_; 
lean_dec_ref(v_s_118_);
lean_dec_ref(v_code_117_);
v___x_145_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__3);
v___x_146_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__2(v___x_145_);
return v___x_146_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__1(lean_object* v_as_147_, size_t v_i_148_, size_t v_stop_149_, lean_object* v_b_150_){
_start:
{
lean_object* v___y_152_; uint8_t v___x_157_; 
v___x_157_ = lean_usize_dec_eq(v_i_148_, v_stop_149_);
if (v___x_157_ == 0)
{
lean_object* v___x_158_; 
v___x_158_ = lean_array_uget_borrowed(v_as_147_, v_i_148_);
switch(lean_obj_tag(v___x_158_))
{
case 0:
{
lean_object* v_code_159_; 
v_code_159_ = lean_ctor_get(v___x_158_, 2);
lean_inc_ref(v_code_159_);
v___y_152_ = v_code_159_;
goto v___jp_151_;
}
case 1:
{
lean_object* v_code_160_; 
v_code_160_ = lean_ctor_get(v___x_158_, 1);
lean_inc_ref(v_code_160_);
v___y_152_ = v_code_160_;
goto v___jp_151_;
}
case 2:
{
lean_object* v_code_161_; 
v_code_161_ = lean_ctor_get(v___x_158_, 0);
lean_inc_ref(v_code_161_);
v___y_152_ = v_code_161_;
goto v___jp_151_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
return v_b_150_;
}
v___jp_151_:
{
lean_object* v___x_153_; size_t v___x_154_; size_t v___x_155_; 
v___x_153_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go(v___y_152_, v_b_150_);
v___x_154_ = ((size_t)1ULL);
v___x_155_ = lean_usize_add(v_i_148_, v___x_154_);
v_i_148_ = v___x_155_;
v_b_150_ = v___x_153_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__1___boxed(lean_object* v_as_162_, lean_object* v_i_163_, lean_object* v_stop_164_, lean_object* v_b_165_){
_start:
{
size_t v_i_boxed_166_; size_t v_stop_boxed_167_; lean_object* v_res_168_; 
v_i_boxed_166_ = lean_unbox_usize(v_i_163_);
lean_dec(v_i_163_);
v_stop_boxed_167_ = lean_unbox_usize(v_stop_164_);
lean_dec(v_stop_164_);
v_res_168_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__1(v_as_162_, v_i_boxed_166_, v_stop_boxed_167_, v_b_165_);
lean_dec_ref(v_as_162_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0(lean_object* v_00_u03b2_169_, lean_object* v_m_170_, lean_object* v_a_171_, lean_object* v_b_172_){
_start:
{
lean_object* v___x_173_; 
v___x_173_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_m_170_, v_a_171_, v_b_172_);
return v___x_173_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0(lean_object* v_00_u03b2_174_, lean_object* v_a_175_, lean_object* v_x_176_){
_start:
{
uint8_t v___x_177_; 
v___x_177_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_175_, v_x_176_);
return v___x_177_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___boxed(lean_object* v_00_u03b2_178_, lean_object* v_a_179_, lean_object* v_x_180_){
_start:
{
uint8_t v_res_181_; lean_object* v_r_182_; 
v_res_181_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0(v_00_u03b2_178_, v_a_179_, v_x_180_);
lean_dec(v_x_180_);
lean_dec(v_a_179_);
v_r_182_ = lean_box(v_res_181_);
return v_r_182_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1(lean_object* v_00_u03b2_183_, lean_object* v_data_184_){
_start:
{
lean_object* v___x_185_; 
v___x_185_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1___redArg(v_data_184_);
return v___x_185_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_186_, lean_object* v_i_187_, lean_object* v_source_188_, lean_object* v_target_189_){
_start:
{
lean_object* v___x_190_; 
v___x_190_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3___redArg(v_i_187_, v_source_188_, v_target_189_);
return v___x_190_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_191_, lean_object* v_x_192_, lean_object* v_x_193_){
_start:
{
lean_object* v___x_194_; 
v___x_194_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3_spec__5___redArg(v_x_192_, v_x_193_);
return v___x_194_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets(lean_object* v_code_195_){
_start:
{
lean_object* v___x_196_; lean_object* v___x_197_; 
v___x_196_ = l_Lean_instEmptyCollectionFVarIdHashSet;
v___x_197_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go(v_code_195_, v___x_196_);
return v___x_197_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__0(void){
_start:
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_204_ = lean_box(0);
v___x_205_ = lean_unsigned_to_nat(16u);
v___x_206_ = lean_mk_array(v___x_205_, v___x_204_);
return v___x_206_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__1(void){
_start:
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_207_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__0, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__0_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__0);
v___x_208_ = lean_unsigned_to_nat(0u);
v___x_209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_209_, 0, v___x_208_);
lean_ctor_set(v___x_209_, 1, v___x_207_);
return v___x_209_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2(void){
_start:
{
lean_object* v___x_210_; lean_object* v___x_211_; 
v___x_210_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__1, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__1_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__1);
v___x_211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_211_, 0, v___x_210_);
lean_ctor_set(v___x_211_, 1, v___x_210_);
return v___x_211_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default(void){
_start:
{
lean_object* v___x_212_; 
v___x_212_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
return v___x_212_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_instInhabitedLiveVars(void){
_start:
{
lean_object* v___x_213_; 
v___x_213_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
return v___x_213_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___lam__0(lean_object* v___x_214_, lean_object* v___x_215_, lean_object* v_a_216_, lean_object* v_b_217_, lean_object* v_acc_218_){
_start:
{
lean_object* v_r_219_; lean_object* v___x_220_; 
v_r_219_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_214_, v___x_215_, v_acc_218_, v_a_216_, v_b_217_);
v___x_220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_220_, 0, v_r_219_);
return v___x_220_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___lam__1(lean_object* v___x_221_, lean_object* v___f_222_, lean_object* v_a_223_, lean_object* v_x_224_, lean_object* v___y_225_){
_start:
{
lean_object* v___x_226_; 
v___x_226_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v___x_221_, v___f_222_, v_a_223_, v___y_225_);
return v___x_226_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union(lean_object* v_liveVars1_256_, lean_object* v_liveVars2_257_){
_start:
{
lean_object* v_vars_258_; lean_object* v_borrows_259_; lean_object* v_vars_260_; lean_object* v_borrows_261_; lean_object* v___x_263_; uint8_t v_isShared_264_; uint8_t v_isSharedCheck_310_; 
v_vars_258_ = lean_ctor_get(v_liveVars1_256_, 0);
lean_inc_ref(v_vars_258_);
v_borrows_259_ = lean_ctor_get(v_liveVars1_256_, 1);
lean_inc_ref(v_borrows_259_);
lean_dec_ref(v_liveVars1_256_);
v_vars_260_ = lean_ctor_get(v_liveVars2_257_, 0);
v_borrows_261_ = lean_ctor_get(v_liveVars2_257_, 1);
v_isSharedCheck_310_ = !lean_is_exclusive(v_liveVars2_257_);
if (v_isSharedCheck_310_ == 0)
{
v___x_263_ = v_liveVars2_257_;
v_isShared_264_ = v_isSharedCheck_310_;
goto v_resetjp_262_;
}
else
{
lean_inc(v_borrows_261_);
lean_inc(v_vars_260_);
lean_dec(v_liveVars2_257_);
v___x_263_ = lean_box(0);
v_isShared_264_ = v_isSharedCheck_310_;
goto v_resetjp_262_;
}
v_resetjp_262_:
{
lean_object* v___x_265_; lean_object* v_size_266_; lean_object* v_buckets_267_; lean_object* v_size_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___y_272_; uint8_t v___x_299_; 
v___x_265_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v_size_266_ = lean_ctor_get(v_vars_258_, 0);
v_buckets_267_ = lean_ctor_get(v_vars_258_, 1);
v_size_268_ = lean_ctor_get(v_vars_260_, 0);
v___x_269_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_270_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_299_ = lean_nat_dec_le(v_size_266_, v_size_268_);
if (v___x_299_ == 0)
{
lean_object* v___x_300_; uint8_t v___x_301_; 
v___x_300_ = lean_unsigned_to_nat(0u);
v___x_301_ = lean_nat_dec_eq(v_size_268_, v___x_300_);
if (v___x_301_ == 0)
{
lean_object* v___f_302_; lean_object* v___x_303_; 
v___f_302_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__13));
v___x_303_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(v___f_302_, v___x_269_, v___x_270_, v_vars_258_, v_vars_260_);
v___y_272_ = v___x_303_;
goto v___jp_271_;
}
else
{
lean_dec_ref(v_vars_260_);
v___y_272_ = v_vars_258_;
goto v___jp_271_;
}
}
else
{
lean_object* v___x_304_; uint8_t v___x_305_; 
lean_inc_ref(v_buckets_267_);
lean_inc(v_size_266_);
lean_dec_ref(v_vars_258_);
v___x_304_ = lean_unsigned_to_nat(0u);
v___x_305_ = lean_nat_dec_eq(v_size_266_, v___x_304_);
lean_dec(v_size_266_);
if (v___x_305_ == 0)
{
lean_object* v___f_306_; size_t v_sz_307_; size_t v___x_308_; lean_object* v___x_309_; 
v___f_306_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__14));
v_sz_307_ = lean_array_size(v_buckets_267_);
v___x_308_ = ((size_t)0ULL);
v___x_309_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_265_, v_buckets_267_, v___f_306_, v_sz_307_, v___x_308_, v_vars_260_);
v___y_272_ = v___x_309_;
goto v___jp_271_;
}
else
{
lean_dec_ref(v_buckets_267_);
v___y_272_ = v_vars_260_;
goto v___jp_271_;
}
}
v___jp_271_:
{
lean_object* v_size_273_; lean_object* v_buckets_274_; lean_object* v_size_275_; uint8_t v___x_276_; 
v_size_273_ = lean_ctor_get(v_borrows_259_, 0);
v_buckets_274_ = lean_ctor_get(v_borrows_259_, 1);
v_size_275_ = lean_ctor_get(v_borrows_261_, 0);
v___x_276_ = lean_nat_dec_le(v_size_273_, v_size_275_);
if (v___x_276_ == 0)
{
lean_object* v___x_277_; uint8_t v___x_278_; 
v___x_277_ = lean_unsigned_to_nat(0u);
v___x_278_ = lean_nat_dec_eq(v_size_275_, v___x_277_);
if (v___x_278_ == 0)
{
lean_object* v___f_279_; lean_object* v___x_280_; lean_object* v___x_282_; 
v___f_279_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__13));
v___x_280_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(v___f_279_, v___x_269_, v___x_270_, v_borrows_259_, v_borrows_261_);
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 1, v___x_280_);
lean_ctor_set(v___x_263_, 0, v___y_272_);
v___x_282_ = v___x_263_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v___y_272_);
lean_ctor_set(v_reuseFailAlloc_283_, 1, v___x_280_);
v___x_282_ = v_reuseFailAlloc_283_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
return v___x_282_;
}
}
else
{
lean_object* v___x_285_; 
lean_dec_ref(v_borrows_261_);
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 1, v_borrows_259_);
lean_ctor_set(v___x_263_, 0, v___y_272_);
v___x_285_ = v___x_263_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v___y_272_);
lean_ctor_set(v_reuseFailAlloc_286_, 1, v_borrows_259_);
v___x_285_ = v_reuseFailAlloc_286_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
return v___x_285_;
}
}
}
else
{
lean_object* v___x_287_; uint8_t v___x_288_; 
lean_inc_ref(v_buckets_274_);
lean_inc(v_size_273_);
lean_dec_ref(v_borrows_259_);
v___x_287_ = lean_unsigned_to_nat(0u);
v___x_288_ = lean_nat_dec_eq(v_size_273_, v___x_287_);
lean_dec(v_size_273_);
if (v___x_288_ == 0)
{
lean_object* v___f_289_; size_t v_sz_290_; size_t v___x_291_; lean_object* v___x_292_; lean_object* v___x_294_; 
v___f_289_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__14));
v_sz_290_ = lean_array_size(v_buckets_274_);
v___x_291_ = ((size_t)0ULL);
v___x_292_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_265_, v_buckets_274_, v___f_289_, v_sz_290_, v___x_291_, v_borrows_261_);
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 1, v___x_292_);
lean_ctor_set(v___x_263_, 0, v___y_272_);
v___x_294_ = v___x_263_;
goto v_reusejp_293_;
}
else
{
lean_object* v_reuseFailAlloc_295_; 
v_reuseFailAlloc_295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_295_, 0, v___y_272_);
lean_ctor_set(v_reuseFailAlloc_295_, 1, v___x_292_);
v___x_294_ = v_reuseFailAlloc_295_;
goto v_reusejp_293_;
}
v_reusejp_293_:
{
return v___x_294_;
}
}
else
{
lean_object* v___x_297_; 
lean_dec_ref(v_buckets_274_);
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 0, v___y_272_);
v___x_297_ = v___x_263_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v___y_272_);
lean_ctor_set(v_reuseFailAlloc_298_, 1, v_borrows_261_);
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
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_erase(lean_object* v_liveVars_311_, lean_object* v_fvarId_312_){
_start:
{
lean_object* v_vars_313_; lean_object* v_borrows_314_; lean_object* v___x_316_; uint8_t v_isShared_317_; uint8_t v_isSharedCheck_325_; 
v_vars_313_ = lean_ctor_get(v_liveVars_311_, 0);
v_borrows_314_ = lean_ctor_get(v_liveVars_311_, 1);
v_isSharedCheck_325_ = !lean_is_exclusive(v_liveVars_311_);
if (v_isSharedCheck_325_ == 0)
{
v___x_316_ = v_liveVars_311_;
v_isShared_317_ = v_isSharedCheck_325_;
goto v_resetjp_315_;
}
else
{
lean_inc(v_borrows_314_);
lean_inc(v_vars_313_);
lean_dec(v_liveVars_311_);
v___x_316_ = lean_box(0);
v_isShared_317_ = v_isSharedCheck_325_;
goto v_resetjp_315_;
}
v_resetjp_315_:
{
lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v_vars_320_; lean_object* v_borrows_321_; lean_object* v___x_323_; 
v___x_318_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_319_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
lean_inc(v_fvarId_312_);
v_vars_320_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_318_, v___x_319_, v_vars_313_, v_fvarId_312_);
v_borrows_321_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_318_, v___x_319_, v_borrows_314_, v_fvarId_312_);
if (v_isShared_317_ == 0)
{
lean_ctor_set(v___x_316_, 1, v_borrows_321_);
lean_ctor_set(v___x_316_, 0, v_vars_320_);
v___x_323_ = v___x_316_;
goto v_reusejp_322_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v_vars_320_);
lean_ctor_set(v_reuseFailAlloc_324_, 1, v_borrows_321_);
v___x_323_ = v_reuseFailAlloc_324_;
goto v_reusejp_322_;
}
v_reusejp_322_:
{
return v___x_323_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_insertBorrow(lean_object* v_liveVars_326_, lean_object* v_fvarId_327_){
_start:
{
lean_object* v_vars_328_; lean_object* v_borrows_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_340_; 
v_vars_328_ = lean_ctor_get(v_liveVars_326_, 0);
v_borrows_329_ = lean_ctor_get(v_liveVars_326_, 1);
v_isSharedCheck_340_ = !lean_is_exclusive(v_liveVars_326_);
if (v_isSharedCheck_340_ == 0)
{
v___x_331_ = v_liveVars_326_;
v_isShared_332_ = v_isSharedCheck_340_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_borrows_329_);
lean_inc(v_vars_328_);
lean_dec(v_liveVars_326_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_340_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_338_; 
v___x_333_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_334_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_335_ = lean_box(0);
v___x_336_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_333_, v___x_334_, v_borrows_329_, v_fvarId_327_, v___x_335_);
if (v_isShared_332_ == 0)
{
lean_ctor_set(v___x_331_, 1, v___x_336_);
v___x_338_ = v___x_331_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v_vars_328_);
lean_ctor_set(v_reuseFailAlloc_339_, 1, v___x_336_);
v___x_338_ = v_reuseFailAlloc_339_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
return v___x_338_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_insertLive(lean_object* v_liveVars_341_, lean_object* v_fvarId_342_){
_start:
{
lean_object* v_vars_343_; lean_object* v_borrows_344_; lean_object* v___x_346_; uint8_t v_isShared_347_; uint8_t v_isSharedCheck_355_; 
v_vars_343_ = lean_ctor_get(v_liveVars_341_, 0);
v_borrows_344_ = lean_ctor_get(v_liveVars_341_, 1);
v_isSharedCheck_355_ = !lean_is_exclusive(v_liveVars_341_);
if (v_isSharedCheck_355_ == 0)
{
v___x_346_ = v_liveVars_341_;
v_isShared_347_ = v_isSharedCheck_355_;
goto v_resetjp_345_;
}
else
{
lean_inc(v_borrows_344_);
lean_inc(v_vars_343_);
lean_dec(v_liveVars_341_);
v___x_346_ = lean_box(0);
v_isShared_347_ = v_isSharedCheck_355_;
goto v_resetjp_345_;
}
v_resetjp_345_:
{
lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_353_; 
v___x_348_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_349_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_350_ = lean_box(0);
v___x_351_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_348_, v___x_349_, v_vars_343_, v_fvarId_342_, v___x_350_);
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 0, v___x_351_);
v___x_353_ = v___x_346_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v___x_351_);
lean_ctor_set(v_reuseFailAlloc_354_, 1, v_borrows_344_);
v___x_353_ = v_reuseFailAlloc_354_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
return v___x_353_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg(lean_object* v_fvarId_364_, lean_object* v_a_365_){
_start:
{
lean_object* v_varMap_367_; lean_object* v___f_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; 
v_varMap_367_ = lean_ctor_get(v_a_365_, 3);
v___f_368_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_369_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_varMap_367_);
v___x_370_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_368_, v___x_369_, v_varMap_367_, v_fvarId_364_);
v___x_371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_371_, 0, v___x_370_);
return v___x_371_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___boxed(lean_object* v_fvarId_372_, lean_object* v_a_373_, lean_object* v_a_374_){
_start:
{
lean_object* v_res_375_; 
v_res_375_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg(v_fvarId_372_, v_a_373_);
lean_dec_ref(v_a_373_);
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo(lean_object* v_fvarId_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_){
_start:
{
lean_object* v_varMap_384_; lean_object* v___f_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v_varMap_384_ = lean_ctor_get(v_a_377_, 3);
v___f_385_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_386_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_varMap_384_);
v___x_387_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_385_, v___x_386_, v_varMap_384_, v_fvarId_376_);
v___x_388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_388_, 0, v___x_387_);
return v___x_388_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___boxed(lean_object* v_fvarId_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_){
_start:
{
lean_object* v_res_397_; 
v_res_397_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo(v_fvarId_389_, v_a_390_, v_a_391_, v_a_392_, v_a_393_, v_a_394_, v_a_395_);
lean_dec(v_a_395_);
lean_dec_ref(v_a_394_);
lean_dec(v_a_393_);
lean_dec_ref(v_a_392_);
lean_dec(v_a_391_);
lean_dec_ref(v_a_390_);
return v_res_397_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg(lean_object* v_fvarId_398_, lean_object* v_a_399_){
_start:
{
lean_object* v_jpLiveVarMap_401_; lean_object* v___f_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; 
v_jpLiveVarMap_401_ = lean_ctor_get(v_a_399_, 4);
v___f_402_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_403_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
lean_inc(v_jpLiveVarMap_401_);
v___x_404_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_402_, v___x_403_, v_jpLiveVarMap_401_, v_fvarId_398_);
v___x_405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_405_, 0, v___x_404_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg___boxed(lean_object* v_fvarId_406_, lean_object* v_a_407_, lean_object* v_a_408_){
_start:
{
lean_object* v_res_409_; 
v_res_409_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg(v_fvarId_406_, v_a_407_);
lean_dec_ref(v_a_407_);
return v_res_409_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars(lean_object* v_fvarId_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_){
_start:
{
lean_object* v_jpLiveVarMap_418_; lean_object* v___f_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; 
v_jpLiveVarMap_418_ = lean_ctor_get(v_a_411_, 4);
v___f_419_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_420_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
lean_inc(v_jpLiveVarMap_418_);
v___x_421_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_419_, v___x_420_, v_jpLiveVarMap_418_, v_fvarId_410_);
v___x_422_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_422_, 0, v___x_421_);
return v___x_422_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___boxed(lean_object* v_fvarId_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_){
_start:
{
lean_object* v_res_431_; 
v_res_431_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars(v_fvarId_423_, v_a_424_, v_a_425_, v_a_426_, v_a_427_, v_a_428_, v_a_429_);
lean_dec(v_a_429_);
lean_dec_ref(v_a_428_);
lean_dec(v_a_427_);
lean_dec_ref(v_a_426_);
lean_dec(v_a_425_);
lean_dec_ref(v_a_424_);
return v_res_431_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg(lean_object* v_fvarId_432_, lean_object* v_a_433_){
_start:
{
lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v_vars_438_; uint8_t v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; 
v___x_435_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_436_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_437_ = lean_st_ref_get(v_a_433_);
v_vars_438_ = lean_ctor_get(v___x_437_, 0);
lean_inc_ref(v_vars_438_);
lean_dec(v___x_437_);
v___x_439_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_435_, v___x_436_, v_vars_438_, v_fvarId_432_);
lean_dec_ref(v_vars_438_);
v___x_440_ = lean_box(v___x_439_);
v___x_441_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_441_, 0, v___x_440_);
return v___x_441_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg___boxed(lean_object* v_fvarId_442_, lean_object* v_a_443_, lean_object* v_a_444_){
_start:
{
lean_object* v_res_445_; 
v_res_445_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg(v_fvarId_442_, v_a_443_);
lean_dec(v_a_443_);
return v_res_445_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive(lean_object* v_fvarId_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_){
_start:
{
lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v_vars_457_; uint8_t v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_454_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_455_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_456_ = lean_st_ref_get(v_a_448_);
v_vars_457_ = lean_ctor_get(v___x_456_, 0);
lean_inc_ref(v_vars_457_);
lean_dec(v___x_456_);
v___x_458_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_454_, v___x_455_, v_vars_457_, v_fvarId_446_);
lean_dec_ref(v_vars_457_);
v___x_459_ = lean_box(v___x_458_);
v___x_460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_460_, 0, v___x_459_);
return v___x_460_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___boxed(lean_object* v_fvarId_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_){
_start:
{
lean_object* v_res_469_; 
v_res_469_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive(v_fvarId_461_, v_a_462_, v_a_463_, v_a_464_, v_a_465_, v_a_466_, v_a_467_);
lean_dec(v_a_467_);
lean_dec_ref(v_a_466_);
lean_dec(v_a_465_);
lean_dec_ref(v_a_464_);
lean_dec(v_a_463_);
lean_dec_ref(v_a_462_);
return v_res_469_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg(lean_object* v_fvarId_470_, lean_object* v_a_471_){
_start:
{
lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v_borrows_476_; uint8_t v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_473_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_474_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_475_ = lean_st_ref_get(v_a_471_);
v_borrows_476_ = lean_ctor_get(v___x_475_, 1);
lean_inc_ref(v_borrows_476_);
lean_dec(v___x_475_);
v___x_477_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_473_, v___x_474_, v_borrows_476_, v_fvarId_470_);
lean_dec_ref(v_borrows_476_);
v___x_478_ = lean_box(v___x_477_);
v___x_479_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_479_, 0, v___x_478_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg___boxed(lean_object* v_fvarId_480_, lean_object* v_a_481_, lean_object* v_a_482_){
_start:
{
lean_object* v_res_483_; 
v_res_483_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg(v_fvarId_480_, v_a_481_);
lean_dec(v_a_481_);
return v_res_483_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed(lean_object* v_fvarId_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_){
_start:
{
lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v_borrows_495_; uint8_t v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; 
v___x_492_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_493_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_494_ = lean_st_ref_get(v_a_486_);
v_borrows_495_ = lean_ctor_get(v___x_494_, 1);
lean_inc_ref(v_borrows_495_);
lean_dec(v___x_494_);
v___x_496_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_492_, v___x_493_, v_borrows_495_, v_fvarId_484_);
lean_dec_ref(v_borrows_495_);
v___x_497_ = lean_box(v___x_496_);
v___x_498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_498_, 0, v___x_497_);
return v___x_498_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___boxed(lean_object* v_fvarId_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_){
_start:
{
lean_object* v_res_507_; 
v_res_507_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed(v_fvarId_499_, v_a_500_, v_a_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_);
lean_dec(v_a_505_);
lean_dec_ref(v_a_504_);
lean_dec(v_a_503_);
lean_dec_ref(v_a_502_);
lean_dec(v_a_501_);
lean_dec_ref(v_a_500_);
return v_res_507_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg(lean_object* v_f_508_, lean_object* v_a_509_){
_start:
{
lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; 
v___x_511_ = lean_st_ref_take(v_a_509_);
v___x_512_ = lean_box(0);
v___x_513_ = lean_apply_1(v_f_508_, v___x_511_);
v___x_514_ = lean_st_ref_put(v_a_509_, v___x_513_);
v___x_515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_515_, 0, v___x_512_);
return v___x_515_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg___boxed(lean_object* v_f_516_, lean_object* v_a_517_, lean_object* v_a_518_){
_start:
{
lean_object* v_res_519_; 
v_res_519_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg(v_f_516_, v_a_517_);
lean_dec(v_a_517_);
return v_res_519_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive(lean_object* v_f_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_){
_start:
{
lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; 
v___x_528_ = lean_st_ref_take(v_a_522_);
v___x_529_ = lean_box(0);
v___x_530_ = lean_apply_1(v_f_520_, v___x_528_);
v___x_531_ = lean_st_ref_put(v_a_522_, v___x_530_);
v___x_532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_532_, 0, v___x_529_);
return v___x_532_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___boxed(lean_object* v_f_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_){
_start:
{
lean_object* v_res_541_; 
v_res_541_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive(v_f_533_, v_a_534_, v_a_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_);
lean_dec(v_a_539_);
lean_dec_ref(v_a_538_);
lean_dec(v_a_537_);
lean_dec_ref(v_a_536_);
lean_dec(v_a_535_);
lean_dec_ref(v_a_534_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__0(lean_object* v_child_542_, lean_object* v_k_543_, lean_object* v_t_544_){
_start:
{
if (!lean_is_scalar(v_t_544_))
{
lean_object* v_size_545_; lean_object* v_k_546_; lean_object* v_v_547_; lean_object* v_l_548_; lean_object* v_r_549_; lean_object* v___x_551_; uint8_t v_isShared_552_; uint8_t v_isSharedCheck_575_; 
v_size_545_ = lean_ctor_get(v_t_544_, 0);
v_k_546_ = lean_ctor_get(v_t_544_, 1);
v_v_547_ = lean_ctor_get(v_t_544_, 2);
v_l_548_ = lean_ctor_get(v_t_544_, 3);
v_r_549_ = lean_ctor_get(v_t_544_, 4);
v_isSharedCheck_575_ = !lean_is_exclusive(v_t_544_);
if (v_isSharedCheck_575_ == 0)
{
v___x_551_ = v_t_544_;
v_isShared_552_ = v_isSharedCheck_575_;
goto v_resetjp_550_;
}
else
{
lean_inc(v_r_549_);
lean_inc(v_l_548_);
lean_inc(v_v_547_);
lean_inc(v_k_546_);
lean_inc(v_size_545_);
lean_dec(v_t_544_);
v___x_551_ = lean_box(0);
v_isShared_552_ = v_isSharedCheck_575_;
goto v_resetjp_550_;
}
v_resetjp_550_:
{
uint8_t v___x_553_; 
v___x_553_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_543_, v_k_546_);
switch(v___x_553_)
{
case 0:
{
lean_object* v___x_554_; lean_object* v___x_556_; 
v___x_554_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__0(v_child_542_, v_k_543_, v_l_548_);
if (v_isShared_552_ == 0)
{
lean_ctor_set(v___x_551_, 3, v___x_554_);
v___x_556_ = v___x_551_;
goto v_reusejp_555_;
}
else
{
lean_object* v_reuseFailAlloc_557_; 
v_reuseFailAlloc_557_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_557_, 0, v_size_545_);
lean_ctor_set(v_reuseFailAlloc_557_, 1, v_k_546_);
lean_ctor_set(v_reuseFailAlloc_557_, 2, v_v_547_);
lean_ctor_set(v_reuseFailAlloc_557_, 3, v___x_554_);
lean_ctor_set(v_reuseFailAlloc_557_, 4, v_r_549_);
v___x_556_ = v_reuseFailAlloc_557_;
goto v_reusejp_555_;
}
v_reusejp_555_:
{
return v___x_556_;
}
}
case 1:
{
lean_object* v_parents_558_; lean_object* v_children_559_; lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_570_; 
lean_dec(v_k_546_);
v_parents_558_ = lean_ctor_get(v_v_547_, 0);
v_children_559_ = lean_ctor_get(v_v_547_, 1);
v_isSharedCheck_570_ = !lean_is_exclusive(v_v_547_);
if (v_isSharedCheck_570_ == 0)
{
v___x_561_ = v_v_547_;
v_isShared_562_ = v_isSharedCheck_570_;
goto v_resetjp_560_;
}
else
{
lean_inc(v_children_559_);
lean_inc(v_parents_558_);
lean_dec(v_v_547_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_570_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
lean_object* v___x_563_; lean_object* v___x_565_; 
v___x_563_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_563_, 0, v_child_542_);
lean_ctor_set(v___x_563_, 1, v_children_559_);
if (v_isShared_562_ == 0)
{
lean_ctor_set(v___x_561_, 1, v___x_563_);
v___x_565_ = v___x_561_;
goto v_reusejp_564_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v_parents_558_);
lean_ctor_set(v_reuseFailAlloc_569_, 1, v___x_563_);
v___x_565_ = v_reuseFailAlloc_569_;
goto v_reusejp_564_;
}
v_reusejp_564_:
{
lean_object* v___x_567_; 
if (v_isShared_552_ == 0)
{
lean_ctor_set(v___x_551_, 2, v___x_565_);
lean_ctor_set(v___x_551_, 1, v_k_543_);
v___x_567_ = v___x_551_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v_size_545_);
lean_ctor_set(v_reuseFailAlloc_568_, 1, v_k_543_);
lean_ctor_set(v_reuseFailAlloc_568_, 2, v___x_565_);
lean_ctor_set(v_reuseFailAlloc_568_, 3, v_l_548_);
lean_ctor_set(v_reuseFailAlloc_568_, 4, v_r_549_);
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
case 2:
{
lean_object* v___x_571_; lean_object* v___x_573_; 
v___x_571_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__0(v_child_542_, v_k_543_, v_r_549_);
if (v_isShared_552_ == 0)
{
lean_ctor_set(v___x_551_, 4, v___x_571_);
v___x_573_ = v___x_551_;
goto v_reusejp_572_;
}
else
{
lean_object* v_reuseFailAlloc_574_; 
v_reuseFailAlloc_574_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_574_, 0, v_size_545_);
lean_ctor_set(v_reuseFailAlloc_574_, 1, v_k_546_);
lean_ctor_set(v_reuseFailAlloc_574_, 2, v_v_547_);
lean_ctor_set(v_reuseFailAlloc_574_, 3, v_l_548_);
lean_ctor_set(v_reuseFailAlloc_574_, 4, v___x_571_);
v___x_573_ = v_reuseFailAlloc_574_;
goto v_reusejp_572_;
}
v_reusejp_572_:
{
return v___x_573_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_dec(v_k_543_);
lean_dec(v_child_542_);
return v_t_544_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3(lean_object* v_child_576_, lean_object* v_as_577_, size_t v_i_578_, size_t v_stop_579_, lean_object* v_b_580_){
_start:
{
uint8_t v___x_581_; 
v___x_581_ = lean_usize_dec_eq(v_i_578_, v_stop_579_);
if (v___x_581_ == 0)
{
lean_object* v___x_582_; lean_object* v___x_583_; size_t v___x_584_; size_t v___x_585_; 
v___x_582_ = lean_array_uget_borrowed(v_as_577_, v_i_578_);
lean_inc(v___x_582_);
lean_inc(v_child_576_);
v___x_583_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__0(v_child_576_, v___x_582_, v_b_580_);
v___x_584_ = ((size_t)1ULL);
v___x_585_ = lean_usize_add(v_i_578_, v___x_584_);
v_i_578_ = v___x_585_;
v_b_580_ = v___x_583_;
goto _start;
}
else
{
lean_dec(v_child_576_);
return v_b_580_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3___boxed(lean_object* v_child_587_, lean_object* v_as_588_, lean_object* v_i_589_, lean_object* v_stop_590_, lean_object* v_b_591_){
_start:
{
size_t v_i_boxed_592_; size_t v_stop_boxed_593_; lean_object* v_res_594_; 
v_i_boxed_592_ = lean_unbox_usize(v_i_589_);
lean_dec(v_i_589_);
v_stop_boxed_593_ = lean_unbox_usize(v_stop_590_);
lean_dec(v_stop_590_);
v_res_594_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3(v_child_587_, v_as_588_, v_i_boxed_592_, v_stop_boxed_593_, v_b_591_);
lean_dec_ref(v_as_588_);
return v_res_594_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(lean_object* v_k_595_, lean_object* v_v_596_, lean_object* v_t_597_){
_start:
{
if (!lean_is_scalar(v_t_597_))
{
lean_object* v_size_598_; lean_object* v_k_599_; lean_object* v_v_600_; lean_object* v_l_601_; lean_object* v_r_602_; lean_object* v___x_604_; uint8_t v_isShared_605_; uint8_t v_isSharedCheck_882_; 
v_size_598_ = lean_ctor_get(v_t_597_, 0);
v_k_599_ = lean_ctor_get(v_t_597_, 1);
v_v_600_ = lean_ctor_get(v_t_597_, 2);
v_l_601_ = lean_ctor_get(v_t_597_, 3);
v_r_602_ = lean_ctor_get(v_t_597_, 4);
v_isSharedCheck_882_ = !lean_is_exclusive(v_t_597_);
if (v_isSharedCheck_882_ == 0)
{
v___x_604_ = v_t_597_;
v_isShared_605_ = v_isSharedCheck_882_;
goto v_resetjp_603_;
}
else
{
lean_inc(v_r_602_);
lean_inc(v_l_601_);
lean_inc(v_v_600_);
lean_inc(v_k_599_);
lean_inc(v_size_598_);
lean_dec(v_t_597_);
v___x_604_ = lean_box(0);
v_isShared_605_ = v_isSharedCheck_882_;
goto v_resetjp_603_;
}
v_resetjp_603_:
{
uint8_t v___x_606_; 
v___x_606_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_595_, v_k_599_);
switch(v___x_606_)
{
case 0:
{
lean_object* v_impl_607_; lean_object* v___x_608_; 
lean_dec(v_size_598_);
v_impl_607_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_k_595_, v_v_596_, v_l_601_);
v___x_608_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_602_))
{
lean_object* v_size_609_; lean_object* v_size_610_; lean_object* v_k_611_; lean_object* v_v_612_; lean_object* v_l_613_; lean_object* v_r_614_; lean_object* v___x_615_; lean_object* v___x_616_; uint8_t v___x_617_; 
v_size_609_ = lean_ctor_get(v_r_602_, 0);
v_size_610_ = lean_ctor_get(v_impl_607_, 0);
v_k_611_ = lean_ctor_get(v_impl_607_, 1);
v_v_612_ = lean_ctor_get(v_impl_607_, 2);
v_l_613_ = lean_ctor_get(v_impl_607_, 3);
v_r_614_ = lean_ctor_get(v_impl_607_, 4);
lean_inc(v_r_614_);
v___x_615_ = lean_unsigned_to_nat(3u);
v___x_616_ = lean_nat_mul(v___x_615_, v_size_609_);
v___x_617_ = lean_nat_dec_lt(v___x_616_, v_size_610_);
lean_dec(v___x_616_);
if (v___x_617_ == 0)
{
lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_621_; 
lean_dec(v_r_614_);
v___x_618_ = lean_nat_add(v___x_608_, v_size_610_);
v___x_619_ = lean_nat_add(v___x_618_, v_size_609_);
lean_dec(v___x_618_);
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 3, v_impl_607_);
lean_ctor_set(v___x_604_, 0, v___x_619_);
v___x_621_ = v___x_604_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v___x_619_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v_k_599_);
lean_ctor_set(v_reuseFailAlloc_622_, 2, v_v_600_);
lean_ctor_set(v_reuseFailAlloc_622_, 3, v_impl_607_);
lean_ctor_set(v_reuseFailAlloc_622_, 4, v_r_602_);
v___x_621_ = v_reuseFailAlloc_622_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
return v___x_621_;
}
}
else
{
lean_object* v___x_624_; uint8_t v_isShared_625_; uint8_t v_isSharedCheck_688_; 
lean_inc(v_l_613_);
lean_inc(v_v_612_);
lean_inc(v_k_611_);
lean_inc(v_size_610_);
v_isSharedCheck_688_ = !lean_is_exclusive(v_impl_607_);
if (v_isSharedCheck_688_ == 0)
{
lean_object* v_unused_689_; lean_object* v_unused_690_; lean_object* v_unused_691_; lean_object* v_unused_692_; lean_object* v_unused_693_; 
v_unused_689_ = lean_ctor_get(v_impl_607_, 4);
lean_dec(v_unused_689_);
v_unused_690_ = lean_ctor_get(v_impl_607_, 3);
lean_dec(v_unused_690_);
v_unused_691_ = lean_ctor_get(v_impl_607_, 2);
lean_dec(v_unused_691_);
v_unused_692_ = lean_ctor_get(v_impl_607_, 1);
lean_dec(v_unused_692_);
v_unused_693_ = lean_ctor_get(v_impl_607_, 0);
lean_dec(v_unused_693_);
v___x_624_ = v_impl_607_;
v_isShared_625_ = v_isSharedCheck_688_;
goto v_resetjp_623_;
}
else
{
lean_dec(v_impl_607_);
v___x_624_ = lean_box(0);
v_isShared_625_ = v_isSharedCheck_688_;
goto v_resetjp_623_;
}
v_resetjp_623_:
{
lean_object* v_size_626_; lean_object* v_size_627_; lean_object* v_k_628_; lean_object* v_v_629_; lean_object* v_l_630_; lean_object* v_r_631_; lean_object* v___x_632_; lean_object* v___x_633_; uint8_t v___x_634_; 
v_size_626_ = lean_ctor_get(v_l_613_, 0);
v_size_627_ = lean_ctor_get(v_r_614_, 0);
v_k_628_ = lean_ctor_get(v_r_614_, 1);
v_v_629_ = lean_ctor_get(v_r_614_, 2);
v_l_630_ = lean_ctor_get(v_r_614_, 3);
v_r_631_ = lean_ctor_get(v_r_614_, 4);
v___x_632_ = lean_unsigned_to_nat(2u);
v___x_633_ = lean_nat_mul(v___x_632_, v_size_626_);
v___x_634_ = lean_nat_dec_lt(v_size_627_, v___x_633_);
lean_dec(v___x_633_);
if (v___x_634_ == 0)
{
lean_object* v___x_636_; uint8_t v_isShared_637_; uint8_t v_isSharedCheck_663_; 
lean_inc(v_r_631_);
lean_inc(v_l_630_);
lean_inc(v_v_629_);
lean_inc(v_k_628_);
v_isSharedCheck_663_ = !lean_is_exclusive(v_r_614_);
if (v_isSharedCheck_663_ == 0)
{
lean_object* v_unused_664_; lean_object* v_unused_665_; lean_object* v_unused_666_; lean_object* v_unused_667_; lean_object* v_unused_668_; 
v_unused_664_ = lean_ctor_get(v_r_614_, 4);
lean_dec(v_unused_664_);
v_unused_665_ = lean_ctor_get(v_r_614_, 3);
lean_dec(v_unused_665_);
v_unused_666_ = lean_ctor_get(v_r_614_, 2);
lean_dec(v_unused_666_);
v_unused_667_ = lean_ctor_get(v_r_614_, 1);
lean_dec(v_unused_667_);
v_unused_668_ = lean_ctor_get(v_r_614_, 0);
lean_dec(v_unused_668_);
v___x_636_ = v_r_614_;
v_isShared_637_ = v_isSharedCheck_663_;
goto v_resetjp_635_;
}
else
{
lean_dec(v_r_614_);
v___x_636_ = lean_box(0);
v_isShared_637_ = v_isSharedCheck_663_;
goto v_resetjp_635_;
}
v_resetjp_635_:
{
lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___y_641_; lean_object* v___y_642_; lean_object* v___y_643_; lean_object* v___x_651_; lean_object* v___y_653_; 
v___x_638_ = lean_nat_add(v___x_608_, v_size_610_);
lean_dec(v_size_610_);
v___x_639_ = lean_nat_add(v___x_638_, v_size_609_);
lean_dec(v___x_638_);
v___x_651_ = lean_nat_add(v___x_608_, v_size_626_);
if (!lean_is_scalar(v_l_630_))
{
lean_object* v_size_661_; 
v_size_661_ = lean_ctor_get(v_l_630_, 0);
lean_inc(v_size_661_);
v___y_653_ = v_size_661_;
goto v___jp_652_;
}
else
{
lean_object* v___x_662_; 
v___x_662_ = lean_unsigned_to_nat(0u);
v___y_653_ = v___x_662_;
goto v___jp_652_;
}
v___jp_640_:
{
lean_object* v___x_644_; lean_object* v___x_646_; 
v___x_644_ = lean_nat_add(v___y_641_, v___y_643_);
lean_dec(v___y_643_);
lean_dec(v___y_641_);
if (v_isShared_637_ == 0)
{
lean_ctor_set(v___x_636_, 4, v_r_602_);
lean_ctor_set(v___x_636_, 3, v_r_631_);
lean_ctor_set(v___x_636_, 2, v_v_600_);
lean_ctor_set(v___x_636_, 1, v_k_599_);
lean_ctor_set(v___x_636_, 0, v___x_644_);
v___x_646_ = v___x_636_;
goto v_reusejp_645_;
}
else
{
lean_object* v_reuseFailAlloc_650_; 
v_reuseFailAlloc_650_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_650_, 0, v___x_644_);
lean_ctor_set(v_reuseFailAlloc_650_, 1, v_k_599_);
lean_ctor_set(v_reuseFailAlloc_650_, 2, v_v_600_);
lean_ctor_set(v_reuseFailAlloc_650_, 3, v_r_631_);
lean_ctor_set(v_reuseFailAlloc_650_, 4, v_r_602_);
v___x_646_ = v_reuseFailAlloc_650_;
goto v_reusejp_645_;
}
v_reusejp_645_:
{
lean_object* v___x_648_; 
if (v_isShared_625_ == 0)
{
lean_ctor_set(v___x_624_, 4, v___x_646_);
lean_ctor_set(v___x_624_, 3, v___y_642_);
lean_ctor_set(v___x_624_, 2, v_v_629_);
lean_ctor_set(v___x_624_, 1, v_k_628_);
lean_ctor_set(v___x_624_, 0, v___x_639_);
v___x_648_ = v___x_624_;
goto v_reusejp_647_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v___x_639_);
lean_ctor_set(v_reuseFailAlloc_649_, 1, v_k_628_);
lean_ctor_set(v_reuseFailAlloc_649_, 2, v_v_629_);
lean_ctor_set(v_reuseFailAlloc_649_, 3, v___y_642_);
lean_ctor_set(v_reuseFailAlloc_649_, 4, v___x_646_);
v___x_648_ = v_reuseFailAlloc_649_;
goto v_reusejp_647_;
}
v_reusejp_647_:
{
return v___x_648_;
}
}
}
v___jp_652_:
{
lean_object* v___x_654_; lean_object* v___x_656_; 
v___x_654_ = lean_nat_add(v___x_651_, v___y_653_);
lean_dec(v___y_653_);
lean_dec(v___x_651_);
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 4, v_l_630_);
lean_ctor_set(v___x_604_, 3, v_l_613_);
lean_ctor_set(v___x_604_, 2, v_v_612_);
lean_ctor_set(v___x_604_, 1, v_k_611_);
lean_ctor_set(v___x_604_, 0, v___x_654_);
v___x_656_ = v___x_604_;
goto v_reusejp_655_;
}
else
{
lean_object* v_reuseFailAlloc_660_; 
v_reuseFailAlloc_660_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_660_, 0, v___x_654_);
lean_ctor_set(v_reuseFailAlloc_660_, 1, v_k_611_);
lean_ctor_set(v_reuseFailAlloc_660_, 2, v_v_612_);
lean_ctor_set(v_reuseFailAlloc_660_, 3, v_l_613_);
lean_ctor_set(v_reuseFailAlloc_660_, 4, v_l_630_);
v___x_656_ = v_reuseFailAlloc_660_;
goto v_reusejp_655_;
}
v_reusejp_655_:
{
lean_object* v___x_657_; 
v___x_657_ = lean_nat_add(v___x_608_, v_size_609_);
if (!lean_is_scalar(v_r_631_))
{
lean_object* v_size_658_; 
v_size_658_ = lean_ctor_get(v_r_631_, 0);
lean_inc(v_size_658_);
v___y_641_ = v___x_657_;
v___y_642_ = v___x_656_;
v___y_643_ = v_size_658_;
goto v___jp_640_;
}
else
{
lean_object* v___x_659_; 
v___x_659_ = lean_unsigned_to_nat(0u);
v___y_641_ = v___x_657_;
v___y_642_ = v___x_656_;
v___y_643_ = v___x_659_;
goto v___jp_640_;
}
}
}
}
}
else
{
lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_674_; 
lean_del_object(v___x_604_);
v___x_669_ = lean_nat_add(v___x_608_, v_size_610_);
lean_dec(v_size_610_);
v___x_670_ = lean_nat_add(v___x_669_, v_size_609_);
lean_dec(v___x_669_);
v___x_671_ = lean_nat_add(v___x_608_, v_size_609_);
v___x_672_ = lean_nat_add(v___x_671_, v_size_627_);
lean_dec(v___x_671_);
lean_inc_ref(v_r_602_);
if (v_isShared_625_ == 0)
{
lean_ctor_set(v___x_624_, 4, v_r_602_);
lean_ctor_set(v___x_624_, 3, v_r_614_);
lean_ctor_set(v___x_624_, 2, v_v_600_);
lean_ctor_set(v___x_624_, 1, v_k_599_);
lean_ctor_set(v___x_624_, 0, v___x_672_);
v___x_674_ = v___x_624_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_687_; 
v_reuseFailAlloc_687_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_687_, 0, v___x_672_);
lean_ctor_set(v_reuseFailAlloc_687_, 1, v_k_599_);
lean_ctor_set(v_reuseFailAlloc_687_, 2, v_v_600_);
lean_ctor_set(v_reuseFailAlloc_687_, 3, v_r_614_);
lean_ctor_set(v_reuseFailAlloc_687_, 4, v_r_602_);
v___x_674_ = v_reuseFailAlloc_687_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
lean_object* v___x_676_; uint8_t v_isShared_677_; uint8_t v_isSharedCheck_681_; 
v_isSharedCheck_681_ = !lean_is_exclusive(v_r_602_);
if (v_isSharedCheck_681_ == 0)
{
lean_object* v_unused_682_; lean_object* v_unused_683_; lean_object* v_unused_684_; lean_object* v_unused_685_; lean_object* v_unused_686_; 
v_unused_682_ = lean_ctor_get(v_r_602_, 4);
lean_dec(v_unused_682_);
v_unused_683_ = lean_ctor_get(v_r_602_, 3);
lean_dec(v_unused_683_);
v_unused_684_ = lean_ctor_get(v_r_602_, 2);
lean_dec(v_unused_684_);
v_unused_685_ = lean_ctor_get(v_r_602_, 1);
lean_dec(v_unused_685_);
v_unused_686_ = lean_ctor_get(v_r_602_, 0);
lean_dec(v_unused_686_);
v___x_676_ = v_r_602_;
v_isShared_677_ = v_isSharedCheck_681_;
goto v_resetjp_675_;
}
else
{
lean_dec(v_r_602_);
v___x_676_ = lean_box(0);
v_isShared_677_ = v_isSharedCheck_681_;
goto v_resetjp_675_;
}
v_resetjp_675_:
{
lean_object* v___x_679_; 
if (v_isShared_677_ == 0)
{
lean_ctor_set(v___x_676_, 4, v___x_674_);
lean_ctor_set(v___x_676_, 3, v_l_613_);
lean_ctor_set(v___x_676_, 2, v_v_612_);
lean_ctor_set(v___x_676_, 1, v_k_611_);
lean_ctor_set(v___x_676_, 0, v___x_670_);
v___x_679_ = v___x_676_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v___x_670_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v_k_611_);
lean_ctor_set(v_reuseFailAlloc_680_, 2, v_v_612_);
lean_ctor_set(v_reuseFailAlloc_680_, 3, v_l_613_);
lean_ctor_set(v_reuseFailAlloc_680_, 4, v___x_674_);
v___x_679_ = v_reuseFailAlloc_680_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
return v___x_679_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_694_; 
v_l_694_ = lean_ctor_get(v_impl_607_, 3);
if (!lean_is_scalar(v_l_694_))
{
lean_object* v_r_695_; lean_object* v_k_696_; lean_object* v_v_697_; lean_object* v___x_699_; uint8_t v_isShared_700_; uint8_t v_isSharedCheck_708_; 
lean_inc_ref(v_l_694_);
v_r_695_ = lean_ctor_get(v_impl_607_, 4);
v_k_696_ = lean_ctor_get(v_impl_607_, 1);
v_v_697_ = lean_ctor_get(v_impl_607_, 2);
v_isSharedCheck_708_ = !lean_is_exclusive(v_impl_607_);
if (v_isSharedCheck_708_ == 0)
{
lean_object* v_unused_709_; lean_object* v_unused_710_; 
v_unused_709_ = lean_ctor_get(v_impl_607_, 3);
lean_dec(v_unused_709_);
v_unused_710_ = lean_ctor_get(v_impl_607_, 0);
lean_dec(v_unused_710_);
v___x_699_ = v_impl_607_;
v_isShared_700_ = v_isSharedCheck_708_;
goto v_resetjp_698_;
}
else
{
lean_inc(v_r_695_);
lean_inc(v_v_697_);
lean_inc(v_k_696_);
lean_dec(v_impl_607_);
v___x_699_ = lean_box(0);
v_isShared_700_ = v_isSharedCheck_708_;
goto v_resetjp_698_;
}
v_resetjp_698_:
{
lean_object* v___x_701_; lean_object* v___x_703_; 
v___x_701_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_695_);
if (v_isShared_700_ == 0)
{
lean_ctor_set(v___x_699_, 3, v_r_695_);
lean_ctor_set(v___x_699_, 2, v_v_600_);
lean_ctor_set(v___x_699_, 1, v_k_599_);
lean_ctor_set(v___x_699_, 0, v___x_608_);
v___x_703_ = v___x_699_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v___x_608_);
lean_ctor_set(v_reuseFailAlloc_707_, 1, v_k_599_);
lean_ctor_set(v_reuseFailAlloc_707_, 2, v_v_600_);
lean_ctor_set(v_reuseFailAlloc_707_, 3, v_r_695_);
lean_ctor_set(v_reuseFailAlloc_707_, 4, v_r_695_);
v___x_703_ = v_reuseFailAlloc_707_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
lean_object* v___x_705_; 
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 4, v___x_703_);
lean_ctor_set(v___x_604_, 3, v_l_694_);
lean_ctor_set(v___x_604_, 2, v_v_697_);
lean_ctor_set(v___x_604_, 1, v_k_696_);
lean_ctor_set(v___x_604_, 0, v___x_701_);
v___x_705_ = v___x_604_;
goto v_reusejp_704_;
}
else
{
lean_object* v_reuseFailAlloc_706_; 
v_reuseFailAlloc_706_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_706_, 0, v___x_701_);
lean_ctor_set(v_reuseFailAlloc_706_, 1, v_k_696_);
lean_ctor_set(v_reuseFailAlloc_706_, 2, v_v_697_);
lean_ctor_set(v_reuseFailAlloc_706_, 3, v_l_694_);
lean_ctor_set(v_reuseFailAlloc_706_, 4, v___x_703_);
v___x_705_ = v_reuseFailAlloc_706_;
goto v_reusejp_704_;
}
v_reusejp_704_:
{
return v___x_705_;
}
}
}
}
else
{
lean_object* v_r_711_; 
v_r_711_ = lean_ctor_get(v_impl_607_, 4);
lean_inc(v_r_711_);
if (!lean_is_scalar(v_r_711_))
{
lean_object* v_k_712_; lean_object* v_v_713_; lean_object* v___x_715_; uint8_t v_isShared_716_; uint8_t v_isSharedCheck_736_; 
lean_inc(v_l_694_);
v_k_712_ = lean_ctor_get(v_impl_607_, 1);
v_v_713_ = lean_ctor_get(v_impl_607_, 2);
v_isSharedCheck_736_ = !lean_is_exclusive(v_impl_607_);
if (v_isSharedCheck_736_ == 0)
{
lean_object* v_unused_737_; lean_object* v_unused_738_; lean_object* v_unused_739_; 
v_unused_737_ = lean_ctor_get(v_impl_607_, 4);
lean_dec(v_unused_737_);
v_unused_738_ = lean_ctor_get(v_impl_607_, 3);
lean_dec(v_unused_738_);
v_unused_739_ = lean_ctor_get(v_impl_607_, 0);
lean_dec(v_unused_739_);
v___x_715_ = v_impl_607_;
v_isShared_716_ = v_isSharedCheck_736_;
goto v_resetjp_714_;
}
else
{
lean_inc(v_v_713_);
lean_inc(v_k_712_);
lean_dec(v_impl_607_);
v___x_715_ = lean_box(0);
v_isShared_716_ = v_isSharedCheck_736_;
goto v_resetjp_714_;
}
v_resetjp_714_:
{
lean_object* v_k_717_; lean_object* v_v_718_; lean_object* v___x_720_; uint8_t v_isShared_721_; uint8_t v_isSharedCheck_732_; 
v_k_717_ = lean_ctor_get(v_r_711_, 1);
v_v_718_ = lean_ctor_get(v_r_711_, 2);
v_isSharedCheck_732_ = !lean_is_exclusive(v_r_711_);
if (v_isSharedCheck_732_ == 0)
{
lean_object* v_unused_733_; lean_object* v_unused_734_; lean_object* v_unused_735_; 
v_unused_733_ = lean_ctor_get(v_r_711_, 4);
lean_dec(v_unused_733_);
v_unused_734_ = lean_ctor_get(v_r_711_, 3);
lean_dec(v_unused_734_);
v_unused_735_ = lean_ctor_get(v_r_711_, 0);
lean_dec(v_unused_735_);
v___x_720_ = v_r_711_;
v_isShared_721_ = v_isSharedCheck_732_;
goto v_resetjp_719_;
}
else
{
lean_inc(v_v_718_);
lean_inc(v_k_717_);
lean_dec(v_r_711_);
v___x_720_ = lean_box(0);
v_isShared_721_ = v_isSharedCheck_732_;
goto v_resetjp_719_;
}
v_resetjp_719_:
{
lean_object* v___x_722_; lean_object* v___x_724_; 
v___x_722_ = lean_unsigned_to_nat(3u);
if (v_isShared_721_ == 0)
{
lean_ctor_set(v___x_720_, 4, v_l_694_);
lean_ctor_set(v___x_720_, 3, v_l_694_);
lean_ctor_set(v___x_720_, 2, v_v_713_);
lean_ctor_set(v___x_720_, 1, v_k_712_);
lean_ctor_set(v___x_720_, 0, v___x_608_);
v___x_724_ = v___x_720_;
goto v_reusejp_723_;
}
else
{
lean_object* v_reuseFailAlloc_731_; 
v_reuseFailAlloc_731_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_731_, 0, v___x_608_);
lean_ctor_set(v_reuseFailAlloc_731_, 1, v_k_712_);
lean_ctor_set(v_reuseFailAlloc_731_, 2, v_v_713_);
lean_ctor_set(v_reuseFailAlloc_731_, 3, v_l_694_);
lean_ctor_set(v_reuseFailAlloc_731_, 4, v_l_694_);
v___x_724_ = v_reuseFailAlloc_731_;
goto v_reusejp_723_;
}
v_reusejp_723_:
{
lean_object* v___x_726_; 
if (v_isShared_716_ == 0)
{
lean_ctor_set(v___x_715_, 4, v_l_694_);
lean_ctor_set(v___x_715_, 2, v_v_600_);
lean_ctor_set(v___x_715_, 1, v_k_599_);
lean_ctor_set(v___x_715_, 0, v___x_608_);
v___x_726_ = v___x_715_;
goto v_reusejp_725_;
}
else
{
lean_object* v_reuseFailAlloc_730_; 
v_reuseFailAlloc_730_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_730_, 0, v___x_608_);
lean_ctor_set(v_reuseFailAlloc_730_, 1, v_k_599_);
lean_ctor_set(v_reuseFailAlloc_730_, 2, v_v_600_);
lean_ctor_set(v_reuseFailAlloc_730_, 3, v_l_694_);
lean_ctor_set(v_reuseFailAlloc_730_, 4, v_l_694_);
v___x_726_ = v_reuseFailAlloc_730_;
goto v_reusejp_725_;
}
v_reusejp_725_:
{
lean_object* v___x_728_; 
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 4, v___x_726_);
lean_ctor_set(v___x_604_, 3, v___x_724_);
lean_ctor_set(v___x_604_, 2, v_v_718_);
lean_ctor_set(v___x_604_, 1, v_k_717_);
lean_ctor_set(v___x_604_, 0, v___x_722_);
v___x_728_ = v___x_604_;
goto v_reusejp_727_;
}
else
{
lean_object* v_reuseFailAlloc_729_; 
v_reuseFailAlloc_729_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_729_, 0, v___x_722_);
lean_ctor_set(v_reuseFailAlloc_729_, 1, v_k_717_);
lean_ctor_set(v_reuseFailAlloc_729_, 2, v_v_718_);
lean_ctor_set(v_reuseFailAlloc_729_, 3, v___x_724_);
lean_ctor_set(v_reuseFailAlloc_729_, 4, v___x_726_);
v___x_728_ = v_reuseFailAlloc_729_;
goto v_reusejp_727_;
}
v_reusejp_727_:
{
return v___x_728_;
}
}
}
}
}
}
else
{
lean_object* v___x_740_; lean_object* v___x_742_; 
v___x_740_ = lean_unsigned_to_nat(2u);
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 4, v_r_711_);
lean_ctor_set(v___x_604_, 3, v_impl_607_);
lean_ctor_set(v___x_604_, 0, v___x_740_);
v___x_742_ = v___x_604_;
goto v_reusejp_741_;
}
else
{
lean_object* v_reuseFailAlloc_743_; 
v_reuseFailAlloc_743_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_743_, 0, v___x_740_);
lean_ctor_set(v_reuseFailAlloc_743_, 1, v_k_599_);
lean_ctor_set(v_reuseFailAlloc_743_, 2, v_v_600_);
lean_ctor_set(v_reuseFailAlloc_743_, 3, v_impl_607_);
lean_ctor_set(v_reuseFailAlloc_743_, 4, v_r_711_);
v___x_742_ = v_reuseFailAlloc_743_;
goto v_reusejp_741_;
}
v_reusejp_741_:
{
return v___x_742_;
}
}
}
}
}
case 1:
{
lean_object* v___x_745_; 
lean_dec(v_v_600_);
lean_dec(v_k_599_);
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 2, v_v_596_);
lean_ctor_set(v___x_604_, 1, v_k_595_);
v___x_745_ = v___x_604_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_746_; 
v_reuseFailAlloc_746_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_746_, 0, v_size_598_);
lean_ctor_set(v_reuseFailAlloc_746_, 1, v_k_595_);
lean_ctor_set(v_reuseFailAlloc_746_, 2, v_v_596_);
lean_ctor_set(v_reuseFailAlloc_746_, 3, v_l_601_);
lean_ctor_set(v_reuseFailAlloc_746_, 4, v_r_602_);
v___x_745_ = v_reuseFailAlloc_746_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
return v___x_745_;
}
}
case 2:
{
lean_object* v_impl_747_; lean_object* v___x_748_; 
lean_dec(v_size_598_);
v_impl_747_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_k_595_, v_v_596_, v_r_602_);
v___x_748_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_601_))
{
lean_object* v_size_749_; lean_object* v_size_750_; lean_object* v_k_751_; lean_object* v_v_752_; lean_object* v_l_753_; lean_object* v_r_754_; lean_object* v___x_755_; lean_object* v___x_756_; uint8_t v___x_757_; 
v_size_749_ = lean_ctor_get(v_l_601_, 0);
v_size_750_ = lean_ctor_get(v_impl_747_, 0);
v_k_751_ = lean_ctor_get(v_impl_747_, 1);
v_v_752_ = lean_ctor_get(v_impl_747_, 2);
v_l_753_ = lean_ctor_get(v_impl_747_, 3);
lean_inc(v_l_753_);
v_r_754_ = lean_ctor_get(v_impl_747_, 4);
v___x_755_ = lean_unsigned_to_nat(3u);
v___x_756_ = lean_nat_mul(v___x_755_, v_size_749_);
v___x_757_ = lean_nat_dec_lt(v___x_756_, v_size_750_);
lean_dec(v___x_756_);
if (v___x_757_ == 0)
{
lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_761_; 
lean_dec(v_l_753_);
v___x_758_ = lean_nat_add(v___x_748_, v_size_749_);
v___x_759_ = lean_nat_add(v___x_758_, v_size_750_);
lean_dec(v___x_758_);
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 4, v_impl_747_);
lean_ctor_set(v___x_604_, 0, v___x_759_);
v___x_761_ = v___x_604_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v___x_759_);
lean_ctor_set(v_reuseFailAlloc_762_, 1, v_k_599_);
lean_ctor_set(v_reuseFailAlloc_762_, 2, v_v_600_);
lean_ctor_set(v_reuseFailAlloc_762_, 3, v_l_601_);
lean_ctor_set(v_reuseFailAlloc_762_, 4, v_impl_747_);
v___x_761_ = v_reuseFailAlloc_762_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
return v___x_761_;
}
}
else
{
lean_object* v___x_764_; uint8_t v_isShared_765_; uint8_t v_isSharedCheck_826_; 
lean_inc(v_r_754_);
lean_inc(v_v_752_);
lean_inc(v_k_751_);
lean_inc(v_size_750_);
v_isSharedCheck_826_ = !lean_is_exclusive(v_impl_747_);
if (v_isSharedCheck_826_ == 0)
{
lean_object* v_unused_827_; lean_object* v_unused_828_; lean_object* v_unused_829_; lean_object* v_unused_830_; lean_object* v_unused_831_; 
v_unused_827_ = lean_ctor_get(v_impl_747_, 4);
lean_dec(v_unused_827_);
v_unused_828_ = lean_ctor_get(v_impl_747_, 3);
lean_dec(v_unused_828_);
v_unused_829_ = lean_ctor_get(v_impl_747_, 2);
lean_dec(v_unused_829_);
v_unused_830_ = lean_ctor_get(v_impl_747_, 1);
lean_dec(v_unused_830_);
v_unused_831_ = lean_ctor_get(v_impl_747_, 0);
lean_dec(v_unused_831_);
v___x_764_ = v_impl_747_;
v_isShared_765_ = v_isSharedCheck_826_;
goto v_resetjp_763_;
}
else
{
lean_dec(v_impl_747_);
v___x_764_ = lean_box(0);
v_isShared_765_ = v_isSharedCheck_826_;
goto v_resetjp_763_;
}
v_resetjp_763_:
{
lean_object* v_size_766_; lean_object* v_k_767_; lean_object* v_v_768_; lean_object* v_l_769_; lean_object* v_r_770_; lean_object* v_size_771_; lean_object* v___x_772_; lean_object* v___x_773_; uint8_t v___x_774_; 
v_size_766_ = lean_ctor_get(v_l_753_, 0);
v_k_767_ = lean_ctor_get(v_l_753_, 1);
v_v_768_ = lean_ctor_get(v_l_753_, 2);
v_l_769_ = lean_ctor_get(v_l_753_, 3);
v_r_770_ = lean_ctor_get(v_l_753_, 4);
v_size_771_ = lean_ctor_get(v_r_754_, 0);
v___x_772_ = lean_unsigned_to_nat(2u);
v___x_773_ = lean_nat_mul(v___x_772_, v_size_771_);
v___x_774_ = lean_nat_dec_lt(v_size_766_, v___x_773_);
lean_dec(v___x_773_);
if (v___x_774_ == 0)
{
lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_802_; 
lean_inc(v_r_770_);
lean_inc(v_l_769_);
lean_inc(v_v_768_);
lean_inc(v_k_767_);
v_isSharedCheck_802_ = !lean_is_exclusive(v_l_753_);
if (v_isSharedCheck_802_ == 0)
{
lean_object* v_unused_803_; lean_object* v_unused_804_; lean_object* v_unused_805_; lean_object* v_unused_806_; lean_object* v_unused_807_; 
v_unused_803_ = lean_ctor_get(v_l_753_, 4);
lean_dec(v_unused_803_);
v_unused_804_ = lean_ctor_get(v_l_753_, 3);
lean_dec(v_unused_804_);
v_unused_805_ = lean_ctor_get(v_l_753_, 2);
lean_dec(v_unused_805_);
v_unused_806_ = lean_ctor_get(v_l_753_, 1);
lean_dec(v_unused_806_);
v_unused_807_ = lean_ctor_get(v_l_753_, 0);
lean_dec(v_unused_807_);
v___x_776_ = v_l_753_;
v_isShared_777_ = v_isSharedCheck_802_;
goto v_resetjp_775_;
}
else
{
lean_dec(v_l_753_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_802_;
goto v_resetjp_775_;
}
v_resetjp_775_:
{
lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___y_781_; lean_object* v___y_782_; lean_object* v___y_783_; lean_object* v___y_792_; 
v___x_778_ = lean_nat_add(v___x_748_, v_size_749_);
v___x_779_ = lean_nat_add(v___x_778_, v_size_750_);
lean_dec(v_size_750_);
if (!lean_is_scalar(v_l_769_))
{
lean_object* v_size_800_; 
v_size_800_ = lean_ctor_get(v_l_769_, 0);
lean_inc(v_size_800_);
v___y_792_ = v_size_800_;
goto v___jp_791_;
}
else
{
lean_object* v___x_801_; 
v___x_801_ = lean_unsigned_to_nat(0u);
v___y_792_ = v___x_801_;
goto v___jp_791_;
}
v___jp_780_:
{
lean_object* v___x_784_; lean_object* v___x_786_; 
v___x_784_ = lean_nat_add(v___y_782_, v___y_783_);
lean_dec(v___y_783_);
lean_dec(v___y_782_);
if (v_isShared_777_ == 0)
{
lean_ctor_set(v___x_776_, 4, v_r_754_);
lean_ctor_set(v___x_776_, 3, v_r_770_);
lean_ctor_set(v___x_776_, 2, v_v_752_);
lean_ctor_set(v___x_776_, 1, v_k_751_);
lean_ctor_set(v___x_776_, 0, v___x_784_);
v___x_786_ = v___x_776_;
goto v_reusejp_785_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v___x_784_);
lean_ctor_set(v_reuseFailAlloc_790_, 1, v_k_751_);
lean_ctor_set(v_reuseFailAlloc_790_, 2, v_v_752_);
lean_ctor_set(v_reuseFailAlloc_790_, 3, v_r_770_);
lean_ctor_set(v_reuseFailAlloc_790_, 4, v_r_754_);
v___x_786_ = v_reuseFailAlloc_790_;
goto v_reusejp_785_;
}
v_reusejp_785_:
{
lean_object* v___x_788_; 
if (v_isShared_765_ == 0)
{
lean_ctor_set(v___x_764_, 4, v___x_786_);
lean_ctor_set(v___x_764_, 3, v___y_781_);
lean_ctor_set(v___x_764_, 2, v_v_768_);
lean_ctor_set(v___x_764_, 1, v_k_767_);
lean_ctor_set(v___x_764_, 0, v___x_779_);
v___x_788_ = v___x_764_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v___x_779_);
lean_ctor_set(v_reuseFailAlloc_789_, 1, v_k_767_);
lean_ctor_set(v_reuseFailAlloc_789_, 2, v_v_768_);
lean_ctor_set(v_reuseFailAlloc_789_, 3, v___y_781_);
lean_ctor_set(v_reuseFailAlloc_789_, 4, v___x_786_);
v___x_788_ = v_reuseFailAlloc_789_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
return v___x_788_;
}
}
}
v___jp_791_:
{
lean_object* v___x_793_; lean_object* v___x_795_; 
v___x_793_ = lean_nat_add(v___x_778_, v___y_792_);
lean_dec(v___y_792_);
lean_dec(v___x_778_);
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 4, v_l_769_);
lean_ctor_set(v___x_604_, 0, v___x_793_);
v___x_795_ = v___x_604_;
goto v_reusejp_794_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v___x_793_);
lean_ctor_set(v_reuseFailAlloc_799_, 1, v_k_599_);
lean_ctor_set(v_reuseFailAlloc_799_, 2, v_v_600_);
lean_ctor_set(v_reuseFailAlloc_799_, 3, v_l_601_);
lean_ctor_set(v_reuseFailAlloc_799_, 4, v_l_769_);
v___x_795_ = v_reuseFailAlloc_799_;
goto v_reusejp_794_;
}
v_reusejp_794_:
{
lean_object* v___x_796_; 
v___x_796_ = lean_nat_add(v___x_748_, v_size_771_);
if (!lean_is_scalar(v_r_770_))
{
lean_object* v_size_797_; 
v_size_797_ = lean_ctor_get(v_r_770_, 0);
lean_inc(v_size_797_);
v___y_781_ = v___x_795_;
v___y_782_ = v___x_796_;
v___y_783_ = v_size_797_;
goto v___jp_780_;
}
else
{
lean_object* v___x_798_; 
v___x_798_ = lean_unsigned_to_nat(0u);
v___y_781_ = v___x_795_;
v___y_782_ = v___x_796_;
v___y_783_ = v___x_798_;
goto v___jp_780_;
}
}
}
}
}
else
{
lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_812_; 
lean_del_object(v___x_604_);
v___x_808_ = lean_nat_add(v___x_748_, v_size_749_);
v___x_809_ = lean_nat_add(v___x_808_, v_size_750_);
lean_dec(v_size_750_);
v___x_810_ = lean_nat_add(v___x_808_, v_size_766_);
lean_dec(v___x_808_);
lean_inc_ref(v_l_601_);
if (v_isShared_765_ == 0)
{
lean_ctor_set(v___x_764_, 4, v_l_753_);
lean_ctor_set(v___x_764_, 3, v_l_601_);
lean_ctor_set(v___x_764_, 2, v_v_600_);
lean_ctor_set(v___x_764_, 1, v_k_599_);
lean_ctor_set(v___x_764_, 0, v___x_810_);
v___x_812_ = v___x_764_;
goto v_reusejp_811_;
}
else
{
lean_object* v_reuseFailAlloc_825_; 
v_reuseFailAlloc_825_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_825_, 0, v___x_810_);
lean_ctor_set(v_reuseFailAlloc_825_, 1, v_k_599_);
lean_ctor_set(v_reuseFailAlloc_825_, 2, v_v_600_);
lean_ctor_set(v_reuseFailAlloc_825_, 3, v_l_601_);
lean_ctor_set(v_reuseFailAlloc_825_, 4, v_l_753_);
v___x_812_ = v_reuseFailAlloc_825_;
goto v_reusejp_811_;
}
v_reusejp_811_:
{
lean_object* v___x_814_; uint8_t v_isShared_815_; uint8_t v_isSharedCheck_819_; 
v_isSharedCheck_819_ = !lean_is_exclusive(v_l_601_);
if (v_isSharedCheck_819_ == 0)
{
lean_object* v_unused_820_; lean_object* v_unused_821_; lean_object* v_unused_822_; lean_object* v_unused_823_; lean_object* v_unused_824_; 
v_unused_820_ = lean_ctor_get(v_l_601_, 4);
lean_dec(v_unused_820_);
v_unused_821_ = lean_ctor_get(v_l_601_, 3);
lean_dec(v_unused_821_);
v_unused_822_ = lean_ctor_get(v_l_601_, 2);
lean_dec(v_unused_822_);
v_unused_823_ = lean_ctor_get(v_l_601_, 1);
lean_dec(v_unused_823_);
v_unused_824_ = lean_ctor_get(v_l_601_, 0);
lean_dec(v_unused_824_);
v___x_814_ = v_l_601_;
v_isShared_815_ = v_isSharedCheck_819_;
goto v_resetjp_813_;
}
else
{
lean_dec(v_l_601_);
v___x_814_ = lean_box(0);
v_isShared_815_ = v_isSharedCheck_819_;
goto v_resetjp_813_;
}
v_resetjp_813_:
{
lean_object* v___x_817_; 
if (v_isShared_815_ == 0)
{
lean_ctor_set(v___x_814_, 4, v_r_754_);
lean_ctor_set(v___x_814_, 3, v___x_812_);
lean_ctor_set(v___x_814_, 2, v_v_752_);
lean_ctor_set(v___x_814_, 1, v_k_751_);
lean_ctor_set(v___x_814_, 0, v___x_809_);
v___x_817_ = v___x_814_;
goto v_reusejp_816_;
}
else
{
lean_object* v_reuseFailAlloc_818_; 
v_reuseFailAlloc_818_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_818_, 0, v___x_809_);
lean_ctor_set(v_reuseFailAlloc_818_, 1, v_k_751_);
lean_ctor_set(v_reuseFailAlloc_818_, 2, v_v_752_);
lean_ctor_set(v_reuseFailAlloc_818_, 3, v___x_812_);
lean_ctor_set(v_reuseFailAlloc_818_, 4, v_r_754_);
v___x_817_ = v_reuseFailAlloc_818_;
goto v_reusejp_816_;
}
v_reusejp_816_:
{
return v___x_817_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_832_; 
v_l_832_ = lean_ctor_get(v_impl_747_, 3);
lean_inc(v_l_832_);
if (!lean_is_scalar(v_l_832_))
{
lean_object* v_r_833_; lean_object* v_k_834_; lean_object* v_v_835_; lean_object* v___x_837_; uint8_t v_isShared_838_; uint8_t v_isSharedCheck_858_; 
v_r_833_ = lean_ctor_get(v_impl_747_, 4);
v_k_834_ = lean_ctor_get(v_impl_747_, 1);
v_v_835_ = lean_ctor_get(v_impl_747_, 2);
v_isSharedCheck_858_ = !lean_is_exclusive(v_impl_747_);
if (v_isSharedCheck_858_ == 0)
{
lean_object* v_unused_859_; lean_object* v_unused_860_; 
v_unused_859_ = lean_ctor_get(v_impl_747_, 3);
lean_dec(v_unused_859_);
v_unused_860_ = lean_ctor_get(v_impl_747_, 0);
lean_dec(v_unused_860_);
v___x_837_ = v_impl_747_;
v_isShared_838_ = v_isSharedCheck_858_;
goto v_resetjp_836_;
}
else
{
lean_inc(v_r_833_);
lean_inc(v_v_835_);
lean_inc(v_k_834_);
lean_dec(v_impl_747_);
v___x_837_ = lean_box(0);
v_isShared_838_ = v_isSharedCheck_858_;
goto v_resetjp_836_;
}
v_resetjp_836_:
{
lean_object* v_k_839_; lean_object* v_v_840_; lean_object* v___x_842_; uint8_t v_isShared_843_; uint8_t v_isSharedCheck_854_; 
v_k_839_ = lean_ctor_get(v_l_832_, 1);
v_v_840_ = lean_ctor_get(v_l_832_, 2);
v_isSharedCheck_854_ = !lean_is_exclusive(v_l_832_);
if (v_isSharedCheck_854_ == 0)
{
lean_object* v_unused_855_; lean_object* v_unused_856_; lean_object* v_unused_857_; 
v_unused_855_ = lean_ctor_get(v_l_832_, 4);
lean_dec(v_unused_855_);
v_unused_856_ = lean_ctor_get(v_l_832_, 3);
lean_dec(v_unused_856_);
v_unused_857_ = lean_ctor_get(v_l_832_, 0);
lean_dec(v_unused_857_);
v___x_842_ = v_l_832_;
v_isShared_843_ = v_isSharedCheck_854_;
goto v_resetjp_841_;
}
else
{
lean_inc(v_v_840_);
lean_inc(v_k_839_);
lean_dec(v_l_832_);
v___x_842_ = lean_box(0);
v_isShared_843_ = v_isSharedCheck_854_;
goto v_resetjp_841_;
}
v_resetjp_841_:
{
lean_object* v___x_844_; lean_object* v___x_846_; 
v___x_844_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_833_, 2);
if (v_isShared_843_ == 0)
{
lean_ctor_set(v___x_842_, 4, v_r_833_);
lean_ctor_set(v___x_842_, 3, v_r_833_);
lean_ctor_set(v___x_842_, 2, v_v_600_);
lean_ctor_set(v___x_842_, 1, v_k_599_);
lean_ctor_set(v___x_842_, 0, v___x_748_);
v___x_846_ = v___x_842_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v___x_748_);
lean_ctor_set(v_reuseFailAlloc_853_, 1, v_k_599_);
lean_ctor_set(v_reuseFailAlloc_853_, 2, v_v_600_);
lean_ctor_set(v_reuseFailAlloc_853_, 3, v_r_833_);
lean_ctor_set(v_reuseFailAlloc_853_, 4, v_r_833_);
v___x_846_ = v_reuseFailAlloc_853_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
lean_object* v___x_848_; 
lean_inc(v_r_833_);
if (v_isShared_838_ == 0)
{
lean_ctor_set(v___x_837_, 3, v_r_833_);
lean_ctor_set(v___x_837_, 0, v___x_748_);
v___x_848_ = v___x_837_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_852_; 
v_reuseFailAlloc_852_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_852_, 0, v___x_748_);
lean_ctor_set(v_reuseFailAlloc_852_, 1, v_k_834_);
lean_ctor_set(v_reuseFailAlloc_852_, 2, v_v_835_);
lean_ctor_set(v_reuseFailAlloc_852_, 3, v_r_833_);
lean_ctor_set(v_reuseFailAlloc_852_, 4, v_r_833_);
v___x_848_ = v_reuseFailAlloc_852_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
lean_object* v___x_850_; 
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 4, v___x_848_);
lean_ctor_set(v___x_604_, 3, v___x_846_);
lean_ctor_set(v___x_604_, 2, v_v_840_);
lean_ctor_set(v___x_604_, 1, v_k_839_);
lean_ctor_set(v___x_604_, 0, v___x_844_);
v___x_850_ = v___x_604_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_851_; 
v_reuseFailAlloc_851_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_851_, 0, v___x_844_);
lean_ctor_set(v_reuseFailAlloc_851_, 1, v_k_839_);
lean_ctor_set(v_reuseFailAlloc_851_, 2, v_v_840_);
lean_ctor_set(v_reuseFailAlloc_851_, 3, v___x_846_);
lean_ctor_set(v_reuseFailAlloc_851_, 4, v___x_848_);
v___x_850_ = v_reuseFailAlloc_851_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
return v___x_850_;
}
}
}
}
}
}
else
{
lean_object* v_r_861_; 
v_r_861_ = lean_ctor_get(v_impl_747_, 4);
lean_inc(v_r_861_);
if (!lean_is_scalar(v_r_861_))
{
lean_object* v_k_862_; lean_object* v_v_863_; lean_object* v___x_865_; uint8_t v_isShared_866_; uint8_t v_isSharedCheck_874_; 
v_k_862_ = lean_ctor_get(v_impl_747_, 1);
v_v_863_ = lean_ctor_get(v_impl_747_, 2);
v_isSharedCheck_874_ = !lean_is_exclusive(v_impl_747_);
if (v_isSharedCheck_874_ == 0)
{
lean_object* v_unused_875_; lean_object* v_unused_876_; lean_object* v_unused_877_; 
v_unused_875_ = lean_ctor_get(v_impl_747_, 4);
lean_dec(v_unused_875_);
v_unused_876_ = lean_ctor_get(v_impl_747_, 3);
lean_dec(v_unused_876_);
v_unused_877_ = lean_ctor_get(v_impl_747_, 0);
lean_dec(v_unused_877_);
v___x_865_ = v_impl_747_;
v_isShared_866_ = v_isSharedCheck_874_;
goto v_resetjp_864_;
}
else
{
lean_inc(v_v_863_);
lean_inc(v_k_862_);
lean_dec(v_impl_747_);
v___x_865_ = lean_box(0);
v_isShared_866_ = v_isSharedCheck_874_;
goto v_resetjp_864_;
}
v_resetjp_864_:
{
lean_object* v___x_867_; lean_object* v___x_869_; 
v___x_867_ = lean_unsigned_to_nat(3u);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 4, v_l_832_);
lean_ctor_set(v___x_865_, 2, v_v_600_);
lean_ctor_set(v___x_865_, 1, v_k_599_);
lean_ctor_set(v___x_865_, 0, v___x_748_);
v___x_869_ = v___x_865_;
goto v_reusejp_868_;
}
else
{
lean_object* v_reuseFailAlloc_873_; 
v_reuseFailAlloc_873_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_873_, 0, v___x_748_);
lean_ctor_set(v_reuseFailAlloc_873_, 1, v_k_599_);
lean_ctor_set(v_reuseFailAlloc_873_, 2, v_v_600_);
lean_ctor_set(v_reuseFailAlloc_873_, 3, v_l_832_);
lean_ctor_set(v_reuseFailAlloc_873_, 4, v_l_832_);
v___x_869_ = v_reuseFailAlloc_873_;
goto v_reusejp_868_;
}
v_reusejp_868_:
{
lean_object* v___x_871_; 
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 4, v_r_861_);
lean_ctor_set(v___x_604_, 3, v___x_869_);
lean_ctor_set(v___x_604_, 2, v_v_863_);
lean_ctor_set(v___x_604_, 1, v_k_862_);
lean_ctor_set(v___x_604_, 0, v___x_867_);
v___x_871_ = v___x_604_;
goto v_reusejp_870_;
}
else
{
lean_object* v_reuseFailAlloc_872_; 
v_reuseFailAlloc_872_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_872_, 0, v___x_867_);
lean_ctor_set(v_reuseFailAlloc_872_, 1, v_k_862_);
lean_ctor_set(v_reuseFailAlloc_872_, 2, v_v_863_);
lean_ctor_set(v_reuseFailAlloc_872_, 3, v___x_869_);
lean_ctor_set(v_reuseFailAlloc_872_, 4, v_r_861_);
v___x_871_ = v_reuseFailAlloc_872_;
goto v_reusejp_870_;
}
v_reusejp_870_:
{
return v___x_871_;
}
}
}
}
else
{
lean_object* v___x_878_; lean_object* v___x_880_; 
v___x_878_ = lean_unsigned_to_nat(2u);
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 4, v_impl_747_);
lean_ctor_set(v___x_604_, 3, v_r_861_);
lean_ctor_set(v___x_604_, 0, v___x_878_);
v___x_880_ = v___x_604_;
goto v_reusejp_879_;
}
else
{
lean_object* v_reuseFailAlloc_881_; 
v_reuseFailAlloc_881_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_881_, 0, v___x_878_);
lean_ctor_set(v_reuseFailAlloc_881_, 1, v_k_599_);
lean_ctor_set(v_reuseFailAlloc_881_, 2, v_v_600_);
lean_ctor_set(v_reuseFailAlloc_881_, 3, v_r_861_);
lean_ctor_set(v_reuseFailAlloc_881_, 4, v_impl_747_);
v___x_880_ = v_reuseFailAlloc_881_;
goto v_reusejp_879_;
}
v_reusejp_879_:
{
return v___x_880_;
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
lean_object* v___x_883_; lean_object* v___x_884_; 
v___x_883_ = lean_unsigned_to_nat(1u);
v___x_884_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_884_, 0, v___x_883_);
lean_ctor_set(v___x_884_, 1, v_k_595_);
lean_ctor_set(v___x_884_, 2, v_v_596_);
lean_ctor_set(v___x_884_, 3, v_t_597_);
lean_ctor_set(v___x_884_, 4, v_t_597_);
return v___x_884_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(lean_object* v_m_885_, lean_object* v_a_886_){
_start:
{
lean_object* v_buckets_887_; lean_object* v___x_888_; uint64_t v___x_889_; uint64_t v___x_890_; uint64_t v___x_891_; uint64_t v_fold_892_; uint64_t v___x_893_; uint64_t v___x_894_; uint64_t v___x_895_; size_t v___x_896_; size_t v___x_897_; size_t v___x_898_; size_t v___x_899_; size_t v___x_900_; lean_object* v___x_901_; uint8_t v___x_902_; 
v_buckets_887_ = lean_ctor_get(v_m_885_, 1);
v___x_888_ = lean_array_get_size(v_buckets_887_);
v___x_889_ = l_Lean_instHashableFVarId_hash(v_a_886_);
v___x_890_ = 32ULL;
v___x_891_ = lean_uint64_shift_right(v___x_889_, v___x_890_);
v_fold_892_ = lean_uint64_xor(v___x_889_, v___x_891_);
v___x_893_ = 16ULL;
v___x_894_ = lean_uint64_shift_right(v_fold_892_, v___x_893_);
v___x_895_ = lean_uint64_xor(v_fold_892_, v___x_894_);
v___x_896_ = lean_uint64_to_usize(v___x_895_);
v___x_897_ = lean_usize_of_nat(v___x_888_);
v___x_898_ = ((size_t)1ULL);
v___x_899_ = lean_usize_sub(v___x_897_, v___x_898_);
v___x_900_ = lean_usize_land(v___x_896_, v___x_899_);
v___x_901_ = lean_array_uget_borrowed(v_buckets_887_, v___x_900_);
v___x_902_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_886_, v___x_901_);
return v___x_902_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg___boxed(lean_object* v_m_903_, lean_object* v_a_904_){
_start:
{
uint8_t v_res_905_; lean_object* v_r_906_; 
v_res_905_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_m_903_, v_a_904_);
lean_dec(v_a_904_);
lean_dec_ref(v_m_903_);
v_r_906_ = lean_box(v_res_905_);
return v_r_906_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(lean_object* v_ctx_907_, lean_object* v_parents_908_, lean_object* v_child_909_){
_start:
{
lean_object* v_resetTargets_910_; lean_object* v_unconditionalBorrows_911_; lean_object* v_derivedValMap_912_; lean_object* v_varMap_913_; lean_object* v_jpLiveVarMap_914_; lean_object* v_idx_915_; lean_object* v___x_917_; uint8_t v_isShared_918_; uint8_t v_isSharedCheck_938_; 
v_resetTargets_910_ = lean_ctor_get(v_ctx_907_, 0);
v_unconditionalBorrows_911_ = lean_ctor_get(v_ctx_907_, 1);
v_derivedValMap_912_ = lean_ctor_get(v_ctx_907_, 2);
v_varMap_913_ = lean_ctor_get(v_ctx_907_, 3);
v_jpLiveVarMap_914_ = lean_ctor_get(v_ctx_907_, 4);
v_idx_915_ = lean_ctor_get(v_ctx_907_, 5);
v_isSharedCheck_938_ = !lean_is_exclusive(v_ctx_907_);
if (v_isSharedCheck_938_ == 0)
{
v___x_917_ = v_ctx_907_;
v_isShared_918_ = v_isSharedCheck_938_;
goto v_resetjp_916_;
}
else
{
lean_inc(v_idx_915_);
lean_inc(v_jpLiveVarMap_914_);
lean_inc(v_varMap_913_);
lean_inc(v_derivedValMap_912_);
lean_inc(v_unconditionalBorrows_911_);
lean_inc(v_resetTargets_910_);
lean_dec(v_ctx_907_);
v___x_917_ = lean_box(0);
v_isShared_918_ = v_isSharedCheck_938_;
goto v_resetjp_916_;
}
v_resetjp_916_:
{
lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v_derivedValMap_921_; uint8_t v___x_922_; 
v___x_919_ = lean_box(0);
lean_inc_ref(v_parents_908_);
v___x_920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_920_, 0, v_parents_908_);
lean_ctor_set(v___x_920_, 1, v___x_919_);
lean_inc(v_child_909_);
v_derivedValMap_921_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_child_909_, v___x_920_, v_derivedValMap_912_);
v___x_922_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_resetTargets_910_, v_child_909_);
if (v___x_922_ == 0)
{
lean_object* v___x_923_; lean_object* v___x_924_; uint8_t v___x_925_; 
v___x_923_ = lean_unsigned_to_nat(0u);
v___x_924_ = lean_array_get_size(v_parents_908_);
v___x_925_ = lean_nat_dec_lt(v___x_923_, v___x_924_);
if (v___x_925_ == 0)
{
lean_object* v___x_927_; 
lean_dec(v_child_909_);
lean_dec_ref(v_parents_908_);
if (v_isShared_918_ == 0)
{
lean_ctor_set(v___x_917_, 2, v_derivedValMap_921_);
v___x_927_ = v___x_917_;
goto v_reusejp_926_;
}
else
{
lean_object* v_reuseFailAlloc_928_; 
v_reuseFailAlloc_928_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_928_, 0, v_resetTargets_910_);
lean_ctor_set(v_reuseFailAlloc_928_, 1, v_unconditionalBorrows_911_);
lean_ctor_set(v_reuseFailAlloc_928_, 2, v_derivedValMap_921_);
lean_ctor_set(v_reuseFailAlloc_928_, 3, v_varMap_913_);
lean_ctor_set(v_reuseFailAlloc_928_, 4, v_jpLiveVarMap_914_);
lean_ctor_set(v_reuseFailAlloc_928_, 5, v_idx_915_);
v___x_927_ = v_reuseFailAlloc_928_;
goto v_reusejp_926_;
}
v_reusejp_926_:
{
return v___x_927_;
}
}
else
{
size_t v___x_929_; size_t v___x_930_; lean_object* v___x_931_; lean_object* v___x_933_; 
v___x_929_ = ((size_t)0ULL);
v___x_930_ = lean_usize_of_nat(v___x_924_);
v___x_931_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3(v_child_909_, v_parents_908_, v___x_929_, v___x_930_, v_derivedValMap_921_);
lean_dec_ref(v_parents_908_);
if (v_isShared_918_ == 0)
{
lean_ctor_set(v___x_917_, 2, v___x_931_);
v___x_933_ = v___x_917_;
goto v_reusejp_932_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v_resetTargets_910_);
lean_ctor_set(v_reuseFailAlloc_934_, 1, v_unconditionalBorrows_911_);
lean_ctor_set(v_reuseFailAlloc_934_, 2, v___x_931_);
lean_ctor_set(v_reuseFailAlloc_934_, 3, v_varMap_913_);
lean_ctor_set(v_reuseFailAlloc_934_, 4, v_jpLiveVarMap_914_);
lean_ctor_set(v_reuseFailAlloc_934_, 5, v_idx_915_);
v___x_933_ = v_reuseFailAlloc_934_;
goto v_reusejp_932_;
}
v_reusejp_932_:
{
return v___x_933_;
}
}
}
else
{
lean_object* v___x_936_; 
lean_dec(v_child_909_);
lean_dec_ref(v_parents_908_);
if (v_isShared_918_ == 0)
{
lean_ctor_set(v___x_917_, 2, v_derivedValMap_921_);
v___x_936_ = v___x_917_;
goto v_reusejp_935_;
}
else
{
lean_object* v_reuseFailAlloc_937_; 
v_reuseFailAlloc_937_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_937_, 0, v_resetTargets_910_);
lean_ctor_set(v_reuseFailAlloc_937_, 1, v_unconditionalBorrows_911_);
lean_ctor_set(v_reuseFailAlloc_937_, 2, v_derivedValMap_921_);
lean_ctor_set(v_reuseFailAlloc_937_, 3, v_varMap_913_);
lean_ctor_set(v_reuseFailAlloc_937_, 4, v_jpLiveVarMap_914_);
lean_ctor_set(v_reuseFailAlloc_937_, 5, v_idx_915_);
v___x_936_ = v_reuseFailAlloc_937_;
goto v_reusejp_935_;
}
v_reusejp_935_:
{
return v___x_936_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1(lean_object* v_00_u03b2_939_, lean_object* v_k_940_, lean_object* v_v_941_, lean_object* v_t_942_, lean_object* v_hl_943_){
_start:
{
lean_object* v___x_944_; 
v___x_944_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_k_940_, v_v_941_, v_t_942_);
return v___x_944_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2(lean_object* v_00_u03b2_945_, lean_object* v_m_946_, lean_object* v_a_947_){
_start:
{
uint8_t v___x_948_; 
v___x_948_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_m_946_, v_a_947_);
return v___x_948_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___boxed(lean_object* v_00_u03b2_949_, lean_object* v_m_950_, lean_object* v_a_951_){
_start:
{
uint8_t v_res_952_; lean_object* v_r_953_; 
v_res_952_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2(v_00_u03b2_949_, v_m_950_, v_a_951_);
lean_dec(v_a_951_);
lean_dec_ref(v_m_950_);
v_r_953_ = lean_box(v_res_952_);
return v_r_953_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(lean_object* v_ctx_954_, lean_object* v_fvarId_955_){
_start:
{
lean_object* v_resetTargets_956_; lean_object* v_unconditionalBorrows_957_; lean_object* v_derivedValMap_958_; lean_object* v_varMap_959_; lean_object* v_jpLiveVarMap_960_; lean_object* v_idx_961_; lean_object* v___x_963_; uint8_t v_isShared_964_; uint8_t v_isSharedCheck_969_; 
v_resetTargets_956_ = lean_ctor_get(v_ctx_954_, 0);
v_unconditionalBorrows_957_ = lean_ctor_get(v_ctx_954_, 1);
v_derivedValMap_958_ = lean_ctor_get(v_ctx_954_, 2);
v_varMap_959_ = lean_ctor_get(v_ctx_954_, 3);
v_jpLiveVarMap_960_ = lean_ctor_get(v_ctx_954_, 4);
v_idx_961_ = lean_ctor_get(v_ctx_954_, 5);
v_isSharedCheck_969_ = !lean_is_exclusive(v_ctx_954_);
if (v_isSharedCheck_969_ == 0)
{
v___x_963_ = v_ctx_954_;
v_isShared_964_ = v_isSharedCheck_969_;
goto v_resetjp_962_;
}
else
{
lean_inc(v_idx_961_);
lean_inc(v_jpLiveVarMap_960_);
lean_inc(v_varMap_959_);
lean_inc(v_derivedValMap_958_);
lean_inc(v_unconditionalBorrows_957_);
lean_inc(v_resetTargets_956_);
lean_dec(v_ctx_954_);
v___x_963_ = lean_box(0);
v_isShared_964_ = v_isSharedCheck_969_;
goto v_resetjp_962_;
}
v_resetjp_962_:
{
lean_object* v___x_965_; lean_object* v___x_967_; 
v___x_965_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_965_, 0, v_fvarId_955_);
lean_ctor_set(v___x_965_, 1, v_unconditionalBorrows_957_);
if (v_isShared_964_ == 0)
{
lean_ctor_set(v___x_963_, 1, v___x_965_);
v___x_967_ = v___x_963_;
goto v_reusejp_966_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v_resetTargets_956_);
lean_ctor_set(v_reuseFailAlloc_968_, 1, v___x_965_);
lean_ctor_set(v_reuseFailAlloc_968_, 2, v_derivedValMap_958_);
lean_ctor_set(v_reuseFailAlloc_968_, 3, v_varMap_959_);
lean_ctor_set(v_reuseFailAlloc_968_, 4, v_jpLiveVarMap_960_);
lean_ctor_set(v_reuseFailAlloc_968_, 5, v_idx_961_);
v___x_967_ = v_reuseFailAlloc_968_;
goto v_reusejp_966_;
}
v_reusejp_966_:
{
return v___x_967_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(lean_object* v_t_970_, lean_object* v_k_971_){
_start:
{
if (!lean_is_scalar(v_t_970_))
{
lean_object* v_k_972_; lean_object* v_v_973_; lean_object* v_l_974_; lean_object* v_r_975_; uint8_t v___x_976_; 
v_k_972_ = lean_ctor_get(v_t_970_, 1);
v_v_973_ = lean_ctor_get(v_t_970_, 2);
v_l_974_ = lean_ctor_get(v_t_970_, 3);
v_r_975_ = lean_ctor_get(v_t_970_, 4);
v___x_976_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_971_, v_k_972_);
switch(v___x_976_)
{
case 0:
{
v_t_970_ = v_l_974_;
goto _start;
}
case 1:
{
lean_object* v___x_978_; 
lean_inc(v_v_973_);
v___x_978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_978_, 0, v_v_973_);
return v___x_978_;
}
case 2:
{
v_t_970_ = v_r_975_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_980_; 
v___x_980_ = lean_box(0);
return v___x_980_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg___boxed(lean_object* v_t_981_, lean_object* v_k_982_){
_start:
{
lean_object* v_res_983_; 
v_res_983_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_t_981_, v_k_982_);
lean_dec(v_k_982_);
lean_dec(v_t_981_);
return v_res_983_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1(lean_object* v_ctx_984_, lean_object* v_as_985_, size_t v_i_986_, size_t v_stop_987_, lean_object* v_b_988_){
_start:
{
lean_object* v___y_990_; uint8_t v___x_994_; 
v___x_994_ = lean_usize_dec_eq(v_i_986_, v_stop_987_);
if (v___x_994_ == 0)
{
lean_object* v_varMap_995_; lean_object* v___x_996_; lean_object* v___x_997_; 
v_varMap_995_ = lean_ctor_get(v_ctx_984_, 3);
v___x_996_ = lean_array_uget_borrowed(v_as_985_, v_i_986_);
v___x_997_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_varMap_995_, v___x_996_);
if (!lean_is_scalar(v___x_997_))
{
lean_object* v_val_998_; uint8_t v_isPossibleRef_999_; 
v_val_998_ = lean_ctor_get(v___x_997_, 0);
lean_inc(v_val_998_);
lean_dec_ref_known(v___x_997_, 1);
v_isPossibleRef_999_ = lean_ctor_get_uint8(v_val_998_, sizeof(void*)*2);
lean_dec(v_val_998_);
if (v_isPossibleRef_999_ == 0)
{
v___y_990_ = v_b_988_;
goto v___jp_989_;
}
else
{
lean_object* v___x_1000_; 
lean_inc(v___x_996_);
v___x_1000_ = lean_array_push(v_b_988_, v___x_996_);
v___y_990_ = v___x_1000_;
goto v___jp_989_;
}
}
else
{
v___y_990_ = v_b_988_;
goto v___jp_989_;
}
}
else
{
return v_b_988_;
}
v___jp_989_:
{
size_t v___x_991_; size_t v___x_992_; 
v___x_991_ = ((size_t)1ULL);
v___x_992_ = lean_usize_add(v_i_986_, v___x_991_);
v_i_986_ = v___x_992_;
v_b_988_ = v___y_990_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1___boxed(lean_object* v_ctx_1001_, lean_object* v_as_1002_, lean_object* v_i_1003_, lean_object* v_stop_1004_, lean_object* v_b_1005_){
_start:
{
size_t v_i_boxed_1006_; size_t v_stop_boxed_1007_; lean_object* v_res_1008_; 
v_i_boxed_1006_ = lean_unbox_usize(v_i_1003_);
lean_dec(v_i_1003_);
v_stop_boxed_1007_ = lean_unbox_usize(v_stop_1004_);
lean_dec(v_stop_1004_);
v_res_1008_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1(v_ctx_1001_, v_as_1002_, v_i_boxed_1006_, v_stop_boxed_1007_, v_b_1005_);
lean_dec_ref(v_as_1002_);
lean_dec_ref(v_ctx_1001_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(lean_object* v_ctx_1011_, lean_object* v_parents_1012_, lean_object* v_decl_1013_){
_start:
{
lean_object* v_fvarId_1014_; lean_object* v_type_1015_; uint8_t v___x_1016_; 
v_fvarId_1014_ = lean_ctor_get(v_decl_1013_, 0);
lean_inc(v_fvarId_1014_);
v_type_1015_ = lean_ctor_get(v_decl_1013_, 2);
lean_inc_ref(v_type_1015_);
lean_dec_ref(v_decl_1013_);
v___x_1016_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1015_);
lean_dec_ref(v_type_1015_);
if (v___x_1016_ == 0)
{
lean_dec(v_fvarId_1014_);
return v_ctx_1011_;
}
else
{
lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; uint8_t v___x_1020_; 
v___x_1017_ = lean_unsigned_to_nat(0u);
v___x_1018_ = lean_array_get_size(v_parents_1012_);
v___x_1019_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1020_ = lean_nat_dec_lt(v___x_1017_, v___x_1018_);
if (v___x_1020_ == 0)
{
lean_object* v___x_1021_; 
v___x_1021_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_1011_, v___x_1019_, v_fvarId_1014_);
return v___x_1021_;
}
else
{
size_t v___x_1022_; size_t v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; 
v___x_1022_ = ((size_t)0ULL);
v___x_1023_ = lean_usize_of_nat(v___x_1018_);
v___x_1024_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1(v_ctx_1011_, v_parents_1012_, v___x_1022_, v___x_1023_, v___x_1019_);
v___x_1025_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_1011_, v___x_1024_, v_fvarId_1014_);
return v___x_1025_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___boxed(lean_object* v_ctx_1026_, lean_object* v_parents_1027_, lean_object* v_decl_1028_){
_start:
{
lean_object* v_res_1029_; 
v_res_1029_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1026_, v_parents_1027_, v_decl_1028_);
lean_dec_ref(v_parents_1027_);
return v_res_1029_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0(lean_object* v_00_u03b4_1030_, lean_object* v_t_1031_, lean_object* v_k_1032_){
_start:
{
lean_object* v___x_1033_; 
v___x_1033_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_t_1031_, v_k_1032_);
return v___x_1033_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___boxed(lean_object* v_00_u03b4_1034_, lean_object* v_t_1035_, lean_object* v_k_1036_){
_start:
{
lean_object* v_res_1037_; 
v_res_1037_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0(v_00_u03b4_1034_, v_t_1035_, v_k_1036_);
lean_dec(v_k_1036_);
lean_dec(v_t_1035_);
return v_res_1037_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(lean_object* v_as_1038_, size_t v_i_1039_, size_t v_stop_1040_, lean_object* v_b_1041_){
_start:
{
lean_object* v___y_1043_; uint8_t v___x_1047_; 
v___x_1047_ = lean_usize_dec_eq(v_i_1039_, v_stop_1040_);
if (v___x_1047_ == 0)
{
lean_object* v___x_1048_; 
v___x_1048_ = lean_array_uget_borrowed(v_as_1038_, v_i_1039_);
if (!lean_is_scalar(v___x_1048_))
{
lean_object* v_fvarId_1049_; lean_object* v___x_1050_; 
v_fvarId_1049_ = lean_ctor_get(v___x_1048_, 0);
lean_inc(v_fvarId_1049_);
v___x_1050_ = lean_array_push(v_b_1041_, v_fvarId_1049_);
v___y_1043_ = v___x_1050_;
goto v___jp_1042_;
}
else
{
v___y_1043_ = v_b_1041_;
goto v___jp_1042_;
}
}
else
{
return v_b_1041_;
}
v___jp_1042_:
{
size_t v___x_1044_; size_t v___x_1045_; 
v___x_1044_ = ((size_t)1ULL);
v___x_1045_ = lean_usize_add(v_i_1039_, v___x_1044_);
v_i_1039_ = v___x_1045_;
v_b_1041_ = v___y_1043_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0___boxed(lean_object* v_as_1051_, lean_object* v_i_1052_, lean_object* v_stop_1053_, lean_object* v_b_1054_){
_start:
{
size_t v_i_boxed_1055_; size_t v_stop_boxed_1056_; lean_object* v_res_1057_; 
v_i_boxed_1055_ = lean_unbox_usize(v_i_1052_);
lean_dec(v_i_1052_);
v_stop_boxed_1056_ = lean_unbox_usize(v_stop_1053_);
lean_dec(v_stop_1053_);
v_res_1057_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(v_as_1051_, v_i_boxed_1055_, v_stop_boxed_1056_, v_b_1054_);
lean_dec_ref(v_as_1051_);
return v_res_1057_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0(lean_object* v_as_1058_, lean_object* v_start_1059_, lean_object* v_stop_1060_){
_start:
{
lean_object* v___x_1061_; uint8_t v___x_1062_; 
v___x_1061_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1062_ = lean_nat_dec_lt(v_start_1059_, v_stop_1060_);
if (v___x_1062_ == 0)
{
return v___x_1061_;
}
else
{
lean_object* v___x_1063_; uint8_t v___x_1064_; 
v___x_1063_ = lean_array_get_size(v_as_1058_);
v___x_1064_ = lean_nat_dec_le(v_stop_1060_, v___x_1063_);
if (v___x_1064_ == 0)
{
uint8_t v___x_1065_; 
v___x_1065_ = lean_nat_dec_lt(v_start_1059_, v___x_1063_);
if (v___x_1065_ == 0)
{
return v___x_1061_;
}
else
{
size_t v___x_1066_; size_t v___x_1067_; lean_object* v___x_1068_; 
v___x_1066_ = lean_usize_of_nat(v_start_1059_);
v___x_1067_ = lean_usize_of_nat(v___x_1063_);
v___x_1068_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(v_as_1058_, v___x_1066_, v___x_1067_, v___x_1061_);
return v___x_1068_;
}
}
else
{
size_t v___x_1069_; size_t v___x_1070_; lean_object* v___x_1071_; 
v___x_1069_ = lean_usize_of_nat(v_start_1059_);
v___x_1070_ = lean_usize_of_nat(v_stop_1060_);
v___x_1071_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(v_as_1058_, v___x_1069_, v___x_1070_, v___x_1061_);
return v___x_1071_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0___boxed(lean_object* v_as_1072_, lean_object* v_start_1073_, lean_object* v_stop_1074_){
_start:
{
lean_object* v_res_1075_; 
v_res_1075_ = l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0(v_as_1072_, v_start_1073_, v_stop_1074_);
lean_dec(v_stop_1074_);
lean_dec(v_start_1073_);
lean_dec_ref(v_as_1072_);
return v_res_1075_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(lean_object* v_ctx_1080_, lean_object* v_decl_1081_){
_start:
{
lean_object* v_args_1083_; lean_object* v_fvarId_1094_; lean_object* v_value_1095_; 
v_fvarId_1094_ = lean_ctor_get(v_decl_1081_, 0);
v_value_1095_ = lean_ctor_get(v_decl_1081_, 3);
switch(lean_obj_tag(v_value_1095_))
{
case 6:
{
lean_object* v_var_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; 
v_var_1100_ = lean_ctor_get(v_value_1095_, 1);
v___x_1101_ = lean_unsigned_to_nat(1u);
v___x_1102_ = lean_mk_empty_array_with_capacity(v___x_1101_);
lean_inc(v_var_1100_);
v___x_1103_ = lean_array_push(v___x_1102_, v_var_1100_);
v___x_1104_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1080_, v___x_1103_, v_decl_1081_);
lean_dec_ref(v___x_1103_);
return v___x_1104_;
}
case 9:
{
lean_object* v_fn_1105_; 
v_fn_1105_ = lean_ctor_get(v_value_1095_, 0);
if (lean_obj_tag(v_fn_1105_) == 1)
{
lean_object* v_pre_1106_; 
v_pre_1106_ = lean_ctor_get(v_fn_1105_, 0);
if (lean_obj_tag(v_pre_1106_) == 1)
{
lean_object* v_pre_1107_; 
v_pre_1107_ = lean_ctor_get(v_pre_1106_, 0);
if (lean_obj_tag(v_pre_1107_) == 0)
{
lean_object* v_args_1108_; lean_object* v_str_1109_; lean_object* v_str_1110_; lean_object* v___x_1111_; uint8_t v___x_1112_; 
v_args_1108_ = lean_ctor_get(v_value_1095_, 1);
v_str_1109_ = lean_ctor_get(v_fn_1105_, 1);
v_str_1110_ = lean_ctor_get(v_pre_1106_, 1);
v___x_1111_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__0));
v___x_1112_ = lean_string_dec_eq(v_str_1110_, v___x_1111_);
if (v___x_1112_ == 0)
{
lean_object* v___x_1113_; lean_object* v___x_1114_; uint8_t v___x_1115_; 
v___x_1113_ = lean_array_get_size(v_args_1108_);
v___x_1114_ = lean_unsigned_to_nat(0u);
v___x_1115_ = lean_nat_dec_eq(v___x_1113_, v___x_1114_);
if (v___x_1115_ == 0)
{
goto v___jp_1091_;
}
else
{
lean_inc(v_fvarId_1094_);
goto v___jp_1096_;
}
}
else
{
lean_object* v___x_1116_; uint8_t v___x_1117_; 
v___x_1116_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__1));
v___x_1117_ = lean_string_dec_eq(v_str_1109_, v___x_1116_);
if (v___x_1117_ == 0)
{
lean_object* v___x_1118_; uint8_t v___x_1119_; 
v___x_1118_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__2));
v___x_1119_ = lean_string_dec_eq(v_str_1109_, v___x_1118_);
if (v___x_1119_ == 0)
{
lean_object* v___x_1120_; uint8_t v___x_1121_; 
v___x_1120_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__3));
v___x_1121_ = lean_string_dec_eq(v_str_1109_, v___x_1120_);
if (v___x_1121_ == 0)
{
lean_object* v___x_1122_; lean_object* v___x_1123_; uint8_t v___x_1124_; 
v___x_1122_ = lean_array_get_size(v_args_1108_);
v___x_1123_ = lean_unsigned_to_nat(0u);
v___x_1124_ = lean_nat_dec_eq(v___x_1122_, v___x_1123_);
if (v___x_1124_ == 0)
{
goto v___jp_1091_;
}
else
{
lean_inc(v_fvarId_1094_);
goto v___jp_1096_;
}
}
else
{
lean_inc_ref(v_args_1108_);
v_args_1083_ = v_args_1108_;
goto v___jp_1082_;
}
}
else
{
lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v_parents_1135_; lean_object* v___x_1136_; 
v___x_1125_ = lean_box(0);
v___x_1126_ = lean_unsigned_to_nat(1u);
v___x_1127_ = lean_array_get_borrowed(v___x_1125_, v_args_1108_, v___x_1126_);
v___x_1128_ = lean_unsigned_to_nat(2u);
v___x_1129_ = lean_array_get_borrowed(v___x_1125_, v_args_1108_, v___x_1128_);
v___x_1130_ = lean_mk_empty_array_with_capacity(v___x_1128_);
lean_inc(v___x_1127_);
v___x_1131_ = lean_array_push(v___x_1130_, v___x_1127_);
lean_inc(v___x_1129_);
v___x_1132_ = lean_array_push(v___x_1131_, v___x_1129_);
v___x_1133_ = lean_unsigned_to_nat(0u);
v___x_1134_ = lean_array_get_size(v___x_1132_);
v_parents_1135_ = l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0(v___x_1132_, v___x_1133_, v___x_1134_);
lean_dec_ref(v___x_1132_);
v___x_1136_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1080_, v_parents_1135_, v_decl_1081_);
lean_dec_ref(v_parents_1135_);
return v___x_1136_;
}
}
else
{
lean_inc_ref(v_args_1108_);
v_args_1083_ = v_args_1108_;
goto v___jp_1082_;
}
}
}
else
{
lean_object* v_args_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; uint8_t v___x_1140_; 
v_args_1137_ = lean_ctor_get(v_value_1095_, 1);
v___x_1138_ = lean_array_get_size(v_args_1137_);
v___x_1139_ = lean_unsigned_to_nat(0u);
v___x_1140_ = lean_nat_dec_eq(v___x_1138_, v___x_1139_);
if (v___x_1140_ == 0)
{
goto v___jp_1091_;
}
else
{
lean_inc(v_fvarId_1094_);
goto v___jp_1096_;
}
}
}
else
{
lean_object* v_args_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; uint8_t v___x_1144_; 
v_args_1141_ = lean_ctor_get(v_value_1095_, 1);
v___x_1142_ = lean_array_get_size(v_args_1141_);
v___x_1143_ = lean_unsigned_to_nat(0u);
v___x_1144_ = lean_nat_dec_eq(v___x_1142_, v___x_1143_);
if (v___x_1144_ == 0)
{
goto v___jp_1091_;
}
else
{
lean_inc(v_fvarId_1094_);
goto v___jp_1096_;
}
}
}
else
{
lean_object* v_args_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; uint8_t v___x_1148_; 
v_args_1145_ = lean_ctor_get(v_value_1095_, 1);
v___x_1146_ = lean_array_get_size(v_args_1145_);
v___x_1147_ = lean_unsigned_to_nat(0u);
v___x_1148_ = lean_nat_dec_eq(v___x_1146_, v___x_1147_);
if (v___x_1148_ == 0)
{
goto v___jp_1091_;
}
else
{
lean_inc(v_fvarId_1094_);
goto v___jp_1096_;
}
}
}
case 5:
{
lean_object* v___x_1149_; lean_object* v___x_1150_; 
v___x_1149_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1150_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1080_, v___x_1149_, v_decl_1081_);
return v___x_1150_;
}
case 12:
{
lean_object* v___x_1151_; lean_object* v___x_1152_; 
v___x_1151_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1152_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1080_, v___x_1151_, v_decl_1081_);
return v___x_1152_;
}
default: 
{
lean_dec_ref(v_decl_1081_);
return v_ctx_1080_;
}
}
v___jp_1082_:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; 
v___x_1084_ = lean_box(0);
v___x_1085_ = lean_unsigned_to_nat(1u);
v___x_1086_ = lean_array_get(v___x_1084_, v_args_1083_, v___x_1085_);
lean_dec_ref(v_args_1083_);
if (lean_obj_tag(v___x_1086_) == 1)
{
lean_object* v_fvarId_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; 
v_fvarId_1087_ = lean_ctor_get(v___x_1086_, 0);
lean_inc(v_fvarId_1087_);
lean_dec_ref_known(v___x_1086_, 1);
v___x_1088_ = lean_mk_empty_array_with_capacity(v___x_1085_);
v___x_1089_ = lean_array_push(v___x_1088_, v_fvarId_1087_);
v___x_1090_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1080_, v___x_1089_, v_decl_1081_);
lean_dec_ref(v___x_1089_);
return v___x_1090_;
}
else
{
lean_dec(v___x_1086_);
lean_dec_ref(v_decl_1081_);
return v_ctx_1080_;
}
}
v___jp_1091_:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; 
v___x_1092_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1093_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1080_, v___x_1092_, v_decl_1081_);
return v___x_1093_;
}
v___jp_1096_:
{
lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; 
v___x_1097_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1098_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1080_, v___x_1097_, v_decl_1081_);
v___x_1099_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(v___x_1098_, v_fvarId_1094_);
return v___x_1099_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___lam__0(lean_object* v_x1_1153_, lean_object* v_x2_1154_){
_start:
{
lean_object* v_resetTargets_1155_; lean_object* v_unconditionalBorrows_1156_; lean_object* v_derivedValMap_1157_; lean_object* v_varMap_1158_; lean_object* v_jpLiveVarMap_1159_; lean_object* v_idx_1160_; lean_object* v___x_1162_; uint8_t v_isShared_1163_; uint8_t v_isSharedCheck_1181_; 
v_resetTargets_1155_ = lean_ctor_get(v_x1_1153_, 0);
v_unconditionalBorrows_1156_ = lean_ctor_get(v_x1_1153_, 1);
v_derivedValMap_1157_ = lean_ctor_get(v_x1_1153_, 2);
v_varMap_1158_ = lean_ctor_get(v_x1_1153_, 3);
v_jpLiveVarMap_1159_ = lean_ctor_get(v_x1_1153_, 4);
v_idx_1160_ = lean_ctor_get(v_x1_1153_, 5);
v_isSharedCheck_1181_ = !lean_is_exclusive(v_x1_1153_);
if (v_isSharedCheck_1181_ == 0)
{
v___x_1162_ = v_x1_1153_;
v_isShared_1163_ = v_isSharedCheck_1181_;
goto v_resetjp_1161_;
}
else
{
lean_inc(v_idx_1160_);
lean_inc(v_jpLiveVarMap_1159_);
lean_inc(v_varMap_1158_);
lean_inc(v_derivedValMap_1157_);
lean_inc(v_unconditionalBorrows_1156_);
lean_inc(v_resetTargets_1155_);
lean_dec(v_x1_1153_);
v___x_1162_ = lean_box(0);
v_isShared_1163_ = v_isSharedCheck_1181_;
goto v_resetjp_1161_;
}
v_resetjp_1161_:
{
lean_object* v_fvarId_1164_; lean_object* v_type_1165_; uint8_t v_borrow_1166_; uint8_t v___x_1167_; uint8_t v___x_1168_; uint8_t v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v_varMap_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v_ctx_1176_; 
v_fvarId_1164_ = lean_ctor_get(v_x2_1154_, 0);
lean_inc_n(v_fvarId_1164_, 2);
v_type_1165_ = lean_ctor_get(v_x2_1154_, 2);
lean_inc_ref(v_type_1165_);
v_borrow_1166_ = lean_ctor_get_uint8(v_x2_1154_, sizeof(void*)*3);
lean_dec_ref(v_x2_1154_);
v___x_1167_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1165_);
v___x_1168_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_1165_);
lean_dec_ref(v_type_1165_);
v___x_1169_ = 0;
v___x_1170_ = lean_box(0);
lean_inc(v_idx_1160_);
v___x_1171_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_1171_, 0, v_idx_1160_);
lean_ctor_set(v___x_1171_, 1, v___x_1170_);
lean_ctor_set_uint8(v___x_1171_, sizeof(void*)*2, v___x_1167_);
lean_ctor_set_uint8(v___x_1171_, sizeof(void*)*2 + 1, v___x_1168_);
lean_ctor_set_uint8(v___x_1171_, sizeof(void*)*2 + 2, v___x_1169_);
v_varMap_1172_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1164_, v___x_1171_, v_varMap_1158_);
v___x_1173_ = lean_unsigned_to_nat(1u);
v___x_1174_ = lean_nat_add(v_idx_1160_, v___x_1173_);
lean_dec(v_idx_1160_);
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 5, v___x_1174_);
lean_ctor_set(v___x_1162_, 3, v_varMap_1172_);
v_ctx_1176_ = v___x_1162_;
goto v_reusejp_1175_;
}
else
{
lean_object* v_reuseFailAlloc_1180_; 
v_reuseFailAlloc_1180_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1180_, 0, v_resetTargets_1155_);
lean_ctor_set(v_reuseFailAlloc_1180_, 1, v_unconditionalBorrows_1156_);
lean_ctor_set(v_reuseFailAlloc_1180_, 2, v_derivedValMap_1157_);
lean_ctor_set(v_reuseFailAlloc_1180_, 3, v_varMap_1172_);
lean_ctor_set(v_reuseFailAlloc_1180_, 4, v_jpLiveVarMap_1159_);
lean_ctor_set(v_reuseFailAlloc_1180_, 5, v___x_1174_);
v_ctx_1176_ = v_reuseFailAlloc_1180_;
goto v_reusejp_1175_;
}
v_reusejp_1175_:
{
lean_object* v___x_1177_; lean_object* v_ctx_1178_; 
v___x_1177_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
lean_inc(v_fvarId_1164_);
v_ctx_1178_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_1176_, v___x_1177_, v_fvarId_1164_);
if (v_borrow_1166_ == 0)
{
lean_dec(v_fvarId_1164_);
return v_ctx_1178_;
}
else
{
if (v___x_1167_ == 0)
{
lean_dec(v_fvarId_1164_);
return v_ctx_1178_;
}
else
{
lean_object* v___x_1179_; 
v___x_1179_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(v_ctx_1178_, v_fvarId_1164_);
return v___x_1179_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg(lean_object* v_ps_1183_, lean_object* v_x_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_){
_start:
{
lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; uint8_t v___x_1195_; 
v___x_1192_ = lean_unsigned_to_nat(0u);
v___x_1193_ = lean_array_get_size(v_ps_1183_);
v___x_1194_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v___x_1195_ = lean_nat_dec_lt(v___x_1192_, v___x_1193_);
if (v___x_1195_ == 0)
{
lean_object* v___x_1196_; 
lean_dec_ref(v_ps_1183_);
lean_inc(v_a_1190_);
lean_inc_ref(v_a_1189_);
lean_inc(v_a_1188_);
lean_inc_ref(v_a_1187_);
lean_inc(v_a_1186_);
lean_inc_ref(v_a_1185_);
v___x_1196_ = lean_apply_7(v_x_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, lean_box(0));
return v___x_1196_;
}
else
{
lean_object* v___f_1197_; size_t v___x_1198_; size_t v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; 
v___f_1197_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___closed__0));
v___x_1198_ = ((size_t)0ULL);
v___x_1199_ = lean_usize_of_nat(v___x_1193_);
lean_inc_ref(v_a_1185_);
v___x_1200_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1194_, v___f_1197_, v_ps_1183_, v___x_1198_, v___x_1199_, v_a_1185_);
lean_inc(v_a_1190_);
lean_inc_ref(v_a_1189_);
lean_inc(v_a_1188_);
lean_inc_ref(v_a_1187_);
lean_inc(v_a_1186_);
v___x_1201_ = lean_apply_7(v_x_1184_, v___x_1200_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, lean_box(0));
return v___x_1201_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___boxed(lean_object* v_ps_1202_, lean_object* v_x_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_, lean_object* v_a_1206_, lean_object* v_a_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_){
_start:
{
lean_object* v_res_1211_; 
v_res_1211_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg(v_ps_1202_, v_x_1203_, v_a_1204_, v_a_1205_, v_a_1206_, v_a_1207_, v_a_1208_, v_a_1209_);
lean_dec(v_a_1209_);
lean_dec_ref(v_a_1208_);
lean_dec(v_a_1207_);
lean_dec_ref(v_a_1206_);
lean_dec(v_a_1205_);
lean_dec_ref(v_a_1204_);
return v_res_1211_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams(lean_object* v_00_u03b1_1212_, lean_object* v_ps_1213_, lean_object* v_x_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_, lean_object* v_a_1219_, lean_object* v_a_1220_){
_start:
{
lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; uint8_t v___x_1225_; 
v___x_1222_ = lean_unsigned_to_nat(0u);
v___x_1223_ = lean_array_get_size(v_ps_1213_);
v___x_1224_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v___x_1225_ = lean_nat_dec_lt(v___x_1222_, v___x_1223_);
if (v___x_1225_ == 0)
{
lean_object* v___x_1226_; 
lean_dec_ref(v_ps_1213_);
lean_inc(v_a_1220_);
lean_inc_ref(v_a_1219_);
lean_inc(v_a_1218_);
lean_inc_ref(v_a_1217_);
lean_inc(v_a_1216_);
lean_inc_ref(v_a_1215_);
v___x_1226_ = lean_apply_7(v_x_1214_, v_a_1215_, v_a_1216_, v_a_1217_, v_a_1218_, v_a_1219_, v_a_1220_, lean_box(0));
return v___x_1226_;
}
else
{
lean_object* v___f_1227_; size_t v___x_1228_; size_t v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; 
v___f_1227_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___closed__0));
v___x_1228_ = ((size_t)0ULL);
v___x_1229_ = lean_usize_of_nat(v___x_1223_);
lean_inc_ref(v_a_1215_);
v___x_1230_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1224_, v___f_1227_, v_ps_1213_, v___x_1228_, v___x_1229_, v_a_1215_);
lean_inc(v_a_1220_);
lean_inc_ref(v_a_1219_);
lean_inc(v_a_1218_);
lean_inc_ref(v_a_1217_);
lean_inc(v_a_1216_);
v___x_1231_ = lean_apply_7(v_x_1214_, v___x_1230_, v_a_1216_, v_a_1217_, v_a_1218_, v_a_1219_, v_a_1220_, lean_box(0));
return v___x_1231_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___boxed(lean_object* v_00_u03b1_1232_, lean_object* v_ps_1233_, lean_object* v_x_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_){
_start:
{
lean_object* v_res_1242_; 
v_res_1242_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams(v_00_u03b1_1232_, v_ps_1233_, v_x_1234_, v_a_1235_, v_a_1236_, v_a_1237_, v_a_1238_, v_a_1239_, v_a_1240_);
lean_dec(v_a_1240_);
lean_dec_ref(v_a_1239_);
lean_dec(v_a_1238_);
lean_dec_ref(v_a_1237_);
lean_dec(v_a_1236_);
lean_dec_ref(v_a_1235_);
return v_res_1242_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg(lean_object* v_decl_1243_, lean_object* v_x_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_){
_start:
{
lean_object* v_fvarId_1252_; lean_object* v_type_1253_; lean_object* v_value_1254_; lean_object* v___y_1256_; 
v_fvarId_1252_ = lean_ctor_get(v_decl_1243_, 0);
v_type_1253_ = lean_ctor_get(v_decl_1243_, 2);
v_value_1254_ = lean_ctor_get(v_decl_1243_, 3);
if (lean_obj_tag(v_value_1254_) == 5)
{
lean_object* v_i_1273_; lean_object* v___x_1274_; 
v_i_1273_ = lean_ctor_get(v_value_1254_, 0);
lean_inc_ref(v_i_1273_);
v___x_1274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1274_, 0, v_i_1273_);
v___y_1256_ = v___x_1274_;
goto v___jp_1255_;
}
else
{
lean_object* v___x_1275_; 
v___x_1275_ = lean_box(0);
v___y_1256_ = v___x_1275_;
goto v___jp_1255_;
}
v___jp_1255_:
{
lean_object* v_resetTargets_1257_; lean_object* v_unconditionalBorrows_1258_; lean_object* v_derivedValMap_1259_; lean_object* v_varMap_1260_; lean_object* v_jpLiveVarMap_1261_; lean_object* v_idx_1262_; uint8_t v___x_1263_; uint8_t v___x_1264_; uint8_t v___x_1265_; lean_object* v_varInfo_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v_ctx_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; 
v_resetTargets_1257_ = lean_ctor_get(v_a_1245_, 0);
v_unconditionalBorrows_1258_ = lean_ctor_get(v_a_1245_, 1);
v_derivedValMap_1259_ = lean_ctor_get(v_a_1245_, 2);
v_varMap_1260_ = lean_ctor_get(v_a_1245_, 3);
v_jpLiveVarMap_1261_ = lean_ctor_get(v_a_1245_, 4);
v_idx_1262_ = lean_ctor_get(v_a_1245_, 5);
v___x_1263_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1253_);
v___x_1264_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_1253_);
v___x_1265_ = l_Lean_Compiler_LCNF_LetValue_isPersistent(v_value_1254_);
lean_inc(v_idx_1262_);
v_varInfo_1266_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_varInfo_1266_, 0, v_idx_1262_);
lean_ctor_set(v_varInfo_1266_, 1, v___y_1256_);
lean_ctor_set_uint8(v_varInfo_1266_, sizeof(void*)*2, v___x_1263_);
lean_ctor_set_uint8(v_varInfo_1266_, sizeof(void*)*2 + 1, v___x_1264_);
lean_ctor_set_uint8(v_varInfo_1266_, sizeof(void*)*2 + 2, v___x_1265_);
lean_inc(v_varMap_1260_);
lean_inc(v_fvarId_1252_);
v___x_1267_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1252_, v_varInfo_1266_, v_varMap_1260_);
v___x_1268_ = lean_unsigned_to_nat(1u);
v___x_1269_ = lean_nat_add(v_idx_1262_, v___x_1268_);
lean_inc(v_jpLiveVarMap_1261_);
lean_inc(v_derivedValMap_1259_);
lean_inc(v_unconditionalBorrows_1258_);
lean_inc_ref(v_resetTargets_1257_);
v_ctx_1270_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_ctx_1270_, 0, v_resetTargets_1257_);
lean_ctor_set(v_ctx_1270_, 1, v_unconditionalBorrows_1258_);
lean_ctor_set(v_ctx_1270_, 2, v_derivedValMap_1259_);
lean_ctor_set(v_ctx_1270_, 3, v___x_1267_);
lean_ctor_set(v_ctx_1270_, 4, v_jpLiveVarMap_1261_);
lean_ctor_set(v_ctx_1270_, 5, v___x_1269_);
v___x_1271_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(v_ctx_1270_, v_decl_1243_);
lean_inc(v_a_1250_);
lean_inc_ref(v_a_1249_);
lean_inc(v_a_1248_);
lean_inc_ref(v_a_1247_);
lean_inc(v_a_1246_);
v___x_1272_ = lean_apply_7(v_x_1244_, v___x_1271_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_, v_a_1250_, lean_box(0));
return v___x_1272_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg___boxed(lean_object* v_decl_1276_, lean_object* v_x_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_){
_start:
{
lean_object* v_res_1285_; 
v_res_1285_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg(v_decl_1276_, v_x_1277_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_, v_a_1283_);
lean_dec(v_a_1283_);
lean_dec_ref(v_a_1282_);
lean_dec(v_a_1281_);
lean_dec_ref(v_a_1280_);
lean_dec(v_a_1279_);
lean_dec_ref(v_a_1278_);
return v_res_1285_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl(lean_object* v_00_u03b1_1286_, lean_object* v_decl_1287_, lean_object* v_x_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_){
_start:
{
lean_object* v_fvarId_1296_; lean_object* v_type_1297_; lean_object* v_value_1298_; lean_object* v___y_1300_; 
v_fvarId_1296_ = lean_ctor_get(v_decl_1287_, 0);
v_type_1297_ = lean_ctor_get(v_decl_1287_, 2);
v_value_1298_ = lean_ctor_get(v_decl_1287_, 3);
if (lean_obj_tag(v_value_1298_) == 5)
{
lean_object* v_i_1317_; lean_object* v___x_1318_; 
v_i_1317_ = lean_ctor_get(v_value_1298_, 0);
lean_inc_ref(v_i_1317_);
v___x_1318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1318_, 0, v_i_1317_);
v___y_1300_ = v___x_1318_;
goto v___jp_1299_;
}
else
{
lean_object* v___x_1319_; 
v___x_1319_ = lean_box(0);
v___y_1300_ = v___x_1319_;
goto v___jp_1299_;
}
v___jp_1299_:
{
lean_object* v_resetTargets_1301_; lean_object* v_unconditionalBorrows_1302_; lean_object* v_derivedValMap_1303_; lean_object* v_varMap_1304_; lean_object* v_jpLiveVarMap_1305_; lean_object* v_idx_1306_; uint8_t v___x_1307_; uint8_t v___x_1308_; uint8_t v___x_1309_; lean_object* v_varInfo_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v_ctx_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; 
v_resetTargets_1301_ = lean_ctor_get(v_a_1289_, 0);
v_unconditionalBorrows_1302_ = lean_ctor_get(v_a_1289_, 1);
v_derivedValMap_1303_ = lean_ctor_get(v_a_1289_, 2);
v_varMap_1304_ = lean_ctor_get(v_a_1289_, 3);
v_jpLiveVarMap_1305_ = lean_ctor_get(v_a_1289_, 4);
v_idx_1306_ = lean_ctor_get(v_a_1289_, 5);
v___x_1307_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1297_);
v___x_1308_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_1297_);
v___x_1309_ = l_Lean_Compiler_LCNF_LetValue_isPersistent(v_value_1298_);
lean_inc(v_idx_1306_);
v_varInfo_1310_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_varInfo_1310_, 0, v_idx_1306_);
lean_ctor_set(v_varInfo_1310_, 1, v___y_1300_);
lean_ctor_set_uint8(v_varInfo_1310_, sizeof(void*)*2, v___x_1307_);
lean_ctor_set_uint8(v_varInfo_1310_, sizeof(void*)*2 + 1, v___x_1308_);
lean_ctor_set_uint8(v_varInfo_1310_, sizeof(void*)*2 + 2, v___x_1309_);
lean_inc(v_varMap_1304_);
lean_inc(v_fvarId_1296_);
v___x_1311_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1296_, v_varInfo_1310_, v_varMap_1304_);
v___x_1312_ = lean_unsigned_to_nat(1u);
v___x_1313_ = lean_nat_add(v_idx_1306_, v___x_1312_);
lean_inc(v_jpLiveVarMap_1305_);
lean_inc(v_derivedValMap_1303_);
lean_inc(v_unconditionalBorrows_1302_);
lean_inc_ref(v_resetTargets_1301_);
v_ctx_1314_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_ctx_1314_, 0, v_resetTargets_1301_);
lean_ctor_set(v_ctx_1314_, 1, v_unconditionalBorrows_1302_);
lean_ctor_set(v_ctx_1314_, 2, v_derivedValMap_1303_);
lean_ctor_set(v_ctx_1314_, 3, v___x_1311_);
lean_ctor_set(v_ctx_1314_, 4, v_jpLiveVarMap_1305_);
lean_ctor_set(v_ctx_1314_, 5, v___x_1313_);
v___x_1315_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(v_ctx_1314_, v_decl_1287_);
lean_inc(v_a_1294_);
lean_inc_ref(v_a_1293_);
lean_inc(v_a_1292_);
lean_inc_ref(v_a_1291_);
lean_inc(v_a_1290_);
v___x_1316_ = lean_apply_7(v_x_1288_, v___x_1315_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_, lean_box(0));
return v___x_1316_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___boxed(lean_object* v_00_u03b1_1320_, lean_object* v_decl_1321_, lean_object* v_x_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_){
_start:
{
lean_object* v_res_1330_; 
v_res_1330_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl(v_00_u03b1_1320_, v_decl_1321_, v_x_1322_, v_a_1323_, v_a_1324_, v_a_1325_, v_a_1326_, v_a_1327_, v_a_1328_);
lean_dec(v_a_1328_);
lean_dec_ref(v_a_1327_);
lean_dec(v_a_1326_);
lean_dec_ref(v_a_1325_);
lean_dec(v_a_1324_);
lean_dec_ref(v_a_1323_);
return v_res_1330_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg(lean_object* v_discr_1331_, lean_object* v_c_1332_, lean_object* v_x_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_){
_start:
{
lean_object* v_resetTargets_1341_; lean_object* v_unconditionalBorrows_1342_; lean_object* v_derivedValMap_1343_; lean_object* v_varMap_1344_; lean_object* v_jpLiveVarMap_1345_; lean_object* v_idx_1346_; lean_object* v___y_1348_; lean_object* v___f_1353_; lean_object* v___x_1354_; 
v_resetTargets_1341_ = lean_ctor_get(v_a_1334_, 0);
v_unconditionalBorrows_1342_ = lean_ctor_get(v_a_1334_, 1);
v_derivedValMap_1343_ = lean_ctor_get(v_a_1334_, 2);
v_varMap_1344_ = lean_ctor_get(v_a_1334_, 3);
v_jpLiveVarMap_1345_ = lean_ctor_get(v_a_1334_, 4);
v_idx_1346_ = lean_ctor_get(v_a_1334_, 5);
v___f_1353_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
lean_inc(v_discr_1331_);
lean_inc(v_varMap_1344_);
v___x_1354_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_1353_, v_varMap_1344_, v_discr_1331_);
if (!lean_is_scalar(v___x_1354_))
{
lean_object* v_val_1355_; lean_object* v___x_1357_; uint8_t v_isShared_1358_; uint8_t v_isSharedCheck_1376_; 
v_val_1355_ = lean_ctor_get(v___x_1354_, 0);
v_isSharedCheck_1376_ = !lean_is_exclusive(v___x_1354_);
if (v_isSharedCheck_1376_ == 0)
{
v___x_1357_ = v___x_1354_;
v_isShared_1358_ = v_isSharedCheck_1376_;
goto v_resetjp_1356_;
}
else
{
lean_inc(v_val_1355_);
lean_dec(v___x_1354_);
v___x_1357_ = lean_box(0);
v_isShared_1358_ = v_isSharedCheck_1376_;
goto v_resetjp_1356_;
}
v_resetjp_1356_:
{
uint8_t v_persistent_1359_; lean_object* v___x_1361_; uint8_t v_isShared_1362_; uint8_t v_isSharedCheck_1373_; 
v_persistent_1359_ = lean_ctor_get_uint8(v_val_1355_, sizeof(void*)*2 + 2);
v_isSharedCheck_1373_ = !lean_is_exclusive(v_val_1355_);
if (v_isSharedCheck_1373_ == 0)
{
lean_object* v_unused_1374_; lean_object* v_unused_1375_; 
v_unused_1374_ = lean_ctor_get(v_val_1355_, 1);
lean_dec(v_unused_1374_);
v_unused_1375_ = lean_ctor_get(v_val_1355_, 0);
lean_dec(v_unused_1375_);
v___x_1361_ = v_val_1355_;
v_isShared_1362_ = v_isSharedCheck_1373_;
goto v_resetjp_1360_;
}
else
{
lean_dec(v_val_1355_);
v___x_1361_ = lean_box(0);
v_isShared_1362_ = v_isSharedCheck_1373_;
goto v_resetjp_1360_;
}
v_resetjp_1360_:
{
uint8_t v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1367_; 
v___x_1363_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_c_1332_);
v___x_1364_ = lean_unsigned_to_nat(1u);
v___x_1365_ = lean_nat_add(v_idx_1346_, v___x_1364_);
if (v_isShared_1358_ == 0)
{
lean_ctor_set(v___x_1357_, 0, v_c_1332_);
v___x_1367_ = v___x_1357_;
goto v_reusejp_1366_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v_c_1332_);
v___x_1367_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1366_;
}
v_reusejp_1366_:
{
lean_object* v___x_1369_; 
if (v_isShared_1362_ == 0)
{
lean_ctor_set(v___x_1361_, 1, v___x_1367_);
lean_ctor_set(v___x_1361_, 0, v___x_1365_);
v___x_1369_ = v___x_1361_;
goto v_reusejp_1368_;
}
else
{
lean_object* v_reuseFailAlloc_1371_; 
v_reuseFailAlloc_1371_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_1371_, 0, v___x_1365_);
lean_ctor_set(v_reuseFailAlloc_1371_, 1, v___x_1367_);
lean_ctor_set_uint8(v_reuseFailAlloc_1371_, sizeof(void*)*2 + 2, v_persistent_1359_);
v___x_1369_ = v_reuseFailAlloc_1371_;
goto v_reusejp_1368_;
}
v_reusejp_1368_:
{
lean_object* v___x_1370_; 
lean_ctor_set_uint8(v___x_1369_, sizeof(void*)*2, v___x_1363_);
lean_ctor_set_uint8(v___x_1369_, sizeof(void*)*2 + 1, v___x_1363_);
lean_inc(v_varMap_1344_);
v___x_1370_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_1331_, v___x_1369_, v_varMap_1344_);
v___y_1348_ = v___x_1370_;
goto v___jp_1347_;
}
}
}
}
}
else
{
lean_dec_ref(v_c_1332_);
lean_dec(v_discr_1331_);
lean_inc(v_varMap_1344_);
v___y_1348_ = v_varMap_1344_;
goto v___jp_1347_;
}
v___jp_1347_:
{
lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; 
v___x_1349_ = lean_unsigned_to_nat(1u);
v___x_1350_ = lean_nat_add(v_idx_1346_, v___x_1349_);
lean_inc(v_jpLiveVarMap_1345_);
lean_inc(v_derivedValMap_1343_);
lean_inc(v_unconditionalBorrows_1342_);
lean_inc_ref(v_resetTargets_1341_);
v___x_1351_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1351_, 0, v_resetTargets_1341_);
lean_ctor_set(v___x_1351_, 1, v_unconditionalBorrows_1342_);
lean_ctor_set(v___x_1351_, 2, v_derivedValMap_1343_);
lean_ctor_set(v___x_1351_, 3, v___y_1348_);
lean_ctor_set(v___x_1351_, 4, v_jpLiveVarMap_1345_);
lean_ctor_set(v___x_1351_, 5, v___x_1350_);
lean_inc(v_a_1339_);
lean_inc_ref(v_a_1338_);
lean_inc(v_a_1337_);
lean_inc_ref(v_a_1336_);
lean_inc(v_a_1335_);
v___x_1352_ = lean_apply_7(v_x_1333_, v___x_1351_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, lean_box(0));
return v___x_1352_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg___boxed(lean_object* v_discr_1377_, lean_object* v_c_1378_, lean_object* v_x_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_, lean_object* v_a_1385_, lean_object* v_a_1386_){
_start:
{
lean_object* v_res_1387_; 
v_res_1387_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg(v_discr_1377_, v_c_1378_, v_x_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v_a_1383_, v_a_1384_, v_a_1385_);
lean_dec(v_a_1385_);
lean_dec_ref(v_a_1384_);
lean_dec(v_a_1383_);
lean_dec_ref(v_a_1382_);
lean_dec(v_a_1381_);
lean_dec_ref(v_a_1380_);
return v_res_1387_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt(lean_object* v_00_u03b1_1388_, lean_object* v_discr_1389_, lean_object* v_c_1390_, lean_object* v_x_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_, lean_object* v_a_1397_){
_start:
{
lean_object* v_resetTargets_1399_; lean_object* v_unconditionalBorrows_1400_; lean_object* v_derivedValMap_1401_; lean_object* v_varMap_1402_; lean_object* v_jpLiveVarMap_1403_; lean_object* v_idx_1404_; lean_object* v___y_1406_; lean_object* v___f_1411_; lean_object* v___x_1412_; 
v_resetTargets_1399_ = lean_ctor_get(v_a_1392_, 0);
v_unconditionalBorrows_1400_ = lean_ctor_get(v_a_1392_, 1);
v_derivedValMap_1401_ = lean_ctor_get(v_a_1392_, 2);
v_varMap_1402_ = lean_ctor_get(v_a_1392_, 3);
v_jpLiveVarMap_1403_ = lean_ctor_get(v_a_1392_, 4);
v_idx_1404_ = lean_ctor_get(v_a_1392_, 5);
v___f_1411_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
lean_inc(v_discr_1389_);
lean_inc(v_varMap_1402_);
v___x_1412_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_1411_, v_varMap_1402_, v_discr_1389_);
if (!lean_is_scalar(v___x_1412_))
{
lean_object* v_val_1413_; lean_object* v___x_1415_; uint8_t v_isShared_1416_; uint8_t v_isSharedCheck_1434_; 
v_val_1413_ = lean_ctor_get(v___x_1412_, 0);
v_isSharedCheck_1434_ = !lean_is_exclusive(v___x_1412_);
if (v_isSharedCheck_1434_ == 0)
{
v___x_1415_ = v___x_1412_;
v_isShared_1416_ = v_isSharedCheck_1434_;
goto v_resetjp_1414_;
}
else
{
lean_inc(v_val_1413_);
lean_dec(v___x_1412_);
v___x_1415_ = lean_box(0);
v_isShared_1416_ = v_isSharedCheck_1434_;
goto v_resetjp_1414_;
}
v_resetjp_1414_:
{
uint8_t v_persistent_1417_; lean_object* v___x_1419_; uint8_t v_isShared_1420_; uint8_t v_isSharedCheck_1431_; 
v_persistent_1417_ = lean_ctor_get_uint8(v_val_1413_, sizeof(void*)*2 + 2);
v_isSharedCheck_1431_ = !lean_is_exclusive(v_val_1413_);
if (v_isSharedCheck_1431_ == 0)
{
lean_object* v_unused_1432_; lean_object* v_unused_1433_; 
v_unused_1432_ = lean_ctor_get(v_val_1413_, 1);
lean_dec(v_unused_1432_);
v_unused_1433_ = lean_ctor_get(v_val_1413_, 0);
lean_dec(v_unused_1433_);
v___x_1419_ = v_val_1413_;
v_isShared_1420_ = v_isSharedCheck_1431_;
goto v_resetjp_1418_;
}
else
{
lean_dec(v_val_1413_);
v___x_1419_ = lean_box(0);
v_isShared_1420_ = v_isSharedCheck_1431_;
goto v_resetjp_1418_;
}
v_resetjp_1418_:
{
uint8_t v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1425_; 
v___x_1421_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_c_1390_);
v___x_1422_ = lean_unsigned_to_nat(1u);
v___x_1423_ = lean_nat_add(v_idx_1404_, v___x_1422_);
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 0, v_c_1390_);
v___x_1425_ = v___x_1415_;
goto v_reusejp_1424_;
}
else
{
lean_object* v_reuseFailAlloc_1430_; 
v_reuseFailAlloc_1430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1430_, 0, v_c_1390_);
v___x_1425_ = v_reuseFailAlloc_1430_;
goto v_reusejp_1424_;
}
v_reusejp_1424_:
{
lean_object* v___x_1427_; 
if (v_isShared_1420_ == 0)
{
lean_ctor_set(v___x_1419_, 1, v___x_1425_);
lean_ctor_set(v___x_1419_, 0, v___x_1423_);
v___x_1427_ = v___x_1419_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1429_; 
v_reuseFailAlloc_1429_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_1429_, 0, v___x_1423_);
lean_ctor_set(v_reuseFailAlloc_1429_, 1, v___x_1425_);
lean_ctor_set_uint8(v_reuseFailAlloc_1429_, sizeof(void*)*2 + 2, v_persistent_1417_);
v___x_1427_ = v_reuseFailAlloc_1429_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
lean_object* v___x_1428_; 
lean_ctor_set_uint8(v___x_1427_, sizeof(void*)*2, v___x_1421_);
lean_ctor_set_uint8(v___x_1427_, sizeof(void*)*2 + 1, v___x_1421_);
lean_inc(v_varMap_1402_);
v___x_1428_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_1389_, v___x_1427_, v_varMap_1402_);
v___y_1406_ = v___x_1428_;
goto v___jp_1405_;
}
}
}
}
}
else
{
lean_dec_ref(v_c_1390_);
lean_dec(v_discr_1389_);
lean_inc(v_varMap_1402_);
v___y_1406_ = v_varMap_1402_;
goto v___jp_1405_;
}
v___jp_1405_:
{
lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; 
v___x_1407_ = lean_unsigned_to_nat(1u);
v___x_1408_ = lean_nat_add(v_idx_1404_, v___x_1407_);
lean_inc(v_jpLiveVarMap_1403_);
lean_inc(v_derivedValMap_1401_);
lean_inc(v_unconditionalBorrows_1400_);
lean_inc_ref(v_resetTargets_1399_);
v___x_1409_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1409_, 0, v_resetTargets_1399_);
lean_ctor_set(v___x_1409_, 1, v_unconditionalBorrows_1400_);
lean_ctor_set(v___x_1409_, 2, v_derivedValMap_1401_);
lean_ctor_set(v___x_1409_, 3, v___y_1406_);
lean_ctor_set(v___x_1409_, 4, v_jpLiveVarMap_1403_);
lean_ctor_set(v___x_1409_, 5, v___x_1408_);
lean_inc(v_a_1397_);
lean_inc_ref(v_a_1396_);
lean_inc(v_a_1395_);
lean_inc_ref(v_a_1394_);
lean_inc(v_a_1393_);
v___x_1410_ = lean_apply_7(v_x_1391_, v___x_1409_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_, v_a_1397_, lean_box(0));
return v___x_1410_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___boxed(lean_object* v_00_u03b1_1435_, lean_object* v_discr_1436_, lean_object* v_c_1437_, lean_object* v_x_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_, lean_object* v_a_1443_, lean_object* v_a_1444_, lean_object* v_a_1445_){
_start:
{
lean_object* v_res_1446_; 
v_res_1446_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt(v_00_u03b1_1435_, v_discr_1436_, v_c_1437_, v_x_1438_, v_a_1439_, v_a_1440_, v_a_1441_, v_a_1442_, v_a_1443_, v_a_1444_);
lean_dec(v_a_1444_);
lean_dec_ref(v_a_1443_);
lean_dec(v_a_1442_);
lean_dec_ref(v_a_1441_);
lean_dec(v_a_1440_);
lean_dec_ref(v_a_1439_);
return v_res_1446_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg(lean_object* v_x_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_, lean_object* v_a_1453_){
_start:
{
lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; 
v___x_1455_ = lean_st_ref_get(v_a_1449_);
v___x_1456_ = lean_st_ref_take(v_a_1449_);
lean_dec(v___x_1456_);
v___x_1457_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_1458_ = lean_st_ref_put(v_a_1449_, v___x_1457_);
lean_inc(v_a_1453_);
lean_inc_ref(v_a_1452_);
lean_inc(v_a_1451_);
lean_inc_ref(v_a_1450_);
lean_inc(v_a_1449_);
lean_inc_ref(v_a_1448_);
v___x_1459_ = lean_apply_7(v_x_1447_, v_a_1448_, v_a_1449_, v_a_1450_, v_a_1451_, v_a_1452_, v_a_1453_, lean_box(0));
if (lean_ptr_tag(v___x_1459_) == 0)
{
lean_object* v_a_1460_; lean_object* v___x_1462_; uint8_t v_isShared_1463_; uint8_t v_isSharedCheck_1471_; 
v_a_1460_ = lean_ctor_get(v___x_1459_, 0);
v_isSharedCheck_1471_ = !lean_is_exclusive(v___x_1459_);
if (v_isSharedCheck_1471_ == 0)
{
v___x_1462_ = v___x_1459_;
v_isShared_1463_ = v_isSharedCheck_1471_;
goto v_resetjp_1461_;
}
else
{
lean_inc(v_a_1460_);
lean_dec(v___x_1459_);
v___x_1462_ = lean_box(0);
v_isShared_1463_ = v_isSharedCheck_1471_;
goto v_resetjp_1461_;
}
v_resetjp_1461_:
{
lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1469_; 
v___x_1464_ = lean_st_ref_get(v_a_1449_);
v___x_1465_ = lean_st_ref_take(v_a_1449_);
lean_dec(v___x_1465_);
v___x_1466_ = lean_st_ref_put(v_a_1449_, v___x_1455_);
v___x_1467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1467_, 0, v_a_1460_);
lean_ctor_set(v___x_1467_, 1, v___x_1464_);
if (v_isShared_1463_ == 0)
{
lean_ctor_set(v___x_1462_, 0, v___x_1467_);
v___x_1469_ = v___x_1462_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v___x_1467_);
v___x_1469_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
return v___x_1469_;
}
}
}
else
{
lean_object* v_a_1472_; lean_object* v___x_1474_; uint8_t v_isShared_1475_; uint8_t v_isSharedCheck_1479_; 
lean_dec(v___x_1455_);
v_a_1472_ = lean_ctor_get(v___x_1459_, 0);
v_isSharedCheck_1479_ = !lean_is_exclusive(v___x_1459_);
if (v_isSharedCheck_1479_ == 0)
{
v___x_1474_ = v___x_1459_;
v_isShared_1475_ = v_isSharedCheck_1479_;
goto v_resetjp_1473_;
}
else
{
lean_inc(v_a_1472_);
lean_dec(v___x_1459_);
v___x_1474_ = lean_box(0);
v_isShared_1475_ = v_isSharedCheck_1479_;
goto v_resetjp_1473_;
}
v_resetjp_1473_:
{
lean_object* v___x_1477_; 
if (v_isShared_1475_ == 0)
{
v___x_1477_ = v___x_1474_;
goto v_reusejp_1476_;
}
else
{
lean_object* v_reuseFailAlloc_1478_; 
v_reuseFailAlloc_1478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1478_, 0, v_a_1472_);
v___x_1477_ = v_reuseFailAlloc_1478_;
goto v_reusejp_1476_;
}
v_reusejp_1476_:
{
return v___x_1477_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg___boxed(lean_object* v_x_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_, lean_object* v_a_1487_){
_start:
{
lean_object* v_res_1488_; 
v_res_1488_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg(v_x_1480_, v_a_1481_, v_a_1482_, v_a_1483_, v_a_1484_, v_a_1485_, v_a_1486_);
lean_dec(v_a_1486_);
lean_dec_ref(v_a_1485_);
lean_dec(v_a_1484_);
lean_dec_ref(v_a_1483_);
lean_dec(v_a_1482_);
lean_dec_ref(v_a_1481_);
return v_res_1488_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars(lean_object* v_00_u03b1_1489_, lean_object* v_x_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_){
_start:
{
lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; 
v___x_1498_ = lean_st_ref_get(v_a_1492_);
v___x_1499_ = lean_st_ref_take(v_a_1492_);
lean_dec(v___x_1499_);
v___x_1500_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_1501_ = lean_st_ref_put(v_a_1492_, v___x_1500_);
lean_inc(v_a_1496_);
lean_inc_ref(v_a_1495_);
lean_inc(v_a_1494_);
lean_inc_ref(v_a_1493_);
lean_inc(v_a_1492_);
lean_inc_ref(v_a_1491_);
v___x_1502_ = lean_apply_7(v_x_1490_, v_a_1491_, v_a_1492_, v_a_1493_, v_a_1494_, v_a_1495_, v_a_1496_, lean_box(0));
if (lean_ptr_tag(v___x_1502_) == 0)
{
lean_object* v_a_1503_; lean_object* v___x_1505_; uint8_t v_isShared_1506_; uint8_t v_isSharedCheck_1514_; 
v_a_1503_ = lean_ctor_get(v___x_1502_, 0);
v_isSharedCheck_1514_ = !lean_is_exclusive(v___x_1502_);
if (v_isSharedCheck_1514_ == 0)
{
v___x_1505_ = v___x_1502_;
v_isShared_1506_ = v_isSharedCheck_1514_;
goto v_resetjp_1504_;
}
else
{
lean_inc(v_a_1503_);
lean_dec(v___x_1502_);
v___x_1505_ = lean_box(0);
v_isShared_1506_ = v_isSharedCheck_1514_;
goto v_resetjp_1504_;
}
v_resetjp_1504_:
{
lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1512_; 
v___x_1507_ = lean_st_ref_get(v_a_1492_);
v___x_1508_ = lean_st_ref_take(v_a_1492_);
lean_dec(v___x_1508_);
v___x_1509_ = lean_st_ref_put(v_a_1492_, v___x_1498_);
v___x_1510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1510_, 0, v_a_1503_);
lean_ctor_set(v___x_1510_, 1, v___x_1507_);
if (v_isShared_1506_ == 0)
{
lean_ctor_set(v___x_1505_, 0, v___x_1510_);
v___x_1512_ = v___x_1505_;
goto v_reusejp_1511_;
}
else
{
lean_object* v_reuseFailAlloc_1513_; 
v_reuseFailAlloc_1513_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1513_, 0, v___x_1510_);
v___x_1512_ = v_reuseFailAlloc_1513_;
goto v_reusejp_1511_;
}
v_reusejp_1511_:
{
return v___x_1512_;
}
}
}
else
{
lean_object* v_a_1515_; lean_object* v___x_1517_; uint8_t v_isShared_1518_; uint8_t v_isSharedCheck_1522_; 
lean_dec(v___x_1498_);
v_a_1515_ = lean_ctor_get(v___x_1502_, 0);
v_isSharedCheck_1522_ = !lean_is_exclusive(v___x_1502_);
if (v_isSharedCheck_1522_ == 0)
{
v___x_1517_ = v___x_1502_;
v_isShared_1518_ = v_isSharedCheck_1522_;
goto v_resetjp_1516_;
}
else
{
lean_inc(v_a_1515_);
lean_dec(v___x_1502_);
v___x_1517_ = lean_box(0);
v_isShared_1518_ = v_isSharedCheck_1522_;
goto v_resetjp_1516_;
}
v_resetjp_1516_:
{
lean_object* v___x_1520_; 
if (v_isShared_1518_ == 0)
{
v___x_1520_ = v___x_1517_;
goto v_reusejp_1519_;
}
else
{
lean_object* v_reuseFailAlloc_1521_; 
v_reuseFailAlloc_1521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1521_, 0, v_a_1515_);
v___x_1520_ = v_reuseFailAlloc_1521_;
goto v_reusejp_1519_;
}
v_reusejp_1519_:
{
return v___x_1520_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___boxed(lean_object* v_00_u03b1_1523_, lean_object* v_x_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_){
_start:
{
lean_object* v_res_1532_; 
v_res_1532_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars(v_00_u03b1_1523_, v_x_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_);
lean_dec(v_a_1530_);
lean_dec_ref(v_a_1529_);
lean_dec(v_a_1528_);
lean_dec_ref(v_a_1527_);
lean_dec(v_a_1526_);
lean_dec_ref(v_a_1525_);
return v_res_1532_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0(lean_object* v_liveVars_1533_, lean_object* v___x_1534_, lean_object* v___x_1535_, uint8_t v___x_1536_, lean_object* v_v_1537_){
_start:
{
lean_object* v_vars_1538_; lean_object* v_borrows_1539_; uint8_t v___x_1540_; 
v_vars_1538_ = lean_ctor_get(v_liveVars_1533_, 0);
v_borrows_1539_ = lean_ctor_get(v_liveVars_1533_, 1);
lean_inc(v_v_1537_);
lean_inc_ref(v___x_1535_);
lean_inc_ref(v___x_1534_);
v___x_1540_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1534_, v___x_1535_, v_vars_1538_, v_v_1537_);
if (v___x_1540_ == 0)
{
uint8_t v___x_1541_; 
v___x_1541_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1534_, v___x_1535_, v_borrows_1539_, v_v_1537_);
if (v___x_1541_ == 0)
{
return v___x_1536_;
}
else
{
return v___x_1540_;
}
}
else
{
uint8_t v___x_1542_; 
lean_dec(v_v_1537_);
lean_dec_ref(v___x_1535_);
lean_dec_ref(v___x_1534_);
v___x_1542_ = 0;
return v___x_1542_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0___boxed(lean_object* v_liveVars_1543_, lean_object* v___x_1544_, lean_object* v___x_1545_, lean_object* v___x_1546_, lean_object* v_v_1547_){
_start:
{
uint8_t v___x_367__boxed_1548_; uint8_t v_res_1549_; lean_object* v_r_1550_; 
v___x_367__boxed_1548_ = lean_unbox(v___x_1546_);
v_res_1549_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0(v_liveVars_1543_, v___x_1544_, v___x_1545_, v___x_367__boxed_1548_, v_v_1547_);
lean_dec_ref(v_liveVars_1543_);
v_r_1550_ = lean_box(v_res_1549_);
return v_r_1550_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1(lean_object* v___f_1551_, lean_object* v___x_1552_, lean_object* v_derivedValMap_1553_, lean_object* v_shouldAdd_1554_, lean_object* v___x_1555_, lean_object* v___x_1556_, lean_object* v_liveVars_1557_, lean_object* v_child_1558_){
_start:
{
lean_object* v_cinfo_1575_; lean_object* v_parents_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; uint8_t v___x_1580_; 
lean_inc(v_child_1558_);
lean_inc(v_derivedValMap_1553_);
v_cinfo_1575_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_1551_, v___x_1552_, v_derivedValMap_1553_, v_child_1558_);
v_parents_1576_ = lean_ctor_get(v_cinfo_1575_, 0);
lean_inc_ref(v_parents_1576_);
lean_dec(v_cinfo_1575_);
v___x_1577_ = lean_unsigned_to_nat(0u);
v___x_1578_ = lean_array_get_size(v_parents_1576_);
v___x_1579_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v___x_1580_ = lean_nat_dec_lt(v___x_1577_, v___x_1578_);
if (v___x_1580_ == 0)
{
lean_dec_ref(v_parents_1576_);
goto v___jp_1559_;
}
else
{
if (v___x_1580_ == 0)
{
lean_dec_ref(v_parents_1576_);
goto v___jp_1559_;
}
else
{
lean_object* v___x_1581_; lean_object* v___f_1582_; size_t v___x_1583_; size_t v___x_1584_; lean_object* v___x_1585_; uint8_t v___x_1586_; 
v___x_1581_ = lean_box(v___x_1580_);
lean_inc_ref(v___x_1556_);
lean_inc_ref(v___x_1555_);
lean_inc_ref(v_liveVars_1557_);
v___f_1582_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1582_, 0, v_liveVars_1557_);
lean_closure_set(v___f_1582_, 1, v___x_1555_);
lean_closure_set(v___f_1582_, 2, v___x_1556_);
lean_closure_set(v___f_1582_, 3, v___x_1581_);
v___x_1583_ = ((size_t)0ULL);
v___x_1584_ = lean_usize_of_nat(v___x_1578_);
v___x_1585_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_1579_, v___f_1582_, v_parents_1576_, v___x_1583_, v___x_1584_);
v___x_1586_ = lean_unbox(v___x_1585_);
lean_dec(v___x_1585_);
if (v___x_1586_ == 0)
{
goto v___jp_1559_;
}
else
{
lean_object* v___x_1587_; 
lean_dec_ref(v___x_1556_);
lean_dec_ref(v___x_1555_);
v___x_1587_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_child_1558_, v_derivedValMap_1553_, v_liveVars_1557_, v_shouldAdd_1554_);
return v___x_1587_;
}
}
}
v___jp_1559_:
{
lean_object* v___x_1560_; uint8_t v___x_1561_; 
lean_inc_ref(v_shouldAdd_1554_);
lean_inc(v_child_1558_);
v___x_1560_ = lean_apply_1(v_shouldAdd_1554_, v_child_1558_);
v___x_1561_ = lean_unbox(v___x_1560_);
if (v___x_1561_ == 0)
{
lean_object* v___x_1562_; 
lean_dec_ref(v___x_1556_);
lean_dec_ref(v___x_1555_);
v___x_1562_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_child_1558_, v_derivedValMap_1553_, v_liveVars_1557_, v_shouldAdd_1554_);
return v___x_1562_;
}
else
{
lean_object* v_vars_1563_; lean_object* v_borrows_1564_; lean_object* v___x_1566_; uint8_t v_isShared_1567_; uint8_t v_isSharedCheck_1574_; 
v_vars_1563_ = lean_ctor_get(v_liveVars_1557_, 0);
v_borrows_1564_ = lean_ctor_get(v_liveVars_1557_, 1);
v_isSharedCheck_1574_ = !lean_is_exclusive(v_liveVars_1557_);
if (v_isSharedCheck_1574_ == 0)
{
v___x_1566_ = v_liveVars_1557_;
v_isShared_1567_ = v_isSharedCheck_1574_;
goto v_resetjp_1565_;
}
else
{
lean_inc(v_borrows_1564_);
lean_inc(v_vars_1563_);
lean_dec(v_liveVars_1557_);
v___x_1566_ = lean_box(0);
v_isShared_1567_ = v_isSharedCheck_1574_;
goto v_resetjp_1565_;
}
v_resetjp_1565_:
{
lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1571_; 
v___x_1568_ = lean_box(0);
lean_inc(v_child_1558_);
v___x_1569_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_1555_, v___x_1556_, v_borrows_1564_, v_child_1558_, v___x_1568_);
if (v_isShared_1567_ == 0)
{
lean_ctor_set(v___x_1566_, 1, v___x_1569_);
v___x_1571_ = v___x_1566_;
goto v_reusejp_1570_;
}
else
{
lean_object* v_reuseFailAlloc_1573_; 
v_reuseFailAlloc_1573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1573_, 0, v_vars_1563_);
lean_ctor_set(v_reuseFailAlloc_1573_, 1, v___x_1569_);
v___x_1571_ = v_reuseFailAlloc_1573_;
goto v_reusejp_1570_;
}
v_reusejp_1570_:
{
lean_object* v___x_1572_; 
v___x_1572_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_child_1558_, v_derivedValMap_1553_, v___x_1571_, v_shouldAdd_1554_);
return v___x_1572_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1___boxed(lean_object* v___f_1588_, lean_object* v___x_1589_, lean_object* v_derivedValMap_1590_, lean_object* v_shouldAdd_1591_, lean_object* v___x_1592_, lean_object* v___x_1593_, lean_object* v_liveVars_1594_, lean_object* v_child_1595_){
_start:
{
lean_object* v_res_1596_; 
v_res_1596_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1(v___f_1588_, v___x_1589_, v_derivedValMap_1590_, v_shouldAdd_1591_, v___x_1592_, v___x_1593_, v_liveVars_1594_, v_child_1595_);
lean_dec_ref(v___x_1589_);
return v_res_1596_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(lean_object* v_fvarId_1597_, lean_object* v_derivedValMap_1598_, lean_object* v_liveVars_1599_, lean_object* v_shouldAdd_1600_){
_start:
{
lean_object* v___f_1601_; lean_object* v___x_1602_; 
v___f_1601_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
lean_inc(v_derivedValMap_1598_);
v___x_1602_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_1601_, v_derivedValMap_1598_, v_fvarId_1597_);
if (lean_obj_tag(v___x_1602_) == 1)
{
lean_object* v_val_1603_; lean_object* v_children_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___f_1608_; lean_object* v___x_1609_; 
v_val_1603_ = lean_ctor_get(v___x_1602_, 0);
lean_inc(v_val_1603_);
lean_dec_ref_known(v___x_1602_, 1);
v_children_1604_ = lean_ctor_get(v_val_1603_, 1);
lean_inc(v_children_1604_);
lean_dec(v_val_1603_);
v___x_1605_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default));
v___x_1606_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_1607_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___f_1608_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1___boxed), 8, 6);
lean_closure_set(v___f_1608_, 0, v___f_1601_);
lean_closure_set(v___f_1608_, 1, v___x_1605_);
lean_closure_set(v___f_1608_, 2, v_derivedValMap_1598_);
lean_closure_set(v___f_1608_, 3, v_shouldAdd_1600_);
lean_closure_set(v___f_1608_, 4, v___x_1606_);
lean_closure_set(v___f_1608_, 5, v___x_1607_);
v___x_1609_ = l_List_foldl___redArg(v___f_1608_, v_liveVars_1599_, v_children_1604_);
return v___x_1609_;
}
else
{
lean_dec(v___x_1602_);
lean_dec_ref(v_shouldAdd_1600_);
lean_dec(v_derivedValMap_1598_);
return v_liveVars_1599_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0(lean_object* v_val_1610_, lean_object* v___x_1611_, lean_object* v___x_1612_, lean_object* v_shouldBorrow_1613_, uint8_t v___x_1614_, lean_object* v_y_1615_){
_start:
{
lean_object* v_vars_1616_; uint8_t v___x_1617_; 
v_vars_1616_ = lean_ctor_get(v_val_1610_, 0);
lean_inc(v_y_1615_);
v___x_1617_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1611_, v___x_1612_, v_vars_1616_, v_y_1615_);
if (v___x_1617_ == 0)
{
lean_object* v___x_1618_; uint8_t v___x_1619_; 
v___x_1618_ = lean_apply_1(v_shouldBorrow_1613_, v_y_1615_);
v___x_1619_ = lean_unbox(v___x_1618_);
return v___x_1619_;
}
else
{
lean_dec(v_y_1615_);
lean_dec_ref(v_shouldBorrow_1613_);
return v___x_1614_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0___boxed(lean_object* v_val_1620_, lean_object* v___x_1621_, lean_object* v___x_1622_, lean_object* v_shouldBorrow_1623_, lean_object* v___x_1624_, lean_object* v_y_1625_){
_start:
{
uint8_t v___x_1760__boxed_1626_; uint8_t v_res_1627_; lean_object* v_r_1628_; 
v___x_1760__boxed_1626_ = lean_unbox(v___x_1624_);
v_res_1627_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0(v_val_1620_, v___x_1621_, v___x_1622_, v_shouldBorrow_1623_, v___x_1760__boxed_1626_, v_y_1625_);
lean_dec_ref(v_val_1620_);
v_r_1628_ = lean_box(v_res_1627_);
return v_r_1628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg(lean_object* v_fvarId_1629_, lean_object* v_shouldBorrow_1630_, lean_object* v_a_1631_, lean_object* v_a_1632_){
_start:
{
lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v_vars_1637_; uint8_t v___x_1638_; 
v___x_1634_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_1635_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_1636_ = lean_st_ref_get(v_a_1632_);
v_vars_1637_ = lean_ctor_get(v___x_1636_, 0);
lean_inc_ref(v_vars_1637_);
lean_dec(v___x_1636_);
lean_inc(v_fvarId_1629_);
v___x_1638_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1634_, v___x_1635_, v_vars_1637_, v_fvarId_1629_);
lean_dec_ref(v_vars_1637_);
if (v___x_1638_ == 0)
{
lean_object* v_derivedValMap_1639_; lean_object* v___x_1640_; lean_object* v_vars_1641_; lean_object* v_borrows_1642_; lean_object* v___x_1644_; uint8_t v_isShared_1645_; uint8_t v_isSharedCheck_1658_; 
v_derivedValMap_1639_ = lean_ctor_get(v_a_1631_, 2);
v___x_1640_ = lean_st_ref_take(v_a_1632_);
v_vars_1641_ = lean_ctor_get(v___x_1640_, 0);
v_borrows_1642_ = lean_ctor_get(v___x_1640_, 1);
v_isSharedCheck_1658_ = !lean_is_exclusive(v___x_1640_);
if (v_isSharedCheck_1658_ == 0)
{
v___x_1644_ = v___x_1640_;
v_isShared_1645_ = v_isSharedCheck_1658_;
goto v_resetjp_1643_;
}
else
{
lean_inc(v_borrows_1642_);
lean_inc(v_vars_1641_);
lean_dec(v___x_1640_);
v___x_1644_ = lean_box(0);
v_isShared_1645_ = v_isSharedCheck_1658_;
goto v_resetjp_1643_;
}
v_resetjp_1643_:
{
lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1649_; 
v___x_1646_ = lean_box(0);
lean_inc(v_fvarId_1629_);
v___x_1647_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_1634_, v___x_1635_, v_vars_1641_, v_fvarId_1629_, v___x_1646_);
if (v_isShared_1645_ == 0)
{
lean_ctor_set(v___x_1644_, 0, v___x_1647_);
v___x_1649_ = v___x_1644_;
goto v_reusejp_1648_;
}
else
{
lean_object* v_reuseFailAlloc_1657_; 
v_reuseFailAlloc_1657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1657_, 0, v___x_1647_);
lean_ctor_set(v_reuseFailAlloc_1657_, 1, v_borrows_1642_);
v___x_1649_ = v_reuseFailAlloc_1657_;
goto v_reusejp_1648_;
}
v_reusejp_1648_:
{
lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___f_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; 
v___x_1650_ = lean_st_ref_put(v_a_1632_, v___x_1649_);
v___x_1651_ = lean_st_ref_take(v_a_1632_);
v___x_1652_ = lean_box(v___x_1638_);
lean_inc(v___x_1651_);
v___f_1653_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1653_, 0, v___x_1651_);
lean_closure_set(v___f_1653_, 1, v___x_1634_);
lean_closure_set(v___f_1653_, 2, v___x_1635_);
lean_closure_set(v___f_1653_, 3, v_shouldBorrow_1630_);
lean_closure_set(v___f_1653_, 4, v___x_1652_);
lean_inc(v_derivedValMap_1639_);
v___x_1654_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_fvarId_1629_, v_derivedValMap_1639_, v___x_1651_, v___f_1653_);
v___x_1655_ = lean_st_ref_put(v_a_1632_, v___x_1654_);
v___x_1656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1656_, 0, v___x_1646_);
return v___x_1656_;
}
}
}
else
{
lean_object* v___x_1659_; lean_object* v___x_1660_; 
lean_dec_ref(v_shouldBorrow_1630_);
lean_dec(v_fvarId_1629_);
v___x_1659_ = lean_box(0);
v___x_1660_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1660_, 0, v___x_1659_);
return v___x_1660_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___boxed(lean_object* v_fvarId_1661_, lean_object* v_shouldBorrow_1662_, lean_object* v_a_1663_, lean_object* v_a_1664_, lean_object* v_a_1665_){
_start:
{
lean_object* v_res_1666_; 
v_res_1666_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg(v_fvarId_1661_, v_shouldBorrow_1662_, v_a_1663_, v_a_1664_);
lean_dec(v_a_1664_);
lean_dec_ref(v_a_1663_);
return v_res_1666_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar(lean_object* v_fvarId_1667_, lean_object* v_shouldBorrow_1668_, lean_object* v_a_1669_, lean_object* v_a_1670_, lean_object* v_a_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_){
_start:
{
lean_object* v___x_1676_; 
v___x_1676_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg(v_fvarId_1667_, v_shouldBorrow_1668_, v_a_1669_, v_a_1670_);
return v___x_1676_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___boxed(lean_object* v_fvarId_1677_, lean_object* v_shouldBorrow_1678_, lean_object* v_a_1679_, lean_object* v_a_1680_, lean_object* v_a_1681_, lean_object* v_a_1682_, lean_object* v_a_1683_, lean_object* v_a_1684_, lean_object* v_a_1685_){
_start:
{
lean_object* v_res_1686_; 
v_res_1686_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar(v_fvarId_1677_, v_shouldBorrow_1678_, v_a_1679_, v_a_1680_, v_a_1681_, v_a_1682_, v_a_1683_, v_a_1684_);
lean_dec(v_a_1684_);
lean_dec_ref(v_a_1683_);
lean_dec(v_a_1682_);
lean_dec_ref(v_a_1681_);
lean_dec(v_a_1680_);
lean_dec_ref(v_a_1679_);
return v_res_1686_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(lean_object* v_liveVars_1687_, lean_object* v_as_1688_, size_t v_i_1689_, size_t v_stop_1690_){
_start:
{
uint8_t v___x_1695_; 
v___x_1695_ = lean_usize_dec_eq(v_i_1689_, v_stop_1690_);
if (v___x_1695_ == 0)
{
lean_object* v_vars_1696_; lean_object* v_borrows_1697_; lean_object* v___x_1698_; uint8_t v___x_1699_; 
v_vars_1696_ = lean_ctor_get(v_liveVars_1687_, 0);
v_borrows_1697_ = lean_ctor_get(v_liveVars_1687_, 1);
v___x_1698_ = lean_array_uget_borrowed(v_as_1688_, v_i_1689_);
v___x_1699_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1696_, v___x_1698_);
if (v___x_1699_ == 0)
{
uint8_t v___x_1700_; 
v___x_1700_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_1697_, v___x_1698_);
if (v___x_1700_ == 0)
{
uint8_t v___x_1701_; 
v___x_1701_ = 1;
return v___x_1701_;
}
else
{
goto v___jp_1691_;
}
}
else
{
goto v___jp_1691_;
}
}
else
{
uint8_t v___x_1702_; 
v___x_1702_ = 0;
return v___x_1702_;
}
v___jp_1691_:
{
size_t v___x_1692_; size_t v___x_1693_; 
v___x_1692_ = ((size_t)1ULL);
v___x_1693_ = lean_usize_add(v_i_1689_, v___x_1692_);
v_i_1689_ = v___x_1693_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3___boxed(lean_object* v_liveVars_1703_, lean_object* v_as_1704_, lean_object* v_i_1705_, lean_object* v_stop_1706_){
_start:
{
size_t v_i_boxed_1707_; size_t v_stop_boxed_1708_; uint8_t v_res_1709_; lean_object* v_r_1710_; 
v_i_boxed_1707_ = lean_unbox_usize(v_i_1705_);
lean_dec(v_i_1705_);
v_stop_boxed_1708_ = lean_unbox_usize(v_stop_1706_);
lean_dec(v_stop_1706_);
v_res_1709_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_liveVars_1703_, v_as_1704_, v_i_boxed_1707_, v_stop_boxed_1708_);
lean_dec_ref(v_as_1704_);
lean_dec_ref(v_liveVars_1703_);
v_r_1710_ = lean_box(v_res_1709_);
return v_r_1710_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(lean_object* v_y_1711_, lean_object* v_as_1712_, size_t v_i_1713_, size_t v_stop_1714_){
_start:
{
uint8_t v___x_1719_; 
v___x_1719_ = lean_usize_dec_eq(v_i_1713_, v_stop_1714_);
if (v___x_1719_ == 0)
{
lean_object* v___x_1720_; 
v___x_1720_ = lean_array_uget_borrowed(v_as_1712_, v_i_1713_);
if (!lean_is_scalar(v___x_1720_))
{
lean_object* v_fvarId_1721_; uint8_t v___x_1722_; 
v_fvarId_1721_ = lean_ctor_get(v___x_1720_, 0);
v___x_1722_ = l_Lean_instBEqFVarId_beq(v_y_1711_, v_fvarId_1721_);
if (v___x_1722_ == 0)
{
goto v___jp_1715_;
}
else
{
return v___x_1722_;
}
}
else
{
goto v___jp_1715_;
}
}
else
{
uint8_t v___x_1723_; 
v___x_1723_ = 0;
return v___x_1723_;
}
v___jp_1715_:
{
size_t v___x_1716_; size_t v___x_1717_; 
v___x_1716_ = ((size_t)1ULL);
v___x_1717_ = lean_usize_add(v_i_1713_, v___x_1716_);
v_i_1713_ = v___x_1717_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0___boxed(lean_object* v_y_1724_, lean_object* v_as_1725_, lean_object* v_i_1726_, lean_object* v_stop_1727_){
_start:
{
size_t v_i_boxed_1728_; size_t v_stop_boxed_1729_; uint8_t v_res_1730_; lean_object* v_r_1731_; 
v_i_boxed_1728_ = lean_unbox_usize(v_i_1726_);
lean_dec(v_i_1726_);
v_stop_boxed_1729_ = lean_unbox_usize(v_stop_1727_);
lean_dec(v_stop_1727_);
v_res_1730_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(v_y_1724_, v_as_1725_, v_i_boxed_1728_, v_stop_boxed_1729_);
lean_dec_ref(v_as_1725_);
lean_dec(v_y_1724_);
v_r_1731_ = lean_box(v_res_1730_);
return v_r_1731_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2_spec__4(lean_object* v_msg_1732_){
_start:
{
lean_object* v___x_1733_; lean_object* v___x_1734_; 
v___x_1733_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default));
v___x_1734_ = lean_panic_fn_borrowed(v___x_1733_, v_msg_1732_);
return v___x_1734_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; 
v___x_1738_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__2));
v___x_1739_ = lean_unsigned_to_nat(13u);
v___x_1740_ = lean_unsigned_to_nat(227u);
v___x_1741_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__1));
v___x_1742_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__0));
v___x_1743_ = l_mkPanicMessageWithDecl(v___x_1742_, v___x_1741_, v___x_1740_, v___x_1739_, v___x_1738_);
return v___x_1743_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(lean_object* v_t_1744_, lean_object* v_k_1745_){
_start:
{
if (!lean_is_scalar(v_t_1744_))
{
lean_object* v_k_1746_; lean_object* v_v_1747_; lean_object* v_l_1748_; lean_object* v_r_1749_; uint8_t v___x_1750_; 
v_k_1746_ = lean_ctor_get(v_t_1744_, 1);
v_v_1747_ = lean_ctor_get(v_t_1744_, 2);
v_l_1748_ = lean_ctor_get(v_t_1744_, 3);
v_r_1749_ = lean_ctor_get(v_t_1744_, 4);
v___x_1750_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1745_, v_k_1746_);
switch(v___x_1750_)
{
case 0:
{
v_t_1744_ = v_l_1748_;
goto _start;
}
case 1:
{
lean_inc(v_v_1747_);
return v_v_1747_;
}
case 2:
{
v_t_1744_ = v_r_1749_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_1753_; lean_object* v___x_1754_; 
v___x_1753_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3);
v___x_1754_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2_spec__4(v___x_1753_);
return v___x_1754_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___boxed(lean_object* v_t_1755_, lean_object* v_k_1756_){
_start:
{
lean_object* v_res_1757_; 
v_res_1757_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_t_1755_, v_k_1756_);
lean_dec(v_k_1756_);
lean_dec(v_t_1755_);
return v_res_1757_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(lean_object* v___x_1758_, lean_object* v_args_1759_, uint8_t v___x_1760_, lean_object* v_derivedValMap_1761_, lean_object* v_x_1762_, lean_object* v_x_1763_){
_start:
{
if (!lean_is_scalar(v_x_1763_))
{
lean_object* v_head_1764_; lean_object* v_tail_1765_; lean_object* v_cinfo_1793_; lean_object* v_parents_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; uint8_t v___x_1797_; 
v_head_1764_ = lean_ctor_get(v_x_1763_, 0);
lean_inc(v_head_1764_);
v_tail_1765_ = lean_ctor_get(v_x_1763_, 1);
lean_inc(v_tail_1765_);
lean_dec_ref_known(v_x_1763_, 2);
v_cinfo_1793_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_1761_, v_head_1764_);
v_parents_1794_ = lean_ctor_get(v_cinfo_1793_, 0);
lean_inc_ref(v_parents_1794_);
lean_dec_ref(v_cinfo_1793_);
v___x_1795_ = lean_unsigned_to_nat(0u);
v___x_1796_ = lean_array_get_size(v_parents_1794_);
v___x_1797_ = lean_nat_dec_lt(v___x_1795_, v___x_1796_);
if (v___x_1797_ == 0)
{
lean_dec_ref(v_parents_1794_);
goto v___jp_1780_;
}
else
{
size_t v___x_1798_; size_t v___x_1799_; uint8_t v___x_1800_; 
v___x_1798_ = ((size_t)0ULL);
v___x_1799_ = lean_usize_of_nat(v___x_1796_);
v___x_1800_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_1762_, v_parents_1794_, v___x_1798_, v___x_1799_);
lean_dec_ref(v_parents_1794_);
if (v___x_1800_ == 0)
{
goto v___jp_1780_;
}
else
{
lean_object* v___x_1801_; 
v___x_1801_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1758_, v_args_1759_, v___x_1760_, v_head_1764_, v_derivedValMap_1761_, v_x_1762_);
lean_dec(v_head_1764_);
v_x_1762_ = v___x_1801_;
v_x_1763_ = v_tail_1765_;
goto _start;
}
}
v___jp_1766_:
{
lean_object* v_vars_1767_; lean_object* v_borrows_1768_; lean_object* v___x_1770_; uint8_t v_isShared_1771_; uint8_t v_isSharedCheck_1779_; 
v_vars_1767_ = lean_ctor_get(v_x_1762_, 0);
v_borrows_1768_ = lean_ctor_get(v_x_1762_, 1);
v_isSharedCheck_1779_ = !lean_is_exclusive(v_x_1762_);
if (v_isSharedCheck_1779_ == 0)
{
v___x_1770_ = v_x_1762_;
v_isShared_1771_ = v_isSharedCheck_1779_;
goto v_resetjp_1769_;
}
else
{
lean_inc(v_borrows_1768_);
lean_inc(v_vars_1767_);
lean_dec(v_x_1762_);
v___x_1770_ = lean_box(0);
v_isShared_1771_ = v_isSharedCheck_1779_;
goto v_resetjp_1769_;
}
v_resetjp_1769_:
{
lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1775_; 
v___x_1772_ = lean_box(0);
lean_inc(v_head_1764_);
v___x_1773_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_1768_, v_head_1764_, v___x_1772_);
if (v_isShared_1771_ == 0)
{
lean_ctor_set(v___x_1770_, 1, v___x_1773_);
v___x_1775_ = v___x_1770_;
goto v_reusejp_1774_;
}
else
{
lean_object* v_reuseFailAlloc_1778_; 
v_reuseFailAlloc_1778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1778_, 0, v_vars_1767_);
lean_ctor_set(v_reuseFailAlloc_1778_, 1, v___x_1773_);
v___x_1775_ = v_reuseFailAlloc_1778_;
goto v_reusejp_1774_;
}
v_reusejp_1774_:
{
lean_object* v___x_1776_; 
v___x_1776_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1758_, v_args_1759_, v___x_1760_, v_head_1764_, v_derivedValMap_1761_, v___x_1775_);
lean_dec(v_head_1764_);
v_x_1762_ = v___x_1776_;
v_x_1763_ = v_tail_1765_;
goto _start;
}
}
}
v___jp_1780_:
{
lean_object* v_vars_1781_; uint8_t v___x_1782_; 
v_vars_1781_ = lean_ctor_get(v___x_1758_, 0);
v___x_1782_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1781_, v_head_1764_);
if (v___x_1782_ == 0)
{
lean_object* v___x_1783_; lean_object* v___x_1784_; uint8_t v___x_1785_; 
v___x_1783_ = lean_unsigned_to_nat(0u);
v___x_1784_ = lean_array_get_size(v_args_1759_);
v___x_1785_ = lean_nat_dec_lt(v___x_1783_, v___x_1784_);
if (v___x_1785_ == 0)
{
goto v___jp_1766_;
}
else
{
if (v___x_1785_ == 0)
{
goto v___jp_1766_;
}
else
{
size_t v___x_1786_; size_t v___x_1787_; uint8_t v___x_1788_; 
v___x_1786_ = ((size_t)0ULL);
v___x_1787_ = lean_usize_of_nat(v___x_1784_);
v___x_1788_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(v_head_1764_, v_args_1759_, v___x_1786_, v___x_1787_);
if (v___x_1788_ == 0)
{
goto v___jp_1766_;
}
else
{
lean_object* v___x_1789_; 
v___x_1789_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1758_, v_args_1759_, v___x_1760_, v_head_1764_, v_derivedValMap_1761_, v_x_1762_);
lean_dec(v_head_1764_);
v_x_1762_ = v___x_1789_;
v_x_1763_ = v_tail_1765_;
goto _start;
}
}
}
}
else
{
if (v___x_1760_ == 0)
{
lean_object* v___x_1791_; 
v___x_1791_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1758_, v_args_1759_, v___x_1760_, v_head_1764_, v_derivedValMap_1761_, v_x_1762_);
lean_dec(v_head_1764_);
v_x_1762_ = v___x_1791_;
v_x_1763_ = v_tail_1765_;
goto _start;
}
else
{
goto v___jp_1766_;
}
}
}
}
else
{
return v_x_1762_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4(lean_object* v___x_1803_, lean_object* v_args_1804_, uint8_t v___x_1805_, lean_object* v_derivedValMap_1806_, lean_object* v_x_1807_, lean_object* v_x_1808_){
_start:
{
if (!lean_is_scalar(v_x_1808_))
{
lean_object* v_head_1809_; lean_object* v_tail_1810_; lean_object* v_cinfo_1838_; lean_object* v_parents_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; uint8_t v___x_1842_; 
v_head_1809_ = lean_ctor_get(v_x_1808_, 0);
lean_inc(v_head_1809_);
v_tail_1810_ = lean_ctor_get(v_x_1808_, 1);
lean_inc(v_tail_1810_);
lean_dec_ref_known(v_x_1808_, 2);
v_cinfo_1838_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_1806_, v_head_1809_);
v_parents_1839_ = lean_ctor_get(v_cinfo_1838_, 0);
lean_inc_ref(v_parents_1839_);
lean_dec_ref(v_cinfo_1838_);
v___x_1840_ = lean_unsigned_to_nat(0u);
v___x_1841_ = lean_array_get_size(v_parents_1839_);
v___x_1842_ = lean_nat_dec_lt(v___x_1840_, v___x_1841_);
if (v___x_1842_ == 0)
{
lean_dec_ref(v_parents_1839_);
goto v___jp_1825_;
}
else
{
size_t v___x_1843_; size_t v___x_1844_; uint8_t v___x_1845_; 
v___x_1843_ = ((size_t)0ULL);
v___x_1844_ = lean_usize_of_nat(v___x_1841_);
v___x_1845_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_1807_, v_parents_1839_, v___x_1843_, v___x_1844_);
lean_dec_ref(v_parents_1839_);
if (v___x_1845_ == 0)
{
goto v___jp_1825_;
}
else
{
lean_object* v___x_1846_; lean_object* v___x_1847_; 
v___x_1846_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1803_, v_args_1804_, v___x_1805_, v_head_1809_, v_derivedValMap_1806_, v_x_1807_);
lean_dec(v_head_1809_);
v___x_1847_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1803_, v_args_1804_, v___x_1805_, v_derivedValMap_1806_, v___x_1846_, v_tail_1810_);
return v___x_1847_;
}
}
v___jp_1811_:
{
lean_object* v_vars_1812_; lean_object* v_borrows_1813_; lean_object* v___x_1815_; uint8_t v_isShared_1816_; uint8_t v_isSharedCheck_1824_; 
v_vars_1812_ = lean_ctor_get(v_x_1807_, 0);
v_borrows_1813_ = lean_ctor_get(v_x_1807_, 1);
v_isSharedCheck_1824_ = !lean_is_exclusive(v_x_1807_);
if (v_isSharedCheck_1824_ == 0)
{
v___x_1815_ = v_x_1807_;
v_isShared_1816_ = v_isSharedCheck_1824_;
goto v_resetjp_1814_;
}
else
{
lean_inc(v_borrows_1813_);
lean_inc(v_vars_1812_);
lean_dec(v_x_1807_);
v___x_1815_ = lean_box(0);
v_isShared_1816_ = v_isSharedCheck_1824_;
goto v_resetjp_1814_;
}
v_resetjp_1814_:
{
lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1820_; 
v___x_1817_ = lean_box(0);
lean_inc(v_head_1809_);
v___x_1818_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_1813_, v_head_1809_, v___x_1817_);
if (v_isShared_1816_ == 0)
{
lean_ctor_set(v___x_1815_, 1, v___x_1818_);
v___x_1820_ = v___x_1815_;
goto v_reusejp_1819_;
}
else
{
lean_object* v_reuseFailAlloc_1823_; 
v_reuseFailAlloc_1823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1823_, 0, v_vars_1812_);
lean_ctor_set(v_reuseFailAlloc_1823_, 1, v___x_1818_);
v___x_1820_ = v_reuseFailAlloc_1823_;
goto v_reusejp_1819_;
}
v_reusejp_1819_:
{
lean_object* v___x_1821_; lean_object* v___x_1822_; 
v___x_1821_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1803_, v_args_1804_, v___x_1805_, v_head_1809_, v_derivedValMap_1806_, v___x_1820_);
lean_dec(v_head_1809_);
v___x_1822_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1803_, v_args_1804_, v___x_1805_, v_derivedValMap_1806_, v___x_1821_, v_tail_1810_);
return v___x_1822_;
}
}
}
v___jp_1825_:
{
lean_object* v_vars_1826_; uint8_t v___x_1827_; 
v_vars_1826_ = lean_ctor_get(v___x_1803_, 0);
v___x_1827_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1826_, v_head_1809_);
if (v___x_1827_ == 0)
{
lean_object* v___x_1828_; lean_object* v___x_1829_; uint8_t v___x_1830_; 
v___x_1828_ = lean_unsigned_to_nat(0u);
v___x_1829_ = lean_array_get_size(v_args_1804_);
v___x_1830_ = lean_nat_dec_lt(v___x_1828_, v___x_1829_);
if (v___x_1830_ == 0)
{
goto v___jp_1811_;
}
else
{
if (v___x_1830_ == 0)
{
goto v___jp_1811_;
}
else
{
size_t v___x_1831_; size_t v___x_1832_; uint8_t v___x_1833_; 
v___x_1831_ = ((size_t)0ULL);
v___x_1832_ = lean_usize_of_nat(v___x_1829_);
v___x_1833_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(v_head_1809_, v_args_1804_, v___x_1831_, v___x_1832_);
if (v___x_1833_ == 0)
{
goto v___jp_1811_;
}
else
{
lean_object* v___x_1834_; lean_object* v___x_1835_; 
v___x_1834_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1803_, v_args_1804_, v___x_1805_, v_head_1809_, v_derivedValMap_1806_, v_x_1807_);
lean_dec(v_head_1809_);
v___x_1835_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1803_, v_args_1804_, v___x_1805_, v_derivedValMap_1806_, v___x_1834_, v_tail_1810_);
return v___x_1835_;
}
}
}
}
else
{
if (v___x_1805_ == 0)
{
lean_object* v___x_1836_; lean_object* v___x_1837_; 
v___x_1836_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1803_, v_args_1804_, v___x_1805_, v_head_1809_, v_derivedValMap_1806_, v_x_1807_);
lean_dec(v_head_1809_);
v___x_1837_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1803_, v_args_1804_, v___x_1805_, v_derivedValMap_1806_, v___x_1836_, v_tail_1810_);
return v___x_1837_;
}
else
{
goto v___jp_1811_;
}
}
}
}
else
{
return v_x_1807_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(lean_object* v___x_1848_, lean_object* v_args_1849_, uint8_t v___x_1850_, lean_object* v_fvarId_1851_, lean_object* v_derivedValMap_1852_, lean_object* v_liveVars_1853_){
_start:
{
lean_object* v___x_1854_; 
v___x_1854_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_derivedValMap_1852_, v_fvarId_1851_);
if (lean_obj_tag(v___x_1854_) == 1)
{
lean_object* v_val_1855_; lean_object* v_children_1856_; lean_object* v___x_1857_; 
v_val_1855_ = lean_ctor_get(v___x_1854_, 0);
lean_inc(v_val_1855_);
lean_dec_ref_known(v___x_1854_, 1);
v_children_1856_ = lean_ctor_get(v_val_1855_, 1);
lean_inc(v_children_1856_);
lean_dec(v_val_1855_);
v___x_1857_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4(v___x_1848_, v_args_1849_, v___x_1850_, v_derivedValMap_1852_, v_liveVars_1853_, v_children_1856_);
return v___x_1857_;
}
else
{
lean_dec(v___x_1854_);
return v_liveVars_1853_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1___boxed(lean_object* v___x_1858_, lean_object* v_args_1859_, lean_object* v___x_1860_, lean_object* v_fvarId_1861_, lean_object* v_derivedValMap_1862_, lean_object* v_liveVars_1863_){
_start:
{
uint8_t v___x_1738__boxed_1864_; lean_object* v_res_1865_; 
v___x_1738__boxed_1864_ = lean_unbox(v___x_1860_);
v_res_1865_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1858_, v_args_1859_, v___x_1738__boxed_1864_, v_fvarId_1861_, v_derivedValMap_1862_, v_liveVars_1863_);
lean_dec(v_derivedValMap_1862_);
lean_dec(v_fvarId_1861_);
lean_dec_ref(v_args_1859_);
lean_dec_ref(v___x_1858_);
return v_res_1865_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7___boxed(lean_object* v___x_1866_, lean_object* v_args_1867_, lean_object* v___x_1868_, lean_object* v_derivedValMap_1869_, lean_object* v_x_1870_, lean_object* v_x_1871_){
_start:
{
uint8_t v___x_1743__boxed_1872_; lean_object* v_res_1873_; 
v___x_1743__boxed_1872_ = lean_unbox(v___x_1868_);
v_res_1873_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1866_, v_args_1867_, v___x_1743__boxed_1872_, v_derivedValMap_1869_, v_x_1870_, v_x_1871_);
lean_dec(v_derivedValMap_1869_);
lean_dec_ref(v_args_1867_);
lean_dec_ref(v___x_1866_);
return v_res_1873_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4___boxed(lean_object* v___x_1874_, lean_object* v_args_1875_, lean_object* v___x_1876_, lean_object* v_derivedValMap_1877_, lean_object* v_x_1878_, lean_object* v_x_1879_){
_start:
{
uint8_t v___x_1775__boxed_1880_; lean_object* v_res_1881_; 
v___x_1775__boxed_1880_ = lean_unbox(v___x_1876_);
v_res_1881_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4(v___x_1874_, v_args_1875_, v___x_1775__boxed_1880_, v_derivedValMap_1877_, v_x_1878_, v_x_1879_);
lean_dec(v_derivedValMap_1877_);
lean_dec_ref(v_args_1875_);
lean_dec_ref(v___x_1874_);
return v_res_1881_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(lean_object* v_args_1882_, lean_object* v_fvarId_1883_, lean_object* v_a_1884_, lean_object* v_a_1885_){
_start:
{
lean_object* v___x_1887_; lean_object* v_vars_1888_; uint8_t v___x_1889_; 
v___x_1887_ = lean_st_ref_get(v_a_1885_);
v_vars_1888_ = lean_ctor_get(v___x_1887_, 0);
lean_inc_ref(v_vars_1888_);
lean_dec(v___x_1887_);
v___x_1889_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1888_, v_fvarId_1883_);
lean_dec_ref(v_vars_1888_);
if (v___x_1889_ == 0)
{
lean_object* v_derivedValMap_1890_; lean_object* v___x_1891_; lean_object* v_vars_1892_; lean_object* v_borrows_1893_; lean_object* v___x_1895_; uint8_t v_isShared_1896_; uint8_t v_isSharedCheck_1907_; 
v_derivedValMap_1890_ = lean_ctor_get(v_a_1884_, 2);
v___x_1891_ = lean_st_ref_take(v_a_1885_);
v_vars_1892_ = lean_ctor_get(v___x_1891_, 0);
v_borrows_1893_ = lean_ctor_get(v___x_1891_, 1);
v_isSharedCheck_1907_ = !lean_is_exclusive(v___x_1891_);
if (v_isSharedCheck_1907_ == 0)
{
v___x_1895_ = v___x_1891_;
v_isShared_1896_ = v_isSharedCheck_1907_;
goto v_resetjp_1894_;
}
else
{
lean_inc(v_borrows_1893_);
lean_inc(v_vars_1892_);
lean_dec(v___x_1891_);
v___x_1895_ = lean_box(0);
v_isShared_1896_ = v_isSharedCheck_1907_;
goto v_resetjp_1894_;
}
v_resetjp_1894_:
{
lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1900_; 
v___x_1897_ = lean_box(0);
lean_inc(v_fvarId_1883_);
v___x_1898_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_vars_1892_, v_fvarId_1883_, v___x_1897_);
if (v_isShared_1896_ == 0)
{
lean_ctor_set(v___x_1895_, 0, v___x_1898_);
v___x_1900_ = v___x_1895_;
goto v_reusejp_1899_;
}
else
{
lean_object* v_reuseFailAlloc_1906_; 
v_reuseFailAlloc_1906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1906_, 0, v___x_1898_);
lean_ctor_set(v_reuseFailAlloc_1906_, 1, v_borrows_1893_);
v___x_1900_ = v_reuseFailAlloc_1906_;
goto v_reusejp_1899_;
}
v_reusejp_1899_:
{
lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; 
v___x_1901_ = lean_st_ref_put(v_a_1885_, v___x_1900_);
v___x_1902_ = lean_st_ref_take(v_a_1885_);
lean_inc(v___x_1902_);
v___x_1903_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1902_, v_args_1882_, v___x_1889_, v_fvarId_1883_, v_derivedValMap_1890_, v___x_1902_);
lean_dec(v_fvarId_1883_);
lean_dec(v___x_1902_);
v___x_1904_ = lean_st_ref_put(v_a_1885_, v___x_1903_);
v___x_1905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1905_, 0, v___x_1897_);
return v___x_1905_;
}
}
}
else
{
lean_object* v___x_1908_; lean_object* v___x_1909_; 
lean_dec(v_fvarId_1883_);
v___x_1908_ = lean_box(0);
v___x_1909_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1909_, 0, v___x_1908_);
return v___x_1909_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg___boxed(lean_object* v_args_1910_, lean_object* v_fvarId_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_, lean_object* v_a_1914_){
_start:
{
lean_object* v_res_1915_; 
v_res_1915_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(v_args_1910_, v_fvarId_1911_, v_a_1912_, v_a_1913_);
lean_dec(v_a_1913_);
lean_dec_ref(v_a_1912_);
lean_dec_ref(v_args_1910_);
return v_res_1915_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2(lean_object* v_args_1916_, lean_object* v_as_1917_, size_t v_i_1918_, size_t v_stop_1919_, lean_object* v_b_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_){
_start:
{
lean_object* v_a_1929_; uint8_t v___x_1933_; 
v___x_1933_ = lean_usize_dec_eq(v_i_1918_, v_stop_1919_);
if (v___x_1933_ == 0)
{
lean_object* v___x_1934_; 
v___x_1934_ = lean_array_uget_borrowed(v_as_1917_, v_i_1918_);
if (!lean_is_scalar(v___x_1934_))
{
lean_object* v_fvarId_1936_; lean_object* v___x_1937_; 
v_fvarId_1936_ = lean_ctor_get(v___x_1934_, 0);
lean_inc(v_fvarId_1936_);
v___x_1937_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(v_args_1916_, v_fvarId_1936_, v___y_1921_, v___y_1922_);
if (lean_ptr_tag(v___x_1937_) == 0)
{
lean_object* v_a_1938_; 
v_a_1938_ = lean_ctor_get(v___x_1937_, 0);
lean_inc(v_a_1938_);
lean_dec_ref_known(v___x_1937_, 1);
v_a_1929_ = v_a_1938_;
goto v___jp_1928_;
}
else
{
return v___x_1937_;
}
}
else
{
lean_object* v___x_1935_; 
v___x_1935_ = lean_box(0);
v_a_1929_ = v___x_1935_;
goto v___jp_1928_;
}
}
else
{
lean_object* v___x_1939_; 
v___x_1939_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1939_, 0, v_b_1920_);
return v___x_1939_;
}
v___jp_1928_:
{
size_t v___x_1930_; size_t v___x_1931_; 
v___x_1930_ = ((size_t)1ULL);
v___x_1931_ = lean_usize_add(v_i_1918_, v___x_1930_);
v_i_1918_ = v___x_1931_;
v_b_1920_ = v_a_1929_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2___boxed(lean_object* v_args_1940_, lean_object* v_as_1941_, lean_object* v_i_1942_, lean_object* v_stop_1943_, lean_object* v_b_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_){
_start:
{
size_t v_i_boxed_1952_; size_t v_stop_boxed_1953_; lean_object* v_res_1954_; 
v_i_boxed_1952_ = lean_unbox_usize(v_i_1942_);
lean_dec(v_i_1942_);
v_stop_boxed_1953_ = lean_unbox_usize(v_stop_1943_);
lean_dec(v_stop_1943_);
v_res_1954_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2(v_args_1940_, v_as_1941_, v_i_boxed_1952_, v_stop_boxed_1953_, v_b_1944_, v___y_1945_, v___y_1946_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_);
lean_dec(v___y_1950_);
lean_dec_ref(v___y_1949_);
lean_dec(v___y_1948_);
lean_dec_ref(v___y_1947_);
lean_dec(v___y_1946_);
lean_dec_ref(v___y_1945_);
lean_dec_ref(v_as_1941_);
lean_dec_ref(v_args_1940_);
return v_res_1954_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(lean_object* v_args_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_){
_start:
{
lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; uint8_t v___x_1966_; 
v___x_1963_ = lean_unsigned_to_nat(0u);
v___x_1964_ = lean_array_get_size(v_args_1955_);
v___x_1965_ = lean_box(0);
v___x_1966_ = lean_nat_dec_lt(v___x_1963_, v___x_1964_);
if (v___x_1966_ == 0)
{
lean_object* v___x_1967_; 
v___x_1967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1967_, 0, v___x_1965_);
return v___x_1967_;
}
else
{
size_t v___x_1968_; size_t v___x_1969_; lean_object* v___x_1970_; 
v___x_1968_ = ((size_t)0ULL);
v___x_1969_ = lean_usize_of_nat(v___x_1964_);
v___x_1970_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2(v_args_1955_, v_args_1955_, v___x_1968_, v___x_1969_, v___x_1965_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_);
return v___x_1970_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs___boxed(lean_object* v_args_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_){
_start:
{
lean_object* v_res_1979_; 
v_res_1979_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_1971_, v_a_1972_, v_a_1973_, v_a_1974_, v_a_1975_, v_a_1976_, v_a_1977_);
lean_dec(v_a_1977_);
lean_dec_ref(v_a_1976_);
lean_dec(v_a_1975_);
lean_dec_ref(v_a_1974_);
lean_dec(v_a_1973_);
lean_dec_ref(v_a_1972_);
lean_dec_ref(v_args_1971_);
return v_res_1979_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1(lean_object* v_args_1980_, lean_object* v_fvarId_1981_, lean_object* v_a_1982_, lean_object* v_a_1983_, lean_object* v_a_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_){
_start:
{
lean_object* v___x_1989_; 
v___x_1989_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(v_args_1980_, v_fvarId_1981_, v_a_1982_, v_a_1983_);
return v___x_1989_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___boxed(lean_object* v_args_1990_, lean_object* v_fvarId_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_, lean_object* v_a_1997_, lean_object* v_a_1998_){
_start:
{
lean_object* v_res_1999_; 
v_res_1999_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1(v_args_1990_, v_fvarId_1991_, v_a_1992_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_);
lean_dec(v_a_1997_);
lean_dec_ref(v_a_1996_);
lean_dec(v_a_1995_);
lean_dec_ref(v_a_1994_);
lean_dec(v_a_1993_);
lean_dec_ref(v_a_1992_);
lean_dec_ref(v_args_1990_);
return v_res_1999_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0(void){
_start:
{
lean_object* v___x_2000_; 
v___x_2000_ = l_instMonadEIO___redArg();
return v___x_2000_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1(lean_object* v_msg_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_, lean_object* v___y_2011_){
_start:
{
lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v_toApplicative_2015_; lean_object* v___x_2017_; uint8_t v_isShared_2018_; uint8_t v_isSharedCheck_2078_; 
v___x_2013_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0);
v___x_2014_ = l_StateRefT_x27_instMonad___redArg(v___x_2013_);
v_toApplicative_2015_ = lean_ctor_get(v___x_2014_, 0);
v_isSharedCheck_2078_ = !lean_is_exclusive(v___x_2014_);
if (v_isSharedCheck_2078_ == 0)
{
lean_object* v_unused_2079_; 
v_unused_2079_ = lean_ctor_get(v___x_2014_, 1);
lean_dec(v_unused_2079_);
v___x_2017_ = v___x_2014_;
v_isShared_2018_ = v_isSharedCheck_2078_;
goto v_resetjp_2016_;
}
else
{
lean_inc(v_toApplicative_2015_);
lean_dec(v___x_2014_);
v___x_2017_ = lean_box(0);
v_isShared_2018_ = v_isSharedCheck_2078_;
goto v_resetjp_2016_;
}
v_resetjp_2016_:
{
lean_object* v_toFunctor_2019_; lean_object* v_toSeq_2020_; lean_object* v_toSeqLeft_2021_; lean_object* v_toSeqRight_2022_; lean_object* v___x_2024_; uint8_t v_isShared_2025_; uint8_t v_isSharedCheck_2076_; 
v_toFunctor_2019_ = lean_ctor_get(v_toApplicative_2015_, 0);
v_toSeq_2020_ = lean_ctor_get(v_toApplicative_2015_, 2);
v_toSeqLeft_2021_ = lean_ctor_get(v_toApplicative_2015_, 3);
v_toSeqRight_2022_ = lean_ctor_get(v_toApplicative_2015_, 4);
v_isSharedCheck_2076_ = !lean_is_exclusive(v_toApplicative_2015_);
if (v_isSharedCheck_2076_ == 0)
{
lean_object* v_unused_2077_; 
v_unused_2077_ = lean_ctor_get(v_toApplicative_2015_, 1);
lean_dec(v_unused_2077_);
v___x_2024_ = v_toApplicative_2015_;
v_isShared_2025_ = v_isSharedCheck_2076_;
goto v_resetjp_2023_;
}
else
{
lean_inc(v_toSeqRight_2022_);
lean_inc(v_toSeqLeft_2021_);
lean_inc(v_toSeq_2020_);
lean_inc(v_toFunctor_2019_);
lean_dec(v_toApplicative_2015_);
v___x_2024_ = lean_box(0);
v_isShared_2025_ = v_isSharedCheck_2076_;
goto v_resetjp_2023_;
}
v_resetjp_2023_:
{
lean_object* v___f_2026_; lean_object* v___f_2027_; lean_object* v___f_2028_; lean_object* v___f_2029_; lean_object* v___x_2030_; lean_object* v___f_2031_; lean_object* v___f_2032_; lean_object* v___f_2033_; lean_object* v___x_2035_; 
v___f_2026_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__1));
v___f_2027_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__2));
lean_inc_ref(v_toFunctor_2019_);
v___f_2028_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2028_, 0, v_toFunctor_2019_);
v___f_2029_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2029_, 0, v_toFunctor_2019_);
v___x_2030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2030_, 0, v___f_2028_);
lean_ctor_set(v___x_2030_, 1, v___f_2029_);
v___f_2031_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2031_, 0, v_toSeqRight_2022_);
v___f_2032_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2032_, 0, v_toSeqLeft_2021_);
v___f_2033_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2033_, 0, v_toSeq_2020_);
if (v_isShared_2025_ == 0)
{
lean_ctor_set(v___x_2024_, 4, v___f_2031_);
lean_ctor_set(v___x_2024_, 3, v___f_2032_);
lean_ctor_set(v___x_2024_, 2, v___f_2033_);
lean_ctor_set(v___x_2024_, 1, v___f_2026_);
lean_ctor_set(v___x_2024_, 0, v___x_2030_);
v___x_2035_ = v___x_2024_;
goto v_reusejp_2034_;
}
else
{
lean_object* v_reuseFailAlloc_2075_; 
v_reuseFailAlloc_2075_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2075_, 0, v___x_2030_);
lean_ctor_set(v_reuseFailAlloc_2075_, 1, v___f_2026_);
lean_ctor_set(v_reuseFailAlloc_2075_, 2, v___f_2033_);
lean_ctor_set(v_reuseFailAlloc_2075_, 3, v___f_2032_);
lean_ctor_set(v_reuseFailAlloc_2075_, 4, v___f_2031_);
v___x_2035_ = v_reuseFailAlloc_2075_;
goto v_reusejp_2034_;
}
v_reusejp_2034_:
{
lean_object* v___x_2037_; 
if (v_isShared_2018_ == 0)
{
lean_ctor_set(v___x_2017_, 1, v___f_2027_);
lean_ctor_set(v___x_2017_, 0, v___x_2035_);
v___x_2037_ = v___x_2017_;
goto v_reusejp_2036_;
}
else
{
lean_object* v_reuseFailAlloc_2074_; 
v_reuseFailAlloc_2074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2074_, 0, v___x_2035_);
lean_ctor_set(v_reuseFailAlloc_2074_, 1, v___f_2027_);
v___x_2037_ = v_reuseFailAlloc_2074_;
goto v_reusejp_2036_;
}
v_reusejp_2036_:
{
lean_object* v___x_2038_; lean_object* v_toApplicative_2039_; lean_object* v___x_2041_; uint8_t v_isShared_2042_; uint8_t v_isSharedCheck_2072_; 
v___x_2038_ = l_StateRefT_x27_instMonad___redArg(v___x_2037_);
v_toApplicative_2039_ = lean_ctor_get(v___x_2038_, 0);
v_isSharedCheck_2072_ = !lean_is_exclusive(v___x_2038_);
if (v_isSharedCheck_2072_ == 0)
{
lean_object* v_unused_2073_; 
v_unused_2073_ = lean_ctor_get(v___x_2038_, 1);
lean_dec(v_unused_2073_);
v___x_2041_ = v___x_2038_;
v_isShared_2042_ = v_isSharedCheck_2072_;
goto v_resetjp_2040_;
}
else
{
lean_inc(v_toApplicative_2039_);
lean_dec(v___x_2038_);
v___x_2041_ = lean_box(0);
v_isShared_2042_ = v_isSharedCheck_2072_;
goto v_resetjp_2040_;
}
v_resetjp_2040_:
{
lean_object* v_toFunctor_2043_; lean_object* v_toSeq_2044_; lean_object* v_toSeqLeft_2045_; lean_object* v_toSeqRight_2046_; lean_object* v___x_2048_; uint8_t v_isShared_2049_; uint8_t v_isSharedCheck_2070_; 
v_toFunctor_2043_ = lean_ctor_get(v_toApplicative_2039_, 0);
v_toSeq_2044_ = lean_ctor_get(v_toApplicative_2039_, 2);
v_toSeqLeft_2045_ = lean_ctor_get(v_toApplicative_2039_, 3);
v_toSeqRight_2046_ = lean_ctor_get(v_toApplicative_2039_, 4);
v_isSharedCheck_2070_ = !lean_is_exclusive(v_toApplicative_2039_);
if (v_isSharedCheck_2070_ == 0)
{
lean_object* v_unused_2071_; 
v_unused_2071_ = lean_ctor_get(v_toApplicative_2039_, 1);
lean_dec(v_unused_2071_);
v___x_2048_ = v_toApplicative_2039_;
v_isShared_2049_ = v_isSharedCheck_2070_;
goto v_resetjp_2047_;
}
else
{
lean_inc(v_toSeqRight_2046_);
lean_inc(v_toSeqLeft_2045_);
lean_inc(v_toSeq_2044_);
lean_inc(v_toFunctor_2043_);
lean_dec(v_toApplicative_2039_);
v___x_2048_ = lean_box(0);
v_isShared_2049_ = v_isSharedCheck_2070_;
goto v_resetjp_2047_;
}
v_resetjp_2047_:
{
lean_object* v___f_2050_; lean_object* v___f_2051_; lean_object* v___f_2052_; lean_object* v___f_2053_; lean_object* v___x_2054_; lean_object* v___f_2055_; lean_object* v___f_2056_; lean_object* v___f_2057_; lean_object* v___x_2059_; 
v___f_2050_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__3));
v___f_2051_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__4));
lean_inc_ref(v_toFunctor_2043_);
v___f_2052_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2052_, 0, v_toFunctor_2043_);
v___f_2053_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2053_, 0, v_toFunctor_2043_);
v___x_2054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2054_, 0, v___f_2052_);
lean_ctor_set(v___x_2054_, 1, v___f_2053_);
v___f_2055_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2055_, 0, v_toSeqRight_2046_);
v___f_2056_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2056_, 0, v_toSeqLeft_2045_);
v___f_2057_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2057_, 0, v_toSeq_2044_);
if (v_isShared_2049_ == 0)
{
lean_ctor_set(v___x_2048_, 4, v___f_2055_);
lean_ctor_set(v___x_2048_, 3, v___f_2056_);
lean_ctor_set(v___x_2048_, 2, v___f_2057_);
lean_ctor_set(v___x_2048_, 1, v___f_2050_);
lean_ctor_set(v___x_2048_, 0, v___x_2054_);
v___x_2059_ = v___x_2048_;
goto v_reusejp_2058_;
}
else
{
lean_object* v_reuseFailAlloc_2069_; 
v_reuseFailAlloc_2069_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2069_, 0, v___x_2054_);
lean_ctor_set(v_reuseFailAlloc_2069_, 1, v___f_2050_);
lean_ctor_set(v_reuseFailAlloc_2069_, 2, v___f_2057_);
lean_ctor_set(v_reuseFailAlloc_2069_, 3, v___f_2056_);
lean_ctor_set(v_reuseFailAlloc_2069_, 4, v___f_2055_);
v___x_2059_ = v_reuseFailAlloc_2069_;
goto v_reusejp_2058_;
}
v_reusejp_2058_:
{
lean_object* v___x_2061_; 
if (v_isShared_2042_ == 0)
{
lean_ctor_set(v___x_2041_, 1, v___f_2051_);
lean_ctor_set(v___x_2041_, 0, v___x_2059_);
v___x_2061_ = v___x_2041_;
goto v_reusejp_2060_;
}
else
{
lean_object* v_reuseFailAlloc_2068_; 
v_reuseFailAlloc_2068_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2068_, 0, v___x_2059_);
lean_ctor_set(v_reuseFailAlloc_2068_, 1, v___f_2051_);
v___x_2061_ = v_reuseFailAlloc_2068_;
goto v_reusejp_2060_;
}
v_reusejp_2060_:
{
lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___f_2065_; lean_object* v___x_900__overap_2066_; lean_object* v___x_2067_; 
v___x_2062_ = l_StateRefT_x27_instMonad___redArg(v___x_2061_);
v___x_2063_ = lean_box(0);
v___x_2064_ = l_instInhabitedOfMonad___redArg(v___x_2062_, v___x_2063_);
v___f_2065_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2065_, 0, v___x_2064_);
v___x_900__overap_2066_ = lean_panic_fn_borrowed(v___f_2065_, v_msg_2005_);
lean_dec_ref(v___f_2065_);
lean_inc(v___y_2011_);
lean_inc_ref(v___y_2010_);
lean_inc(v___y_2009_);
lean_inc_ref(v___y_2008_);
lean_inc(v___y_2007_);
lean_inc_ref(v___y_2006_);
v___x_2067_ = lean_apply_7(v___x_900__overap_2066_, v___y_2006_, v___y_2007_, v___y_2008_, v___y_2009_, v___y_2010_, v___y_2011_, lean_box(0));
return v___x_2067_;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___boxed(lean_object* v_msg_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_){
_start:
{
lean_object* v_res_2088_; 
v_res_2088_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1(v_msg_2080_, v___y_2081_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_, v___y_2086_);
lean_dec(v___y_2086_);
lean_dec_ref(v___y_2085_);
lean_dec(v___y_2084_);
lean_dec_ref(v___y_2083_);
lean_dec(v___y_2082_);
lean_dec_ref(v___y_2081_);
return v_res_2088_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(lean_object* v___x_2089_, uint8_t v___x_2090_, lean_object* v_derivedValMap_2091_, lean_object* v_x_2092_, lean_object* v_x_2093_){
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
lean_object* v___x_2123_; 
v___x_2123_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2089_, v___x_2090_, v_head_2094_, v_derivedValMap_2091_, v_x_2092_);
lean_dec(v_head_2094_);
v_x_2092_ = v___x_2123_;
v_x_2093_ = v_tail_2095_;
goto _start;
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
lean_object* v___x_2106_; 
v___x_2106_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2089_, v___x_2090_, v_head_2094_, v_derivedValMap_2091_, v___x_2105_);
lean_dec(v_head_2094_);
v_x_2092_ = v___x_2106_;
v_x_2093_ = v_tail_2095_;
goto _start;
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
lean_object* v___x_2113_; 
v___x_2113_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2089_, v___x_2090_, v_head_2094_, v_derivedValMap_2091_, v_x_2092_);
lean_dec(v_head_2094_);
v_x_2092_ = v___x_2113_;
v_x_2093_ = v_tail_2095_;
goto _start;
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
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2(lean_object* v___x_2125_, uint8_t v___x_2126_, lean_object* v_derivedValMap_2127_, lean_object* v_x_2128_, lean_object* v_x_2129_){
_start:
{
if (!lean_is_scalar(v_x_2129_))
{
lean_object* v_head_2130_; lean_object* v_tail_2131_; lean_object* v_cinfo_2151_; lean_object* v_parents_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; uint8_t v___x_2155_; 
v_head_2130_ = lean_ctor_get(v_x_2129_, 0);
lean_inc(v_head_2130_);
v_tail_2131_ = lean_ctor_get(v_x_2129_, 1);
lean_inc(v_tail_2131_);
lean_dec_ref_known(v_x_2129_, 2);
v_cinfo_2151_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2127_, v_head_2130_);
v_parents_2152_ = lean_ctor_get(v_cinfo_2151_, 0);
lean_inc_ref(v_parents_2152_);
lean_dec_ref(v_cinfo_2151_);
v___x_2153_ = lean_unsigned_to_nat(0u);
v___x_2154_ = lean_array_get_size(v_parents_2152_);
v___x_2155_ = lean_nat_dec_lt(v___x_2153_, v___x_2154_);
if (v___x_2155_ == 0)
{
lean_dec_ref(v_parents_2152_);
goto v___jp_2146_;
}
else
{
size_t v___x_2156_; size_t v___x_2157_; uint8_t v___x_2158_; 
v___x_2156_ = ((size_t)0ULL);
v___x_2157_ = lean_usize_of_nat(v___x_2154_);
v___x_2158_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2128_, v_parents_2152_, v___x_2156_, v___x_2157_);
lean_dec_ref(v_parents_2152_);
if (v___x_2158_ == 0)
{
goto v___jp_2146_;
}
else
{
lean_object* v___x_2159_; lean_object* v___x_2160_; 
v___x_2159_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2125_, v___x_2126_, v_head_2130_, v_derivedValMap_2127_, v_x_2128_);
lean_dec(v_head_2130_);
v___x_2160_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2125_, v___x_2126_, v_derivedValMap_2127_, v___x_2159_, v_tail_2131_);
return v___x_2160_;
}
}
v___jp_2132_:
{
lean_object* v_vars_2133_; lean_object* v_borrows_2134_; lean_object* v___x_2136_; uint8_t v_isShared_2137_; uint8_t v_isSharedCheck_2145_; 
v_vars_2133_ = lean_ctor_get(v_x_2128_, 0);
v_borrows_2134_ = lean_ctor_get(v_x_2128_, 1);
v_isSharedCheck_2145_ = !lean_is_exclusive(v_x_2128_);
if (v_isSharedCheck_2145_ == 0)
{
v___x_2136_ = v_x_2128_;
v_isShared_2137_ = v_isSharedCheck_2145_;
goto v_resetjp_2135_;
}
else
{
lean_inc(v_borrows_2134_);
lean_inc(v_vars_2133_);
lean_dec(v_x_2128_);
v___x_2136_ = lean_box(0);
v_isShared_2137_ = v_isSharedCheck_2145_;
goto v_resetjp_2135_;
}
v_resetjp_2135_:
{
lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2141_; 
v___x_2138_ = lean_box(0);
lean_inc(v_head_2130_);
v___x_2139_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2134_, v_head_2130_, v___x_2138_);
if (v_isShared_2137_ == 0)
{
lean_ctor_set(v___x_2136_, 1, v___x_2139_);
v___x_2141_ = v___x_2136_;
goto v_reusejp_2140_;
}
else
{
lean_object* v_reuseFailAlloc_2144_; 
v_reuseFailAlloc_2144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2144_, 0, v_vars_2133_);
lean_ctor_set(v_reuseFailAlloc_2144_, 1, v___x_2139_);
v___x_2141_ = v_reuseFailAlloc_2144_;
goto v_reusejp_2140_;
}
v_reusejp_2140_:
{
lean_object* v___x_2142_; lean_object* v___x_2143_; 
v___x_2142_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2125_, v___x_2126_, v_head_2130_, v_derivedValMap_2127_, v___x_2141_);
lean_dec(v_head_2130_);
v___x_2143_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2125_, v___x_2126_, v_derivedValMap_2127_, v___x_2142_, v_tail_2131_);
return v___x_2143_;
}
}
}
v___jp_2146_:
{
lean_object* v_vars_2147_; uint8_t v___x_2148_; 
v_vars_2147_ = lean_ctor_get(v___x_2125_, 0);
v___x_2148_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2147_, v_head_2130_);
if (v___x_2148_ == 0)
{
goto v___jp_2132_;
}
else
{
if (v___x_2126_ == 0)
{
lean_object* v___x_2149_; lean_object* v___x_2150_; 
v___x_2149_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2125_, v___x_2126_, v_head_2130_, v_derivedValMap_2127_, v_x_2128_);
lean_dec(v_head_2130_);
v___x_2150_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2125_, v___x_2126_, v_derivedValMap_2127_, v___x_2149_, v_tail_2131_);
return v___x_2150_;
}
else
{
goto v___jp_2132_;
}
}
}
}
else
{
return v_x_2128_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(lean_object* v___x_2161_, uint8_t v___x_2162_, lean_object* v_fvarId_2163_, lean_object* v_derivedValMap_2164_, lean_object* v_liveVars_2165_){
_start:
{
lean_object* v___x_2166_; 
v___x_2166_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_derivedValMap_2164_, v_fvarId_2163_);
if (lean_obj_tag(v___x_2166_) == 1)
{
lean_object* v_val_2167_; lean_object* v_children_2168_; lean_object* v___x_2169_; 
v_val_2167_ = lean_ctor_get(v___x_2166_, 0);
lean_inc(v_val_2167_);
lean_dec_ref_known(v___x_2166_, 1);
v_children_2168_ = lean_ctor_get(v_val_2167_, 1);
lean_inc(v_children_2168_);
lean_dec(v_val_2167_);
v___x_2169_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2(v___x_2161_, v___x_2162_, v_derivedValMap_2164_, v_liveVars_2165_, v_children_2168_);
return v___x_2169_;
}
else
{
lean_dec(v___x_2166_);
return v_liveVars_2165_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0___boxed(lean_object* v___x_2170_, lean_object* v___x_2171_, lean_object* v_fvarId_2172_, lean_object* v_derivedValMap_2173_, lean_object* v_liveVars_2174_){
_start:
{
uint8_t v___x_1511__boxed_2175_; lean_object* v_res_2176_; 
v___x_1511__boxed_2175_ = lean_unbox(v___x_2171_);
v_res_2176_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2170_, v___x_1511__boxed_2175_, v_fvarId_2172_, v_derivedValMap_2173_, v_liveVars_2174_);
lean_dec(v_derivedValMap_2173_);
lean_dec(v_fvarId_2172_);
lean_dec_ref(v___x_2170_);
return v_res_2176_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v___x_2177_, lean_object* v___x_2178_, lean_object* v_derivedValMap_2179_, lean_object* v_x_2180_, lean_object* v_x_2181_){
_start:
{
uint8_t v___x_1516__boxed_2182_; lean_object* v_res_2183_; 
v___x_1516__boxed_2182_ = lean_unbox(v___x_2178_);
v_res_2183_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2177_, v___x_1516__boxed_2182_, v_derivedValMap_2179_, v_x_2180_, v_x_2181_);
lean_dec(v_derivedValMap_2179_);
lean_dec_ref(v___x_2177_);
return v_res_2183_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2___boxed(lean_object* v___x_2184_, lean_object* v___x_2185_, lean_object* v_derivedValMap_2186_, lean_object* v_x_2187_, lean_object* v_x_2188_){
_start:
{
uint8_t v___x_1540__boxed_2189_; lean_object* v_res_2190_; 
v___x_1540__boxed_2189_ = lean_unbox(v___x_2185_);
v_res_2190_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2(v___x_2184_, v___x_1540__boxed_2189_, v_derivedValMap_2186_, v_x_2187_, v_x_2188_);
lean_dec(v_derivedValMap_2186_);
lean_dec_ref(v___x_2184_);
return v_res_2190_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(lean_object* v_fvarId_2191_, lean_object* v_a_2192_, lean_object* v_a_2193_){
_start:
{
lean_object* v___x_2195_; lean_object* v_vars_2196_; uint8_t v___x_2197_; 
v___x_2195_ = lean_st_ref_get(v_a_2193_);
v_vars_2196_ = lean_ctor_get(v___x_2195_, 0);
lean_inc_ref(v_vars_2196_);
lean_dec(v___x_2195_);
v___x_2197_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2196_, v_fvarId_2191_);
lean_dec_ref(v_vars_2196_);
if (v___x_2197_ == 0)
{
lean_object* v_derivedValMap_2198_; lean_object* v___x_2199_; lean_object* v_vars_2200_; lean_object* v_borrows_2201_; lean_object* v___x_2203_; uint8_t v_isShared_2204_; uint8_t v_isSharedCheck_2215_; 
v_derivedValMap_2198_ = lean_ctor_get(v_a_2192_, 2);
v___x_2199_ = lean_st_ref_take(v_a_2193_);
v_vars_2200_ = lean_ctor_get(v___x_2199_, 0);
v_borrows_2201_ = lean_ctor_get(v___x_2199_, 1);
v_isSharedCheck_2215_ = !lean_is_exclusive(v___x_2199_);
if (v_isSharedCheck_2215_ == 0)
{
v___x_2203_ = v___x_2199_;
v_isShared_2204_ = v_isSharedCheck_2215_;
goto v_resetjp_2202_;
}
else
{
lean_inc(v_borrows_2201_);
lean_inc(v_vars_2200_);
lean_dec(v___x_2199_);
v___x_2203_ = lean_box(0);
v_isShared_2204_ = v_isSharedCheck_2215_;
goto v_resetjp_2202_;
}
v_resetjp_2202_:
{
lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2208_; 
v___x_2205_ = lean_box(0);
lean_inc(v_fvarId_2191_);
v___x_2206_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_vars_2200_, v_fvarId_2191_, v___x_2205_);
if (v_isShared_2204_ == 0)
{
lean_ctor_set(v___x_2203_, 0, v___x_2206_);
v___x_2208_ = v___x_2203_;
goto v_reusejp_2207_;
}
else
{
lean_object* v_reuseFailAlloc_2214_; 
v_reuseFailAlloc_2214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2214_, 0, v___x_2206_);
lean_ctor_set(v_reuseFailAlloc_2214_, 1, v_borrows_2201_);
v___x_2208_ = v_reuseFailAlloc_2214_;
goto v_reusejp_2207_;
}
v_reusejp_2207_:
{
lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; 
v___x_2209_ = lean_st_ref_put(v_a_2193_, v___x_2208_);
v___x_2210_ = lean_st_ref_take(v_a_2193_);
lean_inc(v___x_2210_);
v___x_2211_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2210_, v___x_2197_, v_fvarId_2191_, v_derivedValMap_2198_, v___x_2210_);
lean_dec(v_fvarId_2191_);
lean_dec(v___x_2210_);
v___x_2212_ = lean_st_ref_put(v_a_2193_, v___x_2211_);
v___x_2213_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2213_, 0, v___x_2205_);
return v___x_2213_;
}
}
}
else
{
lean_object* v___x_2216_; lean_object* v___x_2217_; 
lean_dec(v_fvarId_2191_);
v___x_2216_ = lean_box(0);
v___x_2217_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2217_, 0, v___x_2216_);
return v___x_2217_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg___boxed(lean_object* v_fvarId_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_, lean_object* v_a_2221_){
_start:
{
lean_object* v_res_2222_; 
v_res_2222_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2218_, v_a_2219_, v_a_2220_);
lean_dec(v_a_2220_);
lean_dec_ref(v_a_2219_);
return v_res_2222_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1(void){
_start:
{
lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; 
v___x_2224_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_2225_ = lean_unsigned_to_nat(20u);
v___x_2226_ = lean_unsigned_to_nat(343u);
v___x_2227_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__0));
v___x_2228_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_2229_ = l_mkPanicMessageWithDecl(v___x_2228_, v___x_2227_, v___x_2226_, v___x_2225_, v___x_2224_);
return v___x_2229_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue(lean_object* v_value_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_, lean_object* v_a_2233_, lean_object* v_a_2234_, lean_object* v_a_2235_, lean_object* v_a_2236_){
_start:
{
switch(lean_obj_tag(v_value_2230_))
{
case 4:
{
lean_object* v_fvarId_2238_; lean_object* v_args_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; 
v_fvarId_2238_ = lean_ctor_get(v_value_2230_, 0);
lean_inc(v_fvarId_2238_);
v_args_2239_ = lean_ctor_get(v_value_2230_, 1);
lean_inc_ref(v_args_2239_);
lean_dec_ref_known(v_value_2230_, 2);
v___x_2240_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2238_, v_a_2231_, v_a_2232_);
lean_dec_ref(v___x_2240_);
v___x_2241_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2239_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_, v_a_2235_, v_a_2236_);
lean_dec_ref(v_args_2239_);
return v___x_2241_;
}
case 5:
{
lean_object* v_args_2242_; lean_object* v___x_2243_; 
v_args_2242_ = lean_ctor_get(v_value_2230_, 1);
lean_inc_ref(v_args_2242_);
lean_dec_ref_known(v_value_2230_, 2);
v___x_2243_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2242_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_, v_a_2235_, v_a_2236_);
lean_dec_ref(v_args_2242_);
return v___x_2243_;
}
case 6:
{
lean_object* v_var_2244_; lean_object* v___x_2245_; 
v_var_2244_ = lean_ctor_get(v_value_2230_, 1);
lean_inc(v_var_2244_);
lean_dec_ref_known(v_value_2230_, 2);
v___x_2245_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2244_, v_a_2231_, v_a_2232_);
return v___x_2245_;
}
case 7:
{
lean_object* v_var_2246_; lean_object* v___x_2247_; 
v_var_2246_ = lean_ctor_get(v_value_2230_, 1);
lean_inc(v_var_2246_);
lean_dec_ref_known(v_value_2230_, 2);
v___x_2247_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2246_, v_a_2231_, v_a_2232_);
return v___x_2247_;
}
case 8:
{
lean_object* v_var_2248_; lean_object* v___x_2249_; 
v_var_2248_ = lean_ctor_get(v_value_2230_, 2);
lean_inc(v_var_2248_);
lean_dec_ref_known(v_value_2230_, 3);
v___x_2249_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2248_, v_a_2231_, v_a_2232_);
return v___x_2249_;
}
case 9:
{
lean_object* v_args_2250_; lean_object* v___x_2251_; 
v_args_2250_ = lean_ctor_get(v_value_2230_, 1);
lean_inc_ref(v_args_2250_);
lean_dec_ref_known(v_value_2230_, 2);
v___x_2251_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2250_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_, v_a_2235_, v_a_2236_);
lean_dec_ref(v_args_2250_);
return v___x_2251_;
}
case 10:
{
lean_object* v_args_2252_; lean_object* v___x_2253_; 
v_args_2252_ = lean_ctor_get(v_value_2230_, 1);
lean_inc_ref(v_args_2252_);
lean_dec_ref_known(v_value_2230_, 2);
v___x_2253_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2252_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_, v_a_2235_, v_a_2236_);
lean_dec_ref(v_args_2252_);
return v___x_2253_;
}
case 11:
{
lean_object* v_var_2254_; lean_object* v___x_2255_; 
v_var_2254_ = lean_ctor_get(v_value_2230_, 1);
lean_inc(v_var_2254_);
lean_dec_ref_known(v_value_2230_, 2);
v___x_2255_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2254_, v_a_2231_, v_a_2232_);
return v___x_2255_;
}
case 12:
{
lean_object* v_var_2256_; lean_object* v_args_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; 
v_var_2256_ = lean_ctor_get(v_value_2230_, 0);
lean_inc(v_var_2256_);
v_args_2257_ = lean_ctor_get(v_value_2230_, 2);
lean_inc_ref(v_args_2257_);
lean_dec_ref_known(v_value_2230_, 3);
v___x_2258_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2256_, v_a_2231_, v_a_2232_);
lean_dec_ref(v___x_2258_);
v___x_2259_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2257_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_, v_a_2235_, v_a_2236_);
lean_dec_ref(v_args_2257_);
return v___x_2259_;
}
case 13:
{
lean_object* v_fvarId_2260_; lean_object* v___x_2261_; 
v_fvarId_2260_ = lean_ctor_get(v_value_2230_, 1);
lean_inc(v_fvarId_2260_);
lean_dec_ref_known(v_value_2230_, 2);
v___x_2261_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2260_, v_a_2231_, v_a_2232_);
return v___x_2261_;
}
case 14:
{
lean_object* v_fvarId_2262_; lean_object* v___x_2263_; 
v_fvarId_2262_ = lean_ctor_get(v_value_2230_, 0);
lean_inc(v_fvarId_2262_);
lean_dec_ref_known(v_value_2230_, 1);
v___x_2263_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2262_, v_a_2231_, v_a_2232_);
return v___x_2263_;
}
case 15:
{
lean_object* v___x_2264_; lean_object* v___x_2265_; 
lean_dec_ref_known(v_value_2230_, 1);
v___x_2264_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1);
v___x_2265_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1(v___x_2264_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_, v_a_2235_, v_a_2236_);
return v___x_2265_;
}
default: 
{
lean_object* v___x_2266_; lean_object* v___x_2267_; 
lean_dec(v_value_2230_);
v___x_2266_ = lean_box(0);
v___x_2267_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2267_, 0, v___x_2266_);
return v___x_2267_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___boxed(lean_object* v_value_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_){
_start:
{
lean_object* v_res_2276_; 
v_res_2276_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue(v_value_2268_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_, v_a_2273_, v_a_2274_);
lean_dec(v_a_2274_);
lean_dec_ref(v_a_2273_);
lean_dec(v_a_2272_);
lean_dec_ref(v_a_2271_);
lean_dec(v_a_2270_);
lean_dec_ref(v_a_2269_);
return v_res_2276_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0(lean_object* v_fvarId_2277_, lean_object* v_a_2278_, lean_object* v_a_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_){
_start:
{
lean_object* v___x_2285_; 
v___x_2285_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2277_, v_a_2278_, v_a_2279_);
return v___x_2285_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___boxed(lean_object* v_fvarId_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_){
_start:
{
lean_object* v_res_2294_; 
v_res_2294_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0(v_fvarId_2286_, v_a_2287_, v_a_2288_, v_a_2289_, v_a_2290_, v_a_2291_, v_a_2292_);
lean_dec(v_a_2292_);
lean_dec_ref(v_a_2291_);
lean_dec(v_a_2290_);
lean_dec_ref(v_a_2289_);
lean_dec(v_a_2288_);
lean_dec_ref(v_a_2287_);
return v_res_2294_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg(lean_object* v_fvarId_2295_, lean_object* v_a_2296_){
_start:
{
lean_object* v___x_2298_; lean_object* v_vars_2299_; lean_object* v_borrows_2300_; lean_object* v___x_2302_; uint8_t v_isShared_2303_; uint8_t v_isSharedCheck_2314_; 
v___x_2298_ = lean_st_ref_take(v_a_2296_);
v_vars_2299_ = lean_ctor_get(v___x_2298_, 0);
v_borrows_2300_ = lean_ctor_get(v___x_2298_, 1);
v_isSharedCheck_2314_ = !lean_is_exclusive(v___x_2298_);
if (v_isSharedCheck_2314_ == 0)
{
v___x_2302_ = v___x_2298_;
v_isShared_2303_ = v_isSharedCheck_2314_;
goto v_resetjp_2301_;
}
else
{
lean_inc(v_borrows_2300_);
lean_inc(v_vars_2299_);
lean_dec(v___x_2298_);
v___x_2302_ = lean_box(0);
v_isShared_2303_ = v_isSharedCheck_2314_;
goto v_resetjp_2301_;
}
v_resetjp_2301_:
{
lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v_vars_2307_; lean_object* v_borrows_2308_; lean_object* v___x_2310_; 
v___x_2304_ = lean_box(0);
v___x_2305_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_2306_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
lean_inc(v_fvarId_2295_);
v_vars_2307_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2305_, v___x_2306_, v_vars_2299_, v_fvarId_2295_);
v_borrows_2308_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2305_, v___x_2306_, v_borrows_2300_, v_fvarId_2295_);
if (v_isShared_2303_ == 0)
{
lean_ctor_set(v___x_2302_, 1, v_borrows_2308_);
lean_ctor_set(v___x_2302_, 0, v_vars_2307_);
v___x_2310_ = v___x_2302_;
goto v_reusejp_2309_;
}
else
{
lean_object* v_reuseFailAlloc_2313_; 
v_reuseFailAlloc_2313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2313_, 0, v_vars_2307_);
lean_ctor_set(v_reuseFailAlloc_2313_, 1, v_borrows_2308_);
v___x_2310_ = v_reuseFailAlloc_2313_;
goto v_reusejp_2309_;
}
v_reusejp_2309_:
{
lean_object* v___x_2311_; lean_object* v___x_2312_; 
v___x_2311_ = lean_st_ref_put(v_a_2296_, v___x_2310_);
v___x_2312_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2312_, 0, v___x_2304_);
return v___x_2312_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg___boxed(lean_object* v_fvarId_2315_, lean_object* v_a_2316_, lean_object* v_a_2317_){
_start:
{
lean_object* v_res_2318_; 
v_res_2318_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg(v_fvarId_2315_, v_a_2316_);
lean_dec(v_a_2316_);
return v_res_2318_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar(lean_object* v_fvarId_2319_, lean_object* v_a_2320_, lean_object* v_a_2321_, lean_object* v_a_2322_, lean_object* v_a_2323_, lean_object* v_a_2324_, lean_object* v_a_2325_){
_start:
{
lean_object* v___x_2327_; lean_object* v_vars_2328_; lean_object* v_borrows_2329_; lean_object* v___x_2331_; uint8_t v_isShared_2332_; uint8_t v_isSharedCheck_2343_; 
v___x_2327_ = lean_st_ref_take(v_a_2321_);
v_vars_2328_ = lean_ctor_get(v___x_2327_, 0);
v_borrows_2329_ = lean_ctor_get(v___x_2327_, 1);
v_isSharedCheck_2343_ = !lean_is_exclusive(v___x_2327_);
if (v_isSharedCheck_2343_ == 0)
{
v___x_2331_ = v___x_2327_;
v_isShared_2332_ = v_isSharedCheck_2343_;
goto v_resetjp_2330_;
}
else
{
lean_inc(v_borrows_2329_);
lean_inc(v_vars_2328_);
lean_dec(v___x_2327_);
v___x_2331_ = lean_box(0);
v_isShared_2332_ = v_isSharedCheck_2343_;
goto v_resetjp_2330_;
}
v_resetjp_2330_:
{
lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v_vars_2336_; lean_object* v_borrows_2337_; lean_object* v___x_2339_; 
v___x_2333_ = lean_box(0);
v___x_2334_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_2335_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
lean_inc(v_fvarId_2319_);
v_vars_2336_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2334_, v___x_2335_, v_vars_2328_, v_fvarId_2319_);
v_borrows_2337_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2334_, v___x_2335_, v_borrows_2329_, v_fvarId_2319_);
if (v_isShared_2332_ == 0)
{
lean_ctor_set(v___x_2331_, 1, v_borrows_2337_);
lean_ctor_set(v___x_2331_, 0, v_vars_2336_);
v___x_2339_ = v___x_2331_;
goto v_reusejp_2338_;
}
else
{
lean_object* v_reuseFailAlloc_2342_; 
v_reuseFailAlloc_2342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2342_, 0, v_vars_2336_);
lean_ctor_set(v_reuseFailAlloc_2342_, 1, v_borrows_2337_);
v___x_2339_ = v_reuseFailAlloc_2342_;
goto v_reusejp_2338_;
}
v_reusejp_2338_:
{
lean_object* v___x_2340_; lean_object* v___x_2341_; 
v___x_2340_ = lean_st_ref_put(v_a_2321_, v___x_2339_);
v___x_2341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2341_, 0, v___x_2333_);
return v___x_2341_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___boxed(lean_object* v_fvarId_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_){
_start:
{
lean_object* v_res_2352_; 
v_res_2352_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar(v_fvarId_2344_, v_a_2345_, v_a_2346_, v_a_2347_, v_a_2348_, v_a_2349_, v_a_2350_);
lean_dec(v_a_2350_);
lean_dec_ref(v_a_2349_);
lean_dec(v_a_2348_);
lean_dec_ref(v_a_2347_);
lean_dec(v_a_2346_);
lean_dec_ref(v_a_2345_);
return v_res_2352_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(lean_object* v_liveVars_2353_, lean_object* v_derivedValMap_2354_, lean_object* v_x_2355_, lean_object* v_x_2356_){
_start:
{
if (!lean_is_scalar(v_x_2356_))
{
lean_object* v_head_2357_; lean_object* v_tail_2358_; lean_object* v_cinfo_2377_; lean_object* v_parents_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; uint8_t v___x_2381_; 
v_head_2357_ = lean_ctor_get(v_x_2356_, 0);
lean_inc(v_head_2357_);
v_tail_2358_ = lean_ctor_get(v_x_2356_, 1);
lean_inc(v_tail_2358_);
lean_dec_ref_known(v_x_2356_, 2);
v_cinfo_2377_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2354_, v_head_2357_);
v_parents_2378_ = lean_ctor_get(v_cinfo_2377_, 0);
lean_inc_ref(v_parents_2378_);
lean_dec_ref(v_cinfo_2377_);
v___x_2379_ = lean_unsigned_to_nat(0u);
v___x_2380_ = lean_array_get_size(v_parents_2378_);
v___x_2381_ = lean_nat_dec_lt(v___x_2379_, v___x_2380_);
if (v___x_2381_ == 0)
{
lean_dec_ref(v_parents_2378_);
goto v___jp_2359_;
}
else
{
size_t v___x_2382_; size_t v___x_2383_; uint8_t v___x_2384_; 
v___x_2382_ = ((size_t)0ULL);
v___x_2383_ = lean_usize_of_nat(v___x_2380_);
v___x_2384_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2355_, v_parents_2378_, v___x_2382_, v___x_2383_);
lean_dec_ref(v_parents_2378_);
if (v___x_2384_ == 0)
{
goto v___jp_2359_;
}
else
{
lean_object* v___x_2385_; 
v___x_2385_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2353_, v_head_2357_, v_derivedValMap_2354_, v_x_2355_);
lean_dec(v_head_2357_);
v_x_2355_ = v___x_2385_;
v_x_2356_ = v_tail_2358_;
goto _start;
}
}
v___jp_2359_:
{
lean_object* v_vars_2360_; uint8_t v___x_2361_; 
v_vars_2360_ = lean_ctor_get(v_liveVars_2353_, 0);
v___x_2361_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2360_, v_head_2357_);
if (v___x_2361_ == 0)
{
lean_object* v_vars_2362_; lean_object* v_borrows_2363_; lean_object* v___x_2365_; uint8_t v_isShared_2366_; uint8_t v_isSharedCheck_2374_; 
v_vars_2362_ = lean_ctor_get(v_x_2355_, 0);
v_borrows_2363_ = lean_ctor_get(v_x_2355_, 1);
v_isSharedCheck_2374_ = !lean_is_exclusive(v_x_2355_);
if (v_isSharedCheck_2374_ == 0)
{
v___x_2365_ = v_x_2355_;
v_isShared_2366_ = v_isSharedCheck_2374_;
goto v_resetjp_2364_;
}
else
{
lean_inc(v_borrows_2363_);
lean_inc(v_vars_2362_);
lean_dec(v_x_2355_);
v___x_2365_ = lean_box(0);
v_isShared_2366_ = v_isSharedCheck_2374_;
goto v_resetjp_2364_;
}
v_resetjp_2364_:
{
lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2370_; 
v___x_2367_ = lean_box(0);
lean_inc(v_head_2357_);
v___x_2368_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2363_, v_head_2357_, v___x_2367_);
if (v_isShared_2366_ == 0)
{
lean_ctor_set(v___x_2365_, 1, v___x_2368_);
v___x_2370_ = v___x_2365_;
goto v_reusejp_2369_;
}
else
{
lean_object* v_reuseFailAlloc_2373_; 
v_reuseFailAlloc_2373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2373_, 0, v_vars_2362_);
lean_ctor_set(v_reuseFailAlloc_2373_, 1, v___x_2368_);
v___x_2370_ = v_reuseFailAlloc_2373_;
goto v_reusejp_2369_;
}
v_reusejp_2369_:
{
lean_object* v___x_2371_; 
v___x_2371_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2353_, v_head_2357_, v_derivedValMap_2354_, v___x_2370_);
lean_dec(v_head_2357_);
v_x_2355_ = v___x_2371_;
v_x_2356_ = v_tail_2358_;
goto _start;
}
}
}
else
{
lean_object* v___x_2375_; 
v___x_2375_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2353_, v_head_2357_, v_derivedValMap_2354_, v_x_2355_);
lean_dec(v_head_2357_);
v_x_2355_ = v___x_2375_;
v_x_2356_ = v_tail_2358_;
goto _start;
}
}
}
else
{
return v_x_2355_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0(lean_object* v_liveVars_2387_, lean_object* v_derivedValMap_2388_, lean_object* v_x_2389_, lean_object* v_x_2390_){
_start:
{
if (!lean_is_scalar(v_x_2390_))
{
lean_object* v_head_2391_; lean_object* v_tail_2392_; lean_object* v_cinfo_2411_; lean_object* v_parents_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; uint8_t v___x_2415_; 
v_head_2391_ = lean_ctor_get(v_x_2390_, 0);
lean_inc(v_head_2391_);
v_tail_2392_ = lean_ctor_get(v_x_2390_, 1);
lean_inc(v_tail_2392_);
lean_dec_ref_known(v_x_2390_, 2);
v_cinfo_2411_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2388_, v_head_2391_);
v_parents_2412_ = lean_ctor_get(v_cinfo_2411_, 0);
lean_inc_ref(v_parents_2412_);
lean_dec_ref(v_cinfo_2411_);
v___x_2413_ = lean_unsigned_to_nat(0u);
v___x_2414_ = lean_array_get_size(v_parents_2412_);
v___x_2415_ = lean_nat_dec_lt(v___x_2413_, v___x_2414_);
if (v___x_2415_ == 0)
{
lean_dec_ref(v_parents_2412_);
goto v___jp_2393_;
}
else
{
size_t v___x_2416_; size_t v___x_2417_; uint8_t v___x_2418_; 
v___x_2416_ = ((size_t)0ULL);
v___x_2417_ = lean_usize_of_nat(v___x_2414_);
v___x_2418_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2389_, v_parents_2412_, v___x_2416_, v___x_2417_);
lean_dec_ref(v_parents_2412_);
if (v___x_2418_ == 0)
{
goto v___jp_2393_;
}
else
{
lean_object* v___x_2419_; lean_object* v___x_2420_; 
v___x_2419_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2387_, v_head_2391_, v_derivedValMap_2388_, v_x_2389_);
lean_dec(v_head_2391_);
v___x_2420_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2387_, v_derivedValMap_2388_, v___x_2419_, v_tail_2392_);
return v___x_2420_;
}
}
v___jp_2393_:
{
lean_object* v_vars_2394_; uint8_t v___x_2395_; 
v_vars_2394_ = lean_ctor_get(v_liveVars_2387_, 0);
v___x_2395_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2394_, v_head_2391_);
if (v___x_2395_ == 0)
{
lean_object* v_vars_2396_; lean_object* v_borrows_2397_; lean_object* v___x_2399_; uint8_t v_isShared_2400_; uint8_t v_isSharedCheck_2408_; 
v_vars_2396_ = lean_ctor_get(v_x_2389_, 0);
v_borrows_2397_ = lean_ctor_get(v_x_2389_, 1);
v_isSharedCheck_2408_ = !lean_is_exclusive(v_x_2389_);
if (v_isSharedCheck_2408_ == 0)
{
v___x_2399_ = v_x_2389_;
v_isShared_2400_ = v_isSharedCheck_2408_;
goto v_resetjp_2398_;
}
else
{
lean_inc(v_borrows_2397_);
lean_inc(v_vars_2396_);
lean_dec(v_x_2389_);
v___x_2399_ = lean_box(0);
v_isShared_2400_ = v_isSharedCheck_2408_;
goto v_resetjp_2398_;
}
v_resetjp_2398_:
{
lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2404_; 
v___x_2401_ = lean_box(0);
lean_inc(v_head_2391_);
v___x_2402_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2397_, v_head_2391_, v___x_2401_);
if (v_isShared_2400_ == 0)
{
lean_ctor_set(v___x_2399_, 1, v___x_2402_);
v___x_2404_ = v___x_2399_;
goto v_reusejp_2403_;
}
else
{
lean_object* v_reuseFailAlloc_2407_; 
v_reuseFailAlloc_2407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2407_, 0, v_vars_2396_);
lean_ctor_set(v_reuseFailAlloc_2407_, 1, v___x_2402_);
v___x_2404_ = v_reuseFailAlloc_2407_;
goto v_reusejp_2403_;
}
v_reusejp_2403_:
{
lean_object* v___x_2405_; lean_object* v___x_2406_; 
v___x_2405_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2387_, v_head_2391_, v_derivedValMap_2388_, v___x_2404_);
lean_dec(v_head_2391_);
v___x_2406_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2387_, v_derivedValMap_2388_, v___x_2405_, v_tail_2392_);
return v___x_2406_;
}
}
}
else
{
lean_object* v___x_2409_; lean_object* v___x_2410_; 
v___x_2409_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2387_, v_head_2391_, v_derivedValMap_2388_, v_x_2389_);
lean_dec(v_head_2391_);
v___x_2410_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2387_, v_derivedValMap_2388_, v___x_2409_, v_tail_2392_);
return v___x_2410_;
}
}
}
else
{
return v_x_2389_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(lean_object* v_liveVars_2421_, lean_object* v_fvarId_2422_, lean_object* v_derivedValMap_2423_, lean_object* v_liveVars_2424_){
_start:
{
lean_object* v___x_2425_; 
v___x_2425_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_derivedValMap_2423_, v_fvarId_2422_);
if (lean_obj_tag(v___x_2425_) == 1)
{
lean_object* v_val_2426_; lean_object* v_children_2427_; lean_object* v___x_2428_; 
v_val_2426_ = lean_ctor_get(v___x_2425_, 0);
lean_inc(v_val_2426_);
lean_dec_ref_known(v___x_2425_, 1);
v_children_2427_ = lean_ctor_get(v_val_2426_, 1);
lean_inc(v_children_2427_);
lean_dec(v_val_2426_);
v___x_2428_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0(v_liveVars_2421_, v_derivedValMap_2423_, v_liveVars_2424_, v_children_2427_);
return v___x_2428_;
}
else
{
lean_dec(v___x_2425_);
return v_liveVars_2424_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0___boxed(lean_object* v_liveVars_2429_, lean_object* v_fvarId_2430_, lean_object* v_derivedValMap_2431_, lean_object* v_liveVars_2432_){
_start:
{
lean_object* v_res_2433_; 
v_res_2433_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2429_, v_fvarId_2430_, v_derivedValMap_2431_, v_liveVars_2432_);
lean_dec(v_derivedValMap_2431_);
lean_dec(v_fvarId_2430_);
lean_dec_ref(v_liveVars_2429_);
return v_res_2433_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1___boxed(lean_object* v_liveVars_2434_, lean_object* v_derivedValMap_2435_, lean_object* v_x_2436_, lean_object* v_x_2437_){
_start:
{
lean_object* v_res_2438_; 
v_res_2438_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2434_, v_derivedValMap_2435_, v_x_2436_, v_x_2437_);
lean_dec(v_derivedValMap_2435_);
lean_dec_ref(v_liveVars_2434_);
return v_res_2438_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0___boxed(lean_object* v_liveVars_2439_, lean_object* v_derivedValMap_2440_, lean_object* v_x_2441_, lean_object* v_x_2442_){
_start:
{
lean_object* v_res_2443_; 
v_res_2443_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0(v_liveVars_2439_, v_derivedValMap_2440_, v_x_2441_, v_x_2442_);
lean_dec(v_derivedValMap_2440_);
lean_dec_ref(v_liveVars_2439_);
return v_res_2443_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2(lean_object* v_a_2444_, lean_object* v_liveVars_2445_, lean_object* v_x_2446_, lean_object* v_x_2447_){
_start:
{
if (!lean_is_scalar(v_x_2447_))
{
lean_object* v_key_2448_; lean_object* v_tail_2449_; lean_object* v_derivedValMap_2450_; lean_object* v___x_2451_; 
v_key_2448_ = lean_ctor_get(v_x_2447_, 0);
v_tail_2449_ = lean_ctor_get(v_x_2447_, 2);
v_derivedValMap_2450_ = lean_ctor_get(v_a_2444_, 2);
v___x_2451_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2445_, v_key_2448_, v_derivedValMap_2450_, v_x_2446_);
v_x_2446_ = v___x_2451_;
v_x_2447_ = v_tail_2449_;
goto _start;
}
else
{
return v_x_2446_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2___boxed(lean_object* v_a_2453_, lean_object* v_liveVars_2454_, lean_object* v_x_2455_, lean_object* v_x_2456_){
_start:
{
lean_object* v_res_2457_; 
v_res_2457_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2(v_a_2453_, v_liveVars_2454_, v_x_2455_, v_x_2456_);
lean_dec(v_x_2456_);
lean_dec_ref(v_liveVars_2454_);
lean_dec_ref(v_a_2453_);
return v_res_2457_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1(lean_object* v_a_2458_, lean_object* v_liveVars_2459_, lean_object* v_x_2460_, lean_object* v_x_2461_){
_start:
{
if (!lean_is_scalar(v_x_2461_))
{
lean_object* v_key_2462_; lean_object* v_tail_2463_; lean_object* v_derivedValMap_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; 
v_key_2462_ = lean_ctor_get(v_x_2461_, 0);
v_tail_2463_ = lean_ctor_get(v_x_2461_, 2);
v_derivedValMap_2464_ = lean_ctor_get(v_a_2458_, 2);
v___x_2465_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2459_, v_key_2462_, v_derivedValMap_2464_, v_x_2460_);
v___x_2466_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2(v_a_2458_, v_liveVars_2459_, v___x_2465_, v_tail_2463_);
return v___x_2466_;
}
else
{
return v_x_2460_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1___boxed(lean_object* v_a_2467_, lean_object* v_liveVars_2468_, lean_object* v_x_2469_, lean_object* v_x_2470_){
_start:
{
lean_object* v_res_2471_; 
v_res_2471_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1(v_a_2467_, v_liveVars_2468_, v_x_2469_, v_x_2470_);
lean_dec(v_x_2470_);
lean_dec_ref(v_liveVars_2468_);
lean_dec_ref(v_a_2467_);
return v_res_2471_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(lean_object* v_a_2472_, lean_object* v_liveVars_2473_, lean_object* v_as_2474_, size_t v_i_2475_, size_t v_stop_2476_, lean_object* v_b_2477_){
_start:
{
uint8_t v___x_2478_; 
v___x_2478_ = lean_usize_dec_eq(v_i_2475_, v_stop_2476_);
if (v___x_2478_ == 0)
{
lean_object* v___x_2479_; lean_object* v___x_2480_; size_t v___x_2481_; size_t v___x_2482_; 
v___x_2479_ = lean_array_uget_borrowed(v_as_2474_, v_i_2475_);
v___x_2480_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1(v_a_2472_, v_liveVars_2473_, v_b_2477_, v___x_2479_);
v___x_2481_ = ((size_t)1ULL);
v___x_2482_ = lean_usize_add(v_i_2475_, v___x_2481_);
v_i_2475_ = v___x_2482_;
v_b_2477_ = v___x_2480_;
goto _start;
}
else
{
return v_b_2477_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2___boxed(lean_object* v_a_2484_, lean_object* v_liveVars_2485_, lean_object* v_as_2486_, lean_object* v_i_2487_, lean_object* v_stop_2488_, lean_object* v_b_2489_){
_start:
{
size_t v_i_boxed_2490_; size_t v_stop_boxed_2491_; lean_object* v_res_2492_; 
v_i_boxed_2490_ = lean_unbox_usize(v_i_2487_);
lean_dec(v_i_2487_);
v_stop_boxed_2491_ = lean_unbox_usize(v_stop_2488_);
lean_dec(v_stop_2488_);
v_res_2492_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(v_a_2484_, v_liveVars_2485_, v_as_2486_, v_i_boxed_2490_, v_stop_boxed_2491_, v_b_2489_);
lean_dec_ref(v_as_2486_);
lean_dec_ref(v_liveVars_2485_);
lean_dec_ref(v_a_2484_);
return v_res_2492_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3(lean_object* v_a_2493_, lean_object* v_liveVars_2494_, lean_object* v_x_2495_, lean_object* v_x_2496_){
_start:
{
if (!lean_is_scalar(v_x_2496_))
{
lean_object* v_head_2497_; lean_object* v_tail_2498_; lean_object* v_derivedValMap_2499_; lean_object* v_vars_2500_; lean_object* v_borrows_2501_; lean_object* v___x_2503_; uint8_t v_isShared_2504_; uint8_t v_isSharedCheck_2512_; 
v_head_2497_ = lean_ctor_get(v_x_2496_, 0);
lean_inc(v_head_2497_);
v_tail_2498_ = lean_ctor_get(v_x_2496_, 1);
lean_inc(v_tail_2498_);
lean_dec_ref_known(v_x_2496_, 2);
v_derivedValMap_2499_ = lean_ctor_get(v_a_2493_, 2);
v_vars_2500_ = lean_ctor_get(v_x_2495_, 0);
v_borrows_2501_ = lean_ctor_get(v_x_2495_, 1);
v_isSharedCheck_2512_ = !lean_is_exclusive(v_x_2495_);
if (v_isSharedCheck_2512_ == 0)
{
v___x_2503_ = v_x_2495_;
v_isShared_2504_ = v_isSharedCheck_2512_;
goto v_resetjp_2502_;
}
else
{
lean_inc(v_borrows_2501_);
lean_inc(v_vars_2500_);
lean_dec(v_x_2495_);
v___x_2503_ = lean_box(0);
v_isShared_2504_ = v_isSharedCheck_2512_;
goto v_resetjp_2502_;
}
v_resetjp_2502_:
{
lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2508_; 
v___x_2505_ = lean_box(0);
lean_inc(v_head_2497_);
v___x_2506_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2501_, v_head_2497_, v___x_2505_);
if (v_isShared_2504_ == 0)
{
lean_ctor_set(v___x_2503_, 1, v___x_2506_);
v___x_2508_ = v___x_2503_;
goto v_reusejp_2507_;
}
else
{
lean_object* v_reuseFailAlloc_2511_; 
v_reuseFailAlloc_2511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2511_, 0, v_vars_2500_);
lean_ctor_set(v_reuseFailAlloc_2511_, 1, v___x_2506_);
v___x_2508_ = v_reuseFailAlloc_2511_;
goto v_reusejp_2507_;
}
v_reusejp_2507_:
{
lean_object* v___x_2509_; 
v___x_2509_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2494_, v_head_2497_, v_derivedValMap_2499_, v___x_2508_);
lean_dec(v_head_2497_);
v_x_2495_ = v___x_2509_;
v_x_2496_ = v_tail_2498_;
goto _start;
}
}
}
else
{
return v_x_2495_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3___boxed(lean_object* v_a_2513_, lean_object* v_liveVars_2514_, lean_object* v_x_2515_, lean_object* v_x_2516_){
_start:
{
lean_object* v_res_2517_; 
v_res_2517_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3(v_a_2513_, v_liveVars_2514_, v_x_2515_, v_x_2516_);
lean_dec_ref(v_liveVars_2514_);
lean_dec_ref(v_a_2513_);
return v_res_2517_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(lean_object* v_liveVars_2518_, lean_object* v_a_2519_){
_start:
{
lean_object* v___y_2522_; lean_object* v_unconditionalBorrows_2533_; lean_object* v___x_2534_; lean_object* v_vars_2535_; lean_object* v_buckets_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; uint8_t v___x_2539_; 
v_unconditionalBorrows_2533_ = lean_ctor_get(v_a_2519_, 1);
lean_inc(v_unconditionalBorrows_2533_);
lean_inc_ref(v_liveVars_2518_);
v___x_2534_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3(v_a_2519_, v_liveVars_2518_, v_liveVars_2518_, v_unconditionalBorrows_2533_);
v_vars_2535_ = lean_ctor_get(v_liveVars_2518_, 0);
v_buckets_2536_ = lean_ctor_get(v_vars_2535_, 1);
v___x_2537_ = lean_unsigned_to_nat(0u);
v___x_2538_ = lean_array_get_size(v_buckets_2536_);
v___x_2539_ = lean_nat_dec_lt(v___x_2537_, v___x_2538_);
if (v___x_2539_ == 0)
{
v___y_2522_ = v___x_2534_;
goto v___jp_2521_;
}
else
{
size_t v___x_2540_; size_t v___x_2541_; lean_object* v___x_2542_; 
v___x_2540_ = ((size_t)0ULL);
v___x_2541_ = lean_usize_of_nat(v___x_2538_);
v___x_2542_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(v_a_2519_, v_liveVars_2518_, v_buckets_2536_, v___x_2540_, v___x_2541_, v___x_2534_);
v___y_2522_ = v___x_2542_;
goto v___jp_2521_;
}
v___jp_2521_:
{
lean_object* v_borrows_2523_; lean_object* v_buckets_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; uint8_t v___x_2527_; 
v_borrows_2523_ = lean_ctor_get(v___y_2522_, 1);
v_buckets_2524_ = lean_ctor_get(v_borrows_2523_, 1);
v___x_2525_ = lean_unsigned_to_nat(0u);
v___x_2526_ = lean_array_get_size(v_buckets_2524_);
v___x_2527_ = lean_nat_dec_lt(v___x_2525_, v___x_2526_);
if (v___x_2527_ == 0)
{
lean_object* v___x_2528_; 
lean_dec_ref(v_liveVars_2518_);
v___x_2528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2528_, 0, v___y_2522_);
return v___x_2528_;
}
else
{
size_t v___x_2529_; size_t v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; 
lean_inc_ref(v_buckets_2524_);
v___x_2529_ = ((size_t)0ULL);
v___x_2530_ = lean_usize_of_nat(v___x_2526_);
v___x_2531_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(v_a_2519_, v_liveVars_2518_, v_buckets_2524_, v___x_2529_, v___x_2530_, v___y_2522_);
lean_dec_ref(v_buckets_2524_);
lean_dec_ref(v_liveVars_2518_);
v___x_2532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2532_, 0, v___x_2531_);
return v___x_2532_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg___boxed(lean_object* v_liveVars_2543_, lean_object* v_a_2544_, lean_object* v_a_2545_){
_start:
{
lean_object* v_res_2546_; 
v_res_2546_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v_liveVars_2543_, v_a_2544_);
lean_dec_ref(v_a_2544_);
return v_res_2546_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows(lean_object* v_liveVars_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_, lean_object* v_a_2553_){
_start:
{
lean_object* v___x_2555_; 
v___x_2555_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v_liveVars_2547_, v_a_2548_);
return v___x_2555_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___boxed(lean_object* v_liveVars_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_, lean_object* v_a_2563_){
_start:
{
lean_object* v_res_2564_; 
v_res_2564_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows(v_liveVars_2556_, v_a_2557_, v_a_2558_, v_a_2559_, v_a_2560_, v_a_2561_, v_a_2562_);
lean_dec(v_a_2562_);
lean_dec_ref(v_a_2561_);
lean_dec(v_a_2560_);
lean_dec_ref(v_a_2559_);
lean_dec(v_a_2558_);
lean_dec_ref(v_a_2557_);
return v_res_2564_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg(lean_object* v_a_2565_, lean_object* v_a_2566_){
_start:
{
lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v_a_2570_; lean_object* v___x_2572_; uint8_t v_isShared_2573_; uint8_t v_isSharedCheck_2580_; 
v___x_2568_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_2569_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_2568_, v_a_2565_);
v_a_2570_ = lean_ctor_get(v___x_2569_, 0);
v_isSharedCheck_2580_ = !lean_is_exclusive(v___x_2569_);
if (v_isSharedCheck_2580_ == 0)
{
v___x_2572_ = v___x_2569_;
v_isShared_2573_ = v_isSharedCheck_2580_;
goto v_resetjp_2571_;
}
else
{
lean_inc(v_a_2570_);
lean_dec(v___x_2569_);
v___x_2572_ = lean_box(0);
v_isShared_2573_ = v_isSharedCheck_2580_;
goto v_resetjp_2571_;
}
v_resetjp_2571_:
{
lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v___x_2578_; 
v___x_2574_ = lean_st_ref_take(v_a_2566_);
lean_dec(v___x_2574_);
v___x_2575_ = lean_box(0);
v___x_2576_ = lean_st_ref_put(v_a_2566_, v_a_2570_);
if (v_isShared_2573_ == 0)
{
lean_ctor_set(v___x_2572_, 0, v___x_2575_);
v___x_2578_ = v___x_2572_;
goto v_reusejp_2577_;
}
else
{
lean_object* v_reuseFailAlloc_2579_; 
v_reuseFailAlloc_2579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2579_, 0, v___x_2575_);
v___x_2578_ = v_reuseFailAlloc_2579_;
goto v_reusejp_2577_;
}
v_reusejp_2577_:
{
return v___x_2578_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg___boxed(lean_object* v_a_2581_, lean_object* v_a_2582_, lean_object* v_a_2583_){
_start:
{
lean_object* v_res_2584_; 
v_res_2584_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg(v_a_2581_, v_a_2582_);
lean_dec(v_a_2582_);
lean_dec_ref(v_a_2581_);
return v_res_2584_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars(lean_object* v_a_2585_, lean_object* v_a_2586_, lean_object* v_a_2587_, lean_object* v_a_2588_, lean_object* v_a_2589_, lean_object* v_a_2590_){
_start:
{
lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v_a_2594_; lean_object* v___x_2596_; uint8_t v_isShared_2597_; uint8_t v_isSharedCheck_2604_; 
v___x_2592_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_2593_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_2592_, v_a_2585_);
v_a_2594_ = lean_ctor_get(v___x_2593_, 0);
v_isSharedCheck_2604_ = !lean_is_exclusive(v___x_2593_);
if (v_isSharedCheck_2604_ == 0)
{
v___x_2596_ = v___x_2593_;
v_isShared_2597_ = v_isSharedCheck_2604_;
goto v_resetjp_2595_;
}
else
{
lean_inc(v_a_2594_);
lean_dec(v___x_2593_);
v___x_2596_ = lean_box(0);
v_isShared_2597_ = v_isSharedCheck_2604_;
goto v_resetjp_2595_;
}
v_resetjp_2595_:
{
lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; lean_object* v___x_2602_; 
v___x_2598_ = lean_st_ref_take(v_a_2586_);
lean_dec(v___x_2598_);
v___x_2599_ = lean_box(0);
v___x_2600_ = lean_st_ref_put(v_a_2586_, v_a_2594_);
if (v_isShared_2597_ == 0)
{
lean_ctor_set(v___x_2596_, 0, v___x_2599_);
v___x_2602_ = v___x_2596_;
goto v_reusejp_2601_;
}
else
{
lean_object* v_reuseFailAlloc_2603_; 
v_reuseFailAlloc_2603_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2603_, 0, v___x_2599_);
v___x_2602_ = v_reuseFailAlloc_2603_;
goto v_reusejp_2601_;
}
v_reusejp_2601_:
{
return v___x_2602_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___boxed(lean_object* v_a_2605_, lean_object* v_a_2606_, lean_object* v_a_2607_, lean_object* v_a_2608_, lean_object* v_a_2609_, lean_object* v_a_2610_, lean_object* v_a_2611_){
_start:
{
lean_object* v_res_2612_; 
v_res_2612_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars(v_a_2605_, v_a_2606_, v_a_2607_, v_a_2608_, v_a_2609_, v_a_2610_);
lean_dec(v_a_2610_);
lean_dec_ref(v_a_2609_);
lean_dec(v_a_2608_);
lean_dec_ref(v_a_2607_);
lean_dec(v_a_2606_);
lean_dec_ref(v_a_2605_);
return v_res_2612_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg(lean_object* v_fvarId_2613_, lean_object* v_k_2614_, lean_object* v_n_2615_, lean_object* v_a_2616_){
_start:
{
lean_object* v___x_2618_; uint8_t v___x_2619_; 
v___x_2618_ = lean_unsigned_to_nat(0u);
v___x_2619_ = lean_nat_dec_eq(v_n_2615_, v___x_2618_);
if (v___x_2619_ == 0)
{
lean_object* v_varMap_2620_; lean_object* v___f_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; uint8_t v_isDefiniteRef_2624_; uint8_t v_persistent_2625_; uint8_t v___y_2627_; 
v_varMap_2620_ = lean_ctor_get(v_a_2616_, 3);
v___f_2621_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_2622_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_fvarId_2613_);
lean_inc(v_varMap_2620_);
v___x_2623_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_2621_, v___x_2622_, v_varMap_2620_, v_fvarId_2613_);
v_isDefiniteRef_2624_ = lean_ctor_get_uint8(v___x_2623_, sizeof(void*)*2 + 1);
v_persistent_2625_ = lean_ctor_get_uint8(v___x_2623_, sizeof(void*)*2 + 2);
lean_dec(v___x_2623_);
if (v_isDefiniteRef_2624_ == 0)
{
uint8_t v___x_2630_; 
v___x_2630_ = 1;
v___y_2627_ = v___x_2630_;
goto v___jp_2626_;
}
else
{
v___y_2627_ = v___x_2619_;
goto v___jp_2626_;
}
v___jp_2626_:
{
lean_object* v___x_2628_; lean_object* v___x_2629_; 
v___x_2628_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_2628_, 0, v_fvarId_2613_);
lean_ctor_set(v___x_2628_, 1, v_n_2615_);
lean_ctor_set(v___x_2628_, 2, v_k_2614_);
lean_ctor_set_uint8(v___x_2628_, sizeof(void*)*3, v___y_2627_);
lean_ctor_set_uint8(v___x_2628_, sizeof(void*)*3 + 1, v_persistent_2625_);
v___x_2629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2629_, 0, v___x_2628_);
return v___x_2629_;
}
}
else
{
lean_object* v___x_2631_; 
lean_dec(v_n_2615_);
lean_dec(v_fvarId_2613_);
v___x_2631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2631_, 0, v_k_2614_);
return v___x_2631_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg___boxed(lean_object* v_fvarId_2632_, lean_object* v_k_2633_, lean_object* v_n_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_){
_start:
{
lean_object* v_res_2637_; 
v_res_2637_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg(v_fvarId_2632_, v_k_2633_, v_n_2634_, v_a_2635_);
lean_dec_ref(v_a_2635_);
return v_res_2637_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc(lean_object* v_fvarId_2638_, lean_object* v_k_2639_, lean_object* v_n_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_, lean_object* v_a_2644_, lean_object* v_a_2645_, lean_object* v_a_2646_){
_start:
{
lean_object* v___x_2648_; uint8_t v___x_2649_; 
v___x_2648_ = lean_unsigned_to_nat(0u);
v___x_2649_ = lean_nat_dec_eq(v_n_2640_, v___x_2648_);
if (v___x_2649_ == 0)
{
lean_object* v_varMap_2650_; lean_object* v___f_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; uint8_t v_isDefiniteRef_2654_; uint8_t v_persistent_2655_; uint8_t v___y_2657_; 
v_varMap_2650_ = lean_ctor_get(v_a_2641_, 3);
v___f_2651_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_2652_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_fvarId_2638_);
lean_inc(v_varMap_2650_);
v___x_2653_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_2651_, v___x_2652_, v_varMap_2650_, v_fvarId_2638_);
v_isDefiniteRef_2654_ = lean_ctor_get_uint8(v___x_2653_, sizeof(void*)*2 + 1);
v_persistent_2655_ = lean_ctor_get_uint8(v___x_2653_, sizeof(void*)*2 + 2);
lean_dec(v___x_2653_);
if (v_isDefiniteRef_2654_ == 0)
{
uint8_t v___x_2660_; 
v___x_2660_ = 1;
v___y_2657_ = v___x_2660_;
goto v___jp_2656_;
}
else
{
v___y_2657_ = v___x_2649_;
goto v___jp_2656_;
}
v___jp_2656_:
{
lean_object* v___x_2658_; lean_object* v___x_2659_; 
v___x_2658_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_2658_, 0, v_fvarId_2638_);
lean_ctor_set(v___x_2658_, 1, v_n_2640_);
lean_ctor_set(v___x_2658_, 2, v_k_2639_);
lean_ctor_set_uint8(v___x_2658_, sizeof(void*)*3, v___y_2657_);
lean_ctor_set_uint8(v___x_2658_, sizeof(void*)*3 + 1, v_persistent_2655_);
v___x_2659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2659_, 0, v___x_2658_);
return v___x_2659_;
}
}
else
{
lean_object* v___x_2661_; 
lean_dec(v_n_2640_);
lean_dec(v_fvarId_2638_);
v___x_2661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2661_, 0, v_k_2639_);
return v___x_2661_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___boxed(lean_object* v_fvarId_2662_, lean_object* v_k_2663_, lean_object* v_n_2664_, lean_object* v_a_2665_, lean_object* v_a_2666_, lean_object* v_a_2667_, lean_object* v_a_2668_, lean_object* v_a_2669_, lean_object* v_a_2670_, lean_object* v_a_2671_){
_start:
{
lean_object* v_res_2672_; 
v_res_2672_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc(v_fvarId_2662_, v_k_2663_, v_n_2664_, v_a_2665_, v_a_2666_, v_a_2667_, v_a_2668_, v_a_2669_, v_a_2670_);
lean_dec(v_a_2670_);
lean_dec_ref(v_a_2669_);
lean_dec(v_a_2668_);
lean_dec_ref(v_a_2667_);
lean_dec(v_a_2666_);
lean_dec_ref(v_a_2665_);
return v_res_2672_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0_spec__0(lean_object* v_msg_2673_){
_start:
{
lean_object* v___x_2674_; lean_object* v___x_2675_; 
v___x_2674_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
v___x_2675_ = lean_panic_fn_borrowed(v___x_2674_, v_msg_2673_);
return v___x_2675_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(lean_object* v_t_2676_, lean_object* v_k_2677_){
_start:
{
if (!lean_is_scalar(v_t_2676_))
{
lean_object* v_k_2678_; lean_object* v_v_2679_; lean_object* v_l_2680_; lean_object* v_r_2681_; uint8_t v___x_2682_; 
v_k_2678_ = lean_ctor_get(v_t_2676_, 1);
v_v_2679_ = lean_ctor_get(v_t_2676_, 2);
v_l_2680_ = lean_ctor_get(v_t_2676_, 3);
v_r_2681_ = lean_ctor_get(v_t_2676_, 4);
v___x_2682_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2677_, v_k_2678_);
switch(v___x_2682_)
{
case 0:
{
v_t_2676_ = v_l_2680_;
goto _start;
}
case 1:
{
lean_inc(v_v_2679_);
return v_v_2679_;
}
case 2:
{
v_t_2676_ = v_r_2681_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2685_; lean_object* v___x_2686_; 
v___x_2685_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3);
v___x_2686_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0_spec__0(v___x_2685_);
return v___x_2686_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0___boxed(lean_object* v_t_2687_, lean_object* v_k_2688_){
_start:
{
lean_object* v_res_2689_; 
v_res_2689_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_t_2687_, v_k_2688_);
lean_dec(v_k_2688_);
lean_dec(v_t_2687_);
return v_res_2689_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(lean_object* v_fvarId_2690_, lean_object* v_k_2691_, lean_object* v_a_2692_){
_start:
{
lean_object* v_varMap_2694_; lean_object* v___x_2695_; lean_object* v_ctorInfo_2696_; 
v_varMap_2694_ = lean_ctor_get(v_a_2692_, 3);
v___x_2695_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_2694_, v_fvarId_2690_);
v_ctorInfo_2696_ = lean_ctor_get(v___x_2695_, 1);
lean_inc(v_ctorInfo_2696_);
if (!lean_is_scalar(v_ctorInfo_2696_))
{
uint8_t v_persistent_2707_; lean_object* v_val_2708_; lean_object* v___x_2710_; uint8_t v_isShared_2711_; uint8_t v_isSharedCheck_2722_; 
v_persistent_2707_ = lean_ctor_get_uint8(v___x_2695_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_2695_);
v_val_2708_ = lean_ctor_get(v_ctorInfo_2696_, 0);
v_isSharedCheck_2722_ = !lean_is_exclusive(v_ctorInfo_2696_);
if (v_isSharedCheck_2722_ == 0)
{
v___x_2710_ = v_ctorInfo_2696_;
v_isShared_2711_ = v_isSharedCheck_2722_;
goto v_resetjp_2709_;
}
else
{
lean_inc(v_val_2708_);
lean_dec(v_ctorInfo_2696_);
v___x_2710_ = lean_box(0);
v_isShared_2711_ = v_isSharedCheck_2722_;
goto v_resetjp_2709_;
}
v_resetjp_2709_:
{
uint8_t v___x_2712_; 
v___x_2712_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_val_2708_);
if (v___x_2712_ == 0)
{
lean_object* v___x_2713_; 
lean_del_object(v___x_2710_);
lean_dec(v_val_2708_);
lean_dec(v_fvarId_2690_);
v___x_2713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2713_, 0, v_k_2691_);
return v___x_2713_;
}
else
{
lean_object* v_size_2714_; lean_object* v___x_2715_; uint8_t v___x_2716_; lean_object* v___x_2718_; 
v_size_2714_ = lean_ctor_get(v_val_2708_, 2);
lean_inc(v_size_2714_);
lean_dec(v_val_2708_);
v___x_2715_ = lean_unsigned_to_nat(1u);
v___x_2716_ = 0;
if (v_isShared_2711_ == 0)
{
lean_ctor_set(v___x_2710_, 0, v_size_2714_);
v___x_2718_ = v___x_2710_;
goto v_reusejp_2717_;
}
else
{
lean_object* v_reuseFailAlloc_2721_; 
v_reuseFailAlloc_2721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2721_, 0, v_size_2714_);
v___x_2718_ = v_reuseFailAlloc_2721_;
goto v_reusejp_2717_;
}
v_reusejp_2717_:
{
lean_object* v___x_2719_; lean_object* v___x_2720_; 
v___x_2719_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_2719_, 0, v_fvarId_2690_);
lean_ctor_set(v___x_2719_, 1, v___x_2715_);
lean_ctor_set(v___x_2719_, 2, v___x_2718_);
lean_ctor_set(v___x_2719_, 3, v_k_2691_);
lean_ctor_set_uint8(v___x_2719_, sizeof(void*)*4, v___x_2716_);
lean_ctor_set_uint8(v___x_2719_, sizeof(void*)*4 + 1, v_persistent_2707_);
v___x_2720_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2720_, 0, v___x_2719_);
return v___x_2720_;
}
}
}
}
else
{
uint8_t v_isDefiniteRef_2697_; uint8_t v_persistent_2698_; lean_object* v___x_2699_; uint8_t v___y_2701_; 
v_isDefiniteRef_2697_ = lean_ctor_get_uint8(v___x_2695_, sizeof(void*)*2 + 1);
v_persistent_2698_ = lean_ctor_get_uint8(v___x_2695_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_2695_);
v___x_2699_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_2697_ == 0)
{
uint8_t v___x_2705_; 
v___x_2705_ = 1;
v___y_2701_ = v___x_2705_;
goto v___jp_2700_;
}
else
{
uint8_t v___x_2706_; 
v___x_2706_ = 0;
v___y_2701_ = v___x_2706_;
goto v___jp_2700_;
}
v___jp_2700_:
{
lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; 
v___x_2702_ = lean_box(0);
v___x_2703_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_2703_, 0, v_fvarId_2690_);
lean_ctor_set(v___x_2703_, 1, v___x_2699_);
lean_ctor_set(v___x_2703_, 2, v___x_2702_);
lean_ctor_set(v___x_2703_, 3, v_k_2691_);
lean_ctor_set_uint8(v___x_2703_, sizeof(void*)*4, v___y_2701_);
lean_ctor_set_uint8(v___x_2703_, sizeof(void*)*4 + 1, v_persistent_2698_);
v___x_2704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2704_, 0, v___x_2703_);
return v___x_2704_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg___boxed(lean_object* v_fvarId_2723_, lean_object* v_k_2724_, lean_object* v_a_2725_, lean_object* v_a_2726_){
_start:
{
lean_object* v_res_2727_; 
v_res_2727_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_2723_, v_k_2724_, v_a_2725_);
lean_dec_ref(v_a_2725_);
return v_res_2727_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec(lean_object* v_fvarId_2728_, lean_object* v_k_2729_, lean_object* v_a_2730_, lean_object* v_a_2731_, lean_object* v_a_2732_, lean_object* v_a_2733_, lean_object* v_a_2734_, lean_object* v_a_2735_){
_start:
{
lean_object* v___x_2737_; 
v___x_2737_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_2728_, v_k_2729_, v_a_2730_);
return v___x_2737_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___boxed(lean_object* v_fvarId_2738_, lean_object* v_k_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_, lean_object* v_a_2742_, lean_object* v_a_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_, lean_object* v_a_2746_){
_start:
{
lean_object* v_res_2747_; 
v_res_2747_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec(v_fvarId_2738_, v_k_2739_, v_a_2740_, v_a_2741_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_);
lean_dec(v_a_2745_);
lean_dec_ref(v_a_2744_);
lean_dec(v_a_2743_);
lean_dec_ref(v_a_2742_);
lean_dec(v_a_2741_);
lean_dec_ref(v_a_2740_);
return v_res_2747_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(lean_object* v_x_2748_, lean_object* v_x_2749_){
_start:
{
lean_object* v_snd_2750_; lean_object* v_snd_2751_; uint8_t v___x_2752_; 
v_snd_2750_ = lean_ctor_get(v_x_2748_, 1);
v_snd_2751_ = lean_ctor_get(v_x_2749_, 1);
v___x_2752_ = lean_nat_dec_lt(v_snd_2750_, v_snd_2751_);
return v___x_2752_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0___boxed(lean_object* v_x_2753_, lean_object* v_x_2754_){
_start:
{
uint8_t v_res_2755_; lean_object* v_r_2756_; 
v_res_2755_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(v_x_2753_, v_x_2754_);
lean_dec_ref(v_x_2754_);
lean_dec_ref(v_x_2753_);
v_r_2756_ = lean_box(v_res_2755_);
return v_r_2756_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(lean_object* v_as_2757_, size_t v_lo_2758_, size_t v_hi_2759_, size_t v_i_2760_, size_t v_k_2761_){
_start:
{
uint8_t v___x_2762_; 
v___x_2762_ = lean_usize_dec_lt(v_k_2761_, v_hi_2759_);
if (v___x_2762_ == 0)
{
uint8_t v___x_2763_; 
v___x_2763_ = lean_usize_dec_eq(v_lo_2758_, v_hi_2759_);
if (v___x_2763_ == 0)
{
lean_object* v_as_2764_; uint8_t v___x_2765_; 
v_as_2764_ = lean_array_uswap(v_as_2757_, v_i_2760_, v_hi_2759_);
v___x_2765_ = lean_usize_dec_le(v_hi_2759_, v_i_2760_);
if (v___x_2765_ == 0)
{
lean_object* v___x_2766_; size_t v___x_2767_; size_t v___x_2768_; 
v___x_2766_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_as_2764_, v_lo_2758_, v_i_2760_, v_lo_2758_, v_lo_2758_);
v___x_2767_ = ((size_t)1ULL);
v___x_2768_ = lean_usize_add(v_i_2760_, v___x_2767_);
v_as_2757_ = v___x_2766_;
v_lo_2758_ = v___x_2768_;
v_i_2760_ = v___x_2768_;
v_k_2761_ = v___x_2768_;
goto _start;
}
else
{
return v_as_2764_;
}
}
else
{
return v_as_2757_;
}
}
else
{
lean_object* v___y_2771_; uint8_t v___x_2783_; 
v___x_2783_ = lean_usize_dec_eq(v_k_2761_, v_lo_2758_);
if (v___x_2783_ == 0)
{
v___y_2771_ = v_as_2757_;
goto v___jp_2770_;
}
else
{
size_t v___x_2784_; size_t v___x_2785_; size_t v___x_2786_; size_t v_mid_2787_; lean_object* v___y_2789_; lean_object* v___y_2795_; lean_object* v___x_2800_; lean_object* v___x_2801_; uint8_t v___x_2802_; 
v___x_2784_ = lean_usize_sub(v_hi_2759_, v_lo_2758_);
v___x_2785_ = ((size_t)1ULL);
v___x_2786_ = lean_usize_shift_right(v___x_2784_, v___x_2785_);
v_mid_2787_ = lean_usize_add(v_lo_2758_, v___x_2786_);
v___x_2800_ = lean_array_uget_borrowed(v_as_2757_, v_mid_2787_);
v___x_2801_ = lean_array_uget_borrowed(v_as_2757_, v_lo_2758_);
v___x_2802_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(v___x_2800_, v___x_2801_);
if (v___x_2802_ == 0)
{
v___y_2795_ = v_as_2757_;
goto v___jp_2794_;
}
else
{
lean_object* v___x_2803_; 
v___x_2803_ = lean_array_uswap(v_as_2757_, v_lo_2758_, v_mid_2787_);
v___y_2795_ = v___x_2803_;
goto v___jp_2794_;
}
v___jp_2788_:
{
lean_object* v___x_2790_; lean_object* v___x_2791_; uint8_t v___x_2792_; 
v___x_2790_ = lean_array_uget_borrowed(v___y_2789_, v_mid_2787_);
v___x_2791_ = lean_array_uget_borrowed(v___y_2789_, v_hi_2759_);
v___x_2792_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(v___x_2790_, v___x_2791_);
if (v___x_2792_ == 0)
{
v___y_2771_ = v___y_2789_;
goto v___jp_2770_;
}
else
{
lean_object* v___x_2793_; 
v___x_2793_ = lean_array_uswap(v___y_2789_, v_mid_2787_, v_hi_2759_);
v___y_2771_ = v___x_2793_;
goto v___jp_2770_;
}
}
v___jp_2794_:
{
lean_object* v___x_2796_; lean_object* v___x_2797_; uint8_t v___x_2798_; 
v___x_2796_ = lean_array_uget_borrowed(v___y_2795_, v_hi_2759_);
v___x_2797_ = lean_array_uget_borrowed(v___y_2795_, v_lo_2758_);
v___x_2798_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(v___x_2796_, v___x_2797_);
if (v___x_2798_ == 0)
{
v___y_2789_ = v___y_2795_;
goto v___jp_2788_;
}
else
{
lean_object* v___x_2799_; 
v___x_2799_ = lean_array_uswap(v___y_2795_, v_lo_2758_, v_hi_2759_);
v___y_2789_ = v___x_2799_;
goto v___jp_2788_;
}
}
}
v___jp_2770_:
{
lean_object* v___x_2772_; lean_object* v___x_2773_; uint8_t v___x_2774_; 
v___x_2772_ = lean_array_uget_borrowed(v___y_2771_, v_k_2761_);
v___x_2773_ = lean_array_uget_borrowed(v___y_2771_, v_hi_2759_);
v___x_2774_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(v___x_2772_, v___x_2773_);
if (v___x_2774_ == 0)
{
size_t v___x_2775_; size_t v___x_2776_; 
v___x_2775_ = ((size_t)1ULL);
v___x_2776_ = lean_usize_add(v_k_2761_, v___x_2775_);
v_as_2757_ = v___y_2771_;
v_k_2761_ = v___x_2776_;
goto _start;
}
else
{
lean_object* v___x_2778_; size_t v___x_2779_; size_t v___x_2780_; size_t v___x_2781_; 
v___x_2778_ = lean_array_uswap(v___y_2771_, v_i_2760_, v_k_2761_);
v___x_2779_ = ((size_t)1ULL);
v___x_2780_ = lean_usize_add(v_i_2760_, v___x_2779_);
v___x_2781_ = lean_usize_add(v_k_2761_, v___x_2779_);
v_as_2757_ = v___x_2778_;
v_i_2760_ = v___x_2780_;
v_k_2761_ = v___x_2781_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___boxed(lean_object* v_as_2804_, lean_object* v_lo_2805_, lean_object* v_hi_2806_, lean_object* v_i_2807_, lean_object* v_k_2808_){
_start:
{
size_t v_lo_boxed_2809_; size_t v_hi_boxed_2810_; size_t v_i_boxed_2811_; size_t v_k_boxed_2812_; lean_object* v_res_2813_; 
v_lo_boxed_2809_ = lean_unbox_usize(v_lo_2805_);
lean_dec(v_lo_2805_);
v_hi_boxed_2810_ = lean_unbox_usize(v_hi_2806_);
lean_dec(v_hi_2806_);
v_i_boxed_2811_ = lean_unbox_usize(v_i_2807_);
lean_dec(v_i_2807_);
v_k_boxed_2812_ = lean_unbox_usize(v_k_2808_);
lean_dec(v_k_2808_);
v_res_2813_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_as_2804_, v_lo_boxed_2809_, v_hi_boxed_2810_, v_i_boxed_2811_, v_k_boxed_2812_);
return v_res_2813_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(lean_object* v_altLiveVars_2814_, lean_object* v_a_2815_, lean_object* v_a_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_){
_start:
{
if (!lean_is_scalar(v_a_2815_))
{
lean_object* v_key_2822_; lean_object* v_tail_2823_; lean_object* v_fst_2824_; lean_object* v_snd_2825_; lean_object* v___x_2827_; uint8_t v_isShared_2828_; uint8_t v_isSharedCheck_2876_; 
v_key_2822_ = lean_ctor_get(v_a_2815_, 0);
v_tail_2823_ = lean_ctor_get(v_a_2815_, 2);
v_fst_2824_ = lean_ctor_get(v_a_2816_, 0);
v_snd_2825_ = lean_ctor_get(v_a_2816_, 1);
v_isSharedCheck_2876_ = !lean_is_exclusive(v_a_2816_);
if (v_isSharedCheck_2876_ == 0)
{
v___x_2827_ = v_a_2816_;
v_isShared_2828_ = v_isSharedCheck_2876_;
goto v_resetjp_2826_;
}
else
{
lean_inc(v_snd_2825_);
lean_inc(v_fst_2824_);
lean_dec(v_a_2816_);
v___x_2827_ = lean_box(0);
v_isShared_2828_ = v_isSharedCheck_2876_;
goto v_resetjp_2826_;
}
v_resetjp_2826_:
{
lean_object* v_varMap_2829_; lean_object* v_vars_2830_; lean_object* v_borrows_2831_; lean_object* v___x_2832_; uint8_t v___x_2833_; 
v_varMap_2829_ = lean_ctor_get(v___y_2817_, 3);
v_vars_2830_ = lean_ctor_get(v_altLiveVars_2814_, 0);
v_borrows_2831_ = lean_ctor_get(v_altLiveVars_2814_, 1);
v___x_2832_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_2829_, v_key_2822_);
v___x_2833_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2830_, v_key_2822_);
if (v___x_2833_ == 0)
{
lean_object* v___x_2834_; uint8_t v_isPossibleRef_2840_; 
v___x_2834_ = lean_st_ref_get(v___y_2818_);
v_isPossibleRef_2840_ = lean_ctor_get_uint8(v___x_2832_, sizeof(void*)*2);
if (v_isPossibleRef_2840_ == 0)
{
lean_dec(v___x_2834_);
lean_dec_ref(v___x_2832_);
goto v___jp_2835_;
}
else
{
lean_object* v_idx_2841_; lean_object* v_borrows_2842_; lean_object* v___x_2844_; uint8_t v_isShared_2845_; uint8_t v_isSharedCheck_2853_; 
v_idx_2841_ = lean_ctor_get(v___x_2832_, 0);
lean_inc(v_idx_2841_);
lean_dec_ref(v___x_2832_);
v_borrows_2842_ = lean_ctor_get(v___x_2834_, 1);
v_isSharedCheck_2853_ = !lean_is_exclusive(v___x_2834_);
if (v_isSharedCheck_2853_ == 0)
{
lean_object* v_unused_2854_; 
v_unused_2854_ = lean_ctor_get(v___x_2834_, 0);
lean_dec(v_unused_2854_);
v___x_2844_ = v___x_2834_;
v_isShared_2845_ = v_isSharedCheck_2853_;
goto v_resetjp_2843_;
}
else
{
lean_inc(v_borrows_2842_);
lean_dec(v___x_2834_);
v___x_2844_ = lean_box(0);
v_isShared_2845_ = v_isSharedCheck_2853_;
goto v_resetjp_2843_;
}
v_resetjp_2843_:
{
uint8_t v___x_2846_; 
v___x_2846_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_2842_, v_key_2822_);
lean_dec_ref(v_borrows_2842_);
if (v___x_2846_ == 0)
{
lean_object* v___x_2848_; 
lean_del_object(v___x_2827_);
lean_inc(v_key_2822_);
if (v_isShared_2845_ == 0)
{
lean_ctor_set(v___x_2844_, 1, v_idx_2841_);
lean_ctor_set(v___x_2844_, 0, v_key_2822_);
v___x_2848_ = v___x_2844_;
goto v_reusejp_2847_;
}
else
{
lean_object* v_reuseFailAlloc_2852_; 
v_reuseFailAlloc_2852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2852_, 0, v_key_2822_);
lean_ctor_set(v_reuseFailAlloc_2852_, 1, v_idx_2841_);
v___x_2848_ = v_reuseFailAlloc_2852_;
goto v_reusejp_2847_;
}
v_reusejp_2847_:
{
lean_object* v___x_2849_; lean_object* v___x_2850_; 
v___x_2849_ = lean_array_push(v_snd_2825_, v___x_2848_);
v___x_2850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2850_, 0, v_fst_2824_);
lean_ctor_set(v___x_2850_, 1, v___x_2849_);
v_a_2815_ = v_tail_2823_;
v_a_2816_ = v___x_2850_;
goto _start;
}
}
else
{
lean_del_object(v___x_2844_);
lean_dec(v_idx_2841_);
goto v___jp_2835_;
}
}
}
v___jp_2835_:
{
lean_object* v___x_2837_; 
if (v_isShared_2828_ == 0)
{
v___x_2837_ = v___x_2827_;
goto v_reusejp_2836_;
}
else
{
lean_object* v_reuseFailAlloc_2839_; 
v_reuseFailAlloc_2839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2839_, 0, v_fst_2824_);
lean_ctor_set(v_reuseFailAlloc_2839_, 1, v_snd_2825_);
v___x_2837_ = v_reuseFailAlloc_2839_;
goto v_reusejp_2836_;
}
v_reusejp_2836_:
{
v_a_2815_ = v_tail_2823_;
v_a_2816_ = v___x_2837_;
goto _start;
}
}
}
else
{
lean_object* v___x_2855_; lean_object* v_borrows_2861_; lean_object* v___x_2863_; uint8_t v_isShared_2864_; uint8_t v_isSharedCheck_2874_; 
v___x_2855_ = lean_st_ref_get(v___y_2818_);
v_borrows_2861_ = lean_ctor_get(v___x_2855_, 1);
v_isSharedCheck_2874_ = !lean_is_exclusive(v___x_2855_);
if (v_isSharedCheck_2874_ == 0)
{
lean_object* v_unused_2875_; 
v_unused_2875_ = lean_ctor_get(v___x_2855_, 0);
lean_dec(v_unused_2875_);
v___x_2863_ = v___x_2855_;
v_isShared_2864_ = v_isSharedCheck_2874_;
goto v_resetjp_2862_;
}
else
{
lean_inc(v_borrows_2861_);
lean_dec(v___x_2855_);
v___x_2863_ = lean_box(0);
v_isShared_2864_ = v_isSharedCheck_2874_;
goto v_resetjp_2862_;
}
v___jp_2856_:
{
lean_object* v___x_2858_; 
if (v_isShared_2828_ == 0)
{
v___x_2858_ = v___x_2827_;
goto v_reusejp_2857_;
}
else
{
lean_object* v_reuseFailAlloc_2860_; 
v_reuseFailAlloc_2860_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2860_, 0, v_fst_2824_);
lean_ctor_set(v_reuseFailAlloc_2860_, 1, v_snd_2825_);
v___x_2858_ = v_reuseFailAlloc_2860_;
goto v_reusejp_2857_;
}
v_reusejp_2857_:
{
v_a_2815_ = v_tail_2823_;
v_a_2816_ = v___x_2858_;
goto _start;
}
}
v_resetjp_2862_:
{
uint8_t v___x_2865_; 
v___x_2865_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_2861_, v_key_2822_);
lean_dec_ref(v_borrows_2861_);
if (v___x_2865_ == 0)
{
lean_del_object(v___x_2863_);
lean_dec_ref(v___x_2832_);
goto v___jp_2856_;
}
else
{
uint8_t v___x_2866_; 
v___x_2866_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_2831_, v_key_2822_);
if (v___x_2866_ == 0)
{
lean_object* v_idx_2867_; lean_object* v___x_2869_; 
lean_del_object(v___x_2827_);
v_idx_2867_ = lean_ctor_get(v___x_2832_, 0);
lean_inc(v_idx_2867_);
lean_dec_ref(v___x_2832_);
lean_inc(v_key_2822_);
if (v_isShared_2864_ == 0)
{
lean_ctor_set(v___x_2863_, 1, v_idx_2867_);
lean_ctor_set(v___x_2863_, 0, v_key_2822_);
v___x_2869_ = v___x_2863_;
goto v_reusejp_2868_;
}
else
{
lean_object* v_reuseFailAlloc_2873_; 
v_reuseFailAlloc_2873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2873_, 0, v_key_2822_);
lean_ctor_set(v_reuseFailAlloc_2873_, 1, v_idx_2867_);
v___x_2869_ = v_reuseFailAlloc_2873_;
goto v_reusejp_2868_;
}
v_reusejp_2868_:
{
lean_object* v___x_2870_; lean_object* v___x_2871_; 
v___x_2870_ = lean_array_push(v_fst_2824_, v___x_2869_);
v___x_2871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2871_, 0, v___x_2870_);
lean_ctor_set(v___x_2871_, 1, v_snd_2825_);
v_a_2815_ = v_tail_2823_;
v_a_2816_ = v___x_2871_;
goto _start;
}
}
else
{
lean_del_object(v___x_2863_);
lean_dec_ref(v___x_2832_);
goto v___jp_2856_;
}
}
}
}
}
}
else
{
lean_object* v___x_2820_; lean_object* v___x_2821_; 
v___x_2820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2820_, 0, v_a_2816_);
v___x_2821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2821_, 0, v___x_2820_);
return v___x_2821_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg___boxed(lean_object* v_altLiveVars_2877_, lean_object* v_a_2878_, lean_object* v_a_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_, lean_object* v___y_2882_){
_start:
{
lean_object* v_res_2883_; 
v_res_2883_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(v_altLiveVars_2877_, v_a_2878_, v_a_2879_, v___y_2880_, v___y_2881_);
lean_dec(v___y_2881_);
lean_dec_ref(v___y_2880_);
lean_dec(v_a_2878_);
lean_dec_ref(v_altLiveVars_2877_);
return v_res_2883_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(lean_object* v_altLiveVars_2884_, lean_object* v_as_2885_, size_t v_sz_2886_, size_t v_i_2887_, lean_object* v_b_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_){
_start:
{
uint8_t v___x_2896_; 
v___x_2896_ = lean_usize_dec_lt(v_i_2887_, v_sz_2886_);
if (v___x_2896_ == 0)
{
lean_object* v___x_2897_; 
v___x_2897_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2897_, 0, v_b_2888_);
return v___x_2897_;
}
else
{
lean_object* v_a_2898_; lean_object* v___x_2899_; 
v_a_2898_ = lean_array_uget_borrowed(v_as_2885_, v_i_2887_);
v___x_2899_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(v_altLiveVars_2884_, v_a_2898_, v_b_2888_, v___y_2889_, v___y_2890_);
if (lean_ptr_tag(v___x_2899_) == 0)
{
lean_object* v_a_2900_; lean_object* v___x_2902_; uint8_t v_isShared_2903_; uint8_t v_isSharedCheck_2912_; 
v_a_2900_ = lean_ctor_get(v___x_2899_, 0);
v_isSharedCheck_2912_ = !lean_is_exclusive(v___x_2899_);
if (v_isSharedCheck_2912_ == 0)
{
v___x_2902_ = v___x_2899_;
v_isShared_2903_ = v_isSharedCheck_2912_;
goto v_resetjp_2901_;
}
else
{
lean_inc(v_a_2900_);
lean_dec(v___x_2899_);
v___x_2902_ = lean_box(0);
v_isShared_2903_ = v_isSharedCheck_2912_;
goto v_resetjp_2901_;
}
v_resetjp_2901_:
{
if (lean_obj_tag(v_a_2900_) == 0)
{
lean_object* v_a_2904_; lean_object* v___x_2906_; 
v_a_2904_ = lean_ctor_get(v_a_2900_, 0);
lean_inc(v_a_2904_);
lean_dec_ref_known(v_a_2900_, 1);
if (v_isShared_2903_ == 0)
{
lean_ctor_set(v___x_2902_, 0, v_a_2904_);
v___x_2906_ = v___x_2902_;
goto v_reusejp_2905_;
}
else
{
lean_object* v_reuseFailAlloc_2907_; 
v_reuseFailAlloc_2907_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2907_, 0, v_a_2904_);
v___x_2906_ = v_reuseFailAlloc_2907_;
goto v_reusejp_2905_;
}
v_reusejp_2905_:
{
return v___x_2906_;
}
}
else
{
lean_object* v_a_2908_; size_t v___x_2909_; size_t v___x_2910_; 
lean_del_object(v___x_2902_);
v_a_2908_ = lean_ctor_get(v_a_2900_, 0);
lean_inc(v_a_2908_);
lean_dec_ref_known(v_a_2900_, 1);
v___x_2909_ = ((size_t)1ULL);
v___x_2910_ = lean_usize_add(v_i_2887_, v___x_2909_);
v_i_2887_ = v___x_2910_;
v_b_2888_ = v_a_2908_;
goto _start;
}
}
}
else
{
lean_object* v_a_2913_; lean_object* v___x_2915_; uint8_t v_isShared_2916_; uint8_t v_isSharedCheck_2920_; 
v_a_2913_ = lean_ctor_get(v___x_2899_, 0);
v_isSharedCheck_2920_ = !lean_is_exclusive(v___x_2899_);
if (v_isSharedCheck_2920_ == 0)
{
v___x_2915_ = v___x_2899_;
v_isShared_2916_ = v_isSharedCheck_2920_;
goto v_resetjp_2914_;
}
else
{
lean_inc(v_a_2913_);
lean_dec(v___x_2899_);
v___x_2915_ = lean_box(0);
v_isShared_2916_ = v_isSharedCheck_2920_;
goto v_resetjp_2914_;
}
v_resetjp_2914_:
{
lean_object* v___x_2918_; 
if (v_isShared_2916_ == 0)
{
v___x_2918_ = v___x_2915_;
goto v_reusejp_2917_;
}
else
{
lean_object* v_reuseFailAlloc_2919_; 
v_reuseFailAlloc_2919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2919_, 0, v_a_2913_);
v___x_2918_ = v_reuseFailAlloc_2919_;
goto v_reusejp_2917_;
}
v_reusejp_2917_:
{
return v___x_2918_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1___boxed(lean_object* v_altLiveVars_2921_, lean_object* v_as_2922_, lean_object* v_sz_2923_, lean_object* v_i_2924_, lean_object* v_b_2925_, lean_object* v___y_2926_, lean_object* v___y_2927_, lean_object* v___y_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_){
_start:
{
size_t v_sz_boxed_2933_; size_t v_i_boxed_2934_; lean_object* v_res_2935_; 
v_sz_boxed_2933_ = lean_unbox_usize(v_sz_2923_);
lean_dec(v_sz_2923_);
v_i_boxed_2934_ = lean_unbox_usize(v_i_2924_);
lean_dec(v_i_2924_);
v_res_2935_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(v_altLiveVars_2921_, v_as_2922_, v_sz_boxed_2933_, v_i_boxed_2934_, v_b_2925_, v___y_2926_, v___y_2927_, v___y_2928_, v___y_2929_, v___y_2930_, v___y_2931_);
lean_dec(v___y_2931_);
lean_dec_ref(v___y_2930_);
lean_dec(v___y_2929_);
lean_dec_ref(v___y_2928_);
lean_dec(v___y_2927_);
lean_dec_ref(v___y_2926_);
lean_dec_ref(v_as_2922_);
lean_dec_ref(v_altLiveVars_2921_);
return v_res_2935_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(lean_object* v_as_2936_, size_t v_i_2937_, size_t v_stop_2938_, lean_object* v_b_2939_, lean_object* v___y_2940_){
_start:
{
uint8_t v___x_2942_; 
v___x_2942_ = lean_usize_dec_eq(v_i_2937_, v_stop_2938_);
if (v___x_2942_ == 0)
{
lean_object* v___x_2943_; lean_object* v_fst_2944_; lean_object* v___x_2945_; 
v___x_2943_ = lean_array_uget_borrowed(v_as_2936_, v_i_2937_);
v_fst_2944_ = lean_ctor_get(v___x_2943_, 0);
lean_inc(v_fst_2944_);
v___x_2945_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fst_2944_, v_b_2939_, v___y_2940_);
if (lean_ptr_tag(v___x_2945_) == 0)
{
lean_object* v_a_2946_; size_t v___x_2947_; size_t v___x_2948_; 
v_a_2946_ = lean_ctor_get(v___x_2945_, 0);
lean_inc(v_a_2946_);
lean_dec_ref_known(v___x_2945_, 1);
v___x_2947_ = ((size_t)1ULL);
v___x_2948_ = lean_usize_add(v_i_2937_, v___x_2947_);
v_i_2937_ = v___x_2948_;
v_b_2939_ = v_a_2946_;
goto _start;
}
else
{
return v___x_2945_;
}
}
else
{
lean_object* v___x_2950_; 
v___x_2950_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2950_, 0, v_b_2939_);
return v___x_2950_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg___boxed(lean_object* v_as_2951_, lean_object* v_i_2952_, lean_object* v_stop_2953_, lean_object* v_b_2954_, lean_object* v___y_2955_, lean_object* v___y_2956_){
_start:
{
size_t v_i_boxed_2957_; size_t v_stop_boxed_2958_; lean_object* v_res_2959_; 
v_i_boxed_2957_ = lean_unbox_usize(v_i_2952_);
lean_dec(v_i_2952_);
v_stop_boxed_2958_ = lean_unbox_usize(v_stop_2953_);
lean_dec(v_stop_2953_);
v_res_2959_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(v_as_2951_, v_i_boxed_2957_, v_stop_boxed_2958_, v_b_2954_, v___y_2955_);
lean_dec_ref(v___y_2955_);
lean_dec_ref(v_as_2951_);
return v_res_2959_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(lean_object* v_as_2960_, size_t v_i_2961_, size_t v_stop_2962_, lean_object* v_b_2963_, lean_object* v___y_2964_){
_start:
{
uint8_t v___x_2966_; 
v___x_2966_ = lean_usize_dec_eq(v_i_2961_, v_stop_2962_);
if (v___x_2966_ == 0)
{
lean_object* v___x_2967_; lean_object* v_fst_2968_; lean_object* v_varMap_2969_; lean_object* v___x_2970_; uint8_t v_isDefiniteRef_2971_; uint8_t v_persistent_2972_; lean_object* v___x_2973_; uint8_t v___y_2975_; 
v___x_2967_ = lean_array_uget_borrowed(v_as_2960_, v_i_2961_);
v_fst_2968_ = lean_ctor_get(v___x_2967_, 0);
v_varMap_2969_ = lean_ctor_get(v___y_2964_, 3);
v___x_2970_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_2969_, v_fst_2968_);
v_isDefiniteRef_2971_ = lean_ctor_get_uint8(v___x_2970_, sizeof(void*)*2 + 1);
v_persistent_2972_ = lean_ctor_get_uint8(v___x_2970_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_2970_);
v___x_2973_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_2971_ == 0)
{
uint8_t v___x_2980_; 
v___x_2980_ = 1;
v___y_2975_ = v___x_2980_;
goto v___jp_2974_;
}
else
{
v___y_2975_ = v___x_2966_;
goto v___jp_2974_;
}
v___jp_2974_:
{
lean_object* v___x_2976_; size_t v___x_2977_; size_t v___x_2978_; 
lean_inc(v_fst_2968_);
v___x_2976_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_2976_, 0, v_fst_2968_);
lean_ctor_set(v___x_2976_, 1, v___x_2973_);
lean_ctor_set(v___x_2976_, 2, v_b_2963_);
lean_ctor_set_uint8(v___x_2976_, sizeof(void*)*3, v___y_2975_);
lean_ctor_set_uint8(v___x_2976_, sizeof(void*)*3 + 1, v_persistent_2972_);
v___x_2977_ = ((size_t)1ULL);
v___x_2978_ = lean_usize_add(v_i_2961_, v___x_2977_);
v_i_2961_ = v___x_2978_;
v_b_2963_ = v___x_2976_;
goto _start;
}
}
else
{
lean_object* v___x_2981_; 
v___x_2981_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2981_, 0, v_b_2963_);
return v___x_2981_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg___boxed(lean_object* v_as_2982_, lean_object* v_i_2983_, lean_object* v_stop_2984_, lean_object* v_b_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_){
_start:
{
size_t v_i_boxed_2988_; size_t v_stop_boxed_2989_; lean_object* v_res_2990_; 
v_i_boxed_2988_ = lean_unbox_usize(v_i_2983_);
lean_dec(v_i_2983_);
v_stop_boxed_2989_ = lean_unbox_usize(v_stop_2984_);
lean_dec(v_stop_2984_);
v_res_2990_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(v_as_2982_, v_i_boxed_2988_, v_stop_boxed_2989_, v_b_2985_, v___y_2986_);
lean_dec_ref(v___y_2986_);
lean_dec_ref(v_as_2982_);
return v_res_2990_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(lean_object* v_altLiveVars_2996_, lean_object* v_k_2997_, lean_object* v_a_2998_, lean_object* v_a_2999_, lean_object* v_a_3000_, lean_object* v_a_3001_, lean_object* v_a_3002_, lean_object* v_a_3003_){
_start:
{
lean_object* v___f_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; lean_object* v_vars_3008_; lean_object* v___x_3009_; lean_object* v_buckets_3010_; size_t v_sz_3011_; size_t v___x_3012_; lean_object* v___y_3014_; lean_object* v___y_3015_; lean_object* v___y_3016_; lean_object* v___x_3021_; 
v___f_3005_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__0));
v___x_3006_ = lean_unsigned_to_nat(0u);
v___x_3007_ = lean_st_ref_get(v_a_2999_);
v_vars_3008_ = lean_ctor_get(v___x_3007_, 0);
lean_inc_ref(v_vars_3008_);
lean_dec(v___x_3007_);
v___x_3009_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__2));
v_buckets_3010_ = lean_ctor_get(v_vars_3008_, 1);
lean_inc_ref(v_buckets_3010_);
lean_dec_ref(v_vars_3008_);
v_sz_3011_ = lean_array_size(v_buckets_3010_);
v___x_3012_ = ((size_t)0ULL);
v___x_3021_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(v_altLiveVars_2996_, v_buckets_3010_, v_sz_3011_, v___x_3012_, v___x_3009_, v_a_2998_, v_a_2999_, v_a_3000_, v_a_3001_, v_a_3002_, v_a_3003_);
lean_dec_ref(v_buckets_3010_);
if (lean_ptr_tag(v___x_3021_) == 0)
{
lean_object* v_a_3022_; lean_object* v___x_3024_; uint8_t v_isShared_3025_; uint8_t v_isSharedCheck_3083_; 
v_a_3022_ = lean_ctor_get(v___x_3021_, 0);
v_isSharedCheck_3083_ = !lean_is_exclusive(v___x_3021_);
if (v_isSharedCheck_3083_ == 0)
{
v___x_3024_ = v___x_3021_;
v_isShared_3025_ = v_isSharedCheck_3083_;
goto v_resetjp_3023_;
}
else
{
lean_inc(v_a_3022_);
lean_dec(v___x_3021_);
v___x_3024_ = lean_box(0);
v_isShared_3025_ = v_isSharedCheck_3083_;
goto v_resetjp_3023_;
}
v_resetjp_3023_:
{
lean_object* v_fst_3026_; lean_object* v_snd_3027_; lean_object* v___y_3029_; lean_object* v___y_3030_; lean_object* v___y_3031_; lean_object* v___y_3032_; lean_object* v___y_3033_; lean_object* v___y_3042_; lean_object* v___y_3043_; lean_object* v___y_3044_; lean_object* v___y_3045_; lean_object* v___y_3046_; lean_object* v___x_3048_; lean_object* v___y_3050_; lean_object* v_a_3051_; lean_object* v___y_3057_; lean_object* v___x_3066_; lean_object* v___y_3068_; lean_object* v___y_3069_; uint8_t v___x_3077_; 
v_fst_3026_ = lean_ctor_get(v_a_3022_, 0);
lean_inc(v_fst_3026_);
v_snd_3027_ = lean_ctor_get(v_a_3022_, 1);
lean_inc(v_snd_3027_);
lean_dec(v_a_3022_);
v___x_3048_ = lean_unsigned_to_nat(1u);
v___x_3066_ = lean_array_get_size(v_snd_3027_);
v___x_3077_ = lean_nat_dec_eq(v___x_3066_, v___x_3006_);
if (v___x_3077_ == 0)
{
lean_object* v___x_3078_; lean_object* v___y_3080_; uint8_t v___x_3082_; 
v___x_3078_ = lean_nat_sub(v___x_3066_, v___x_3048_);
v___x_3082_ = lean_nat_dec_le(v___x_3006_, v___x_3078_);
if (v___x_3082_ == 0)
{
lean_inc(v___x_3078_);
v___y_3080_ = v___x_3078_;
goto v___jp_3079_;
}
else
{
v___y_3080_ = v___x_3006_;
goto v___jp_3079_;
}
v___jp_3079_:
{
uint8_t v___x_3081_; 
v___x_3081_ = lean_nat_dec_le(v___y_3080_, v___x_3078_);
if (v___x_3081_ == 0)
{
lean_dec(v___x_3078_);
lean_inc(v___y_3080_);
v___y_3068_ = v___y_3080_;
v___y_3069_ = v___y_3080_;
goto v___jp_3067_;
}
else
{
v___y_3068_ = v___y_3080_;
v___y_3069_ = v___x_3078_;
goto v___jp_3067_;
}
}
}
else
{
v___y_3057_ = v_snd_3027_;
goto v___jp_3056_;
}
v___jp_3028_:
{
size_t v___x_3034_; lean_object* v___x_3035_; uint8_t v___x_3036_; 
v___x_3034_ = lean_usize_of_nat(v___y_3032_);
v___x_3035_ = lean_usize_to_nat(v___x_3034_);
v___x_3036_ = lean_nat_dec_eq(v___x_3035_, v___y_3032_);
lean_dec(v___x_3035_);
if (v___x_3036_ == 0)
{
lean_object* v___x_3037_; 
v___x_3037_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_3005_, v___y_3032_, v_fst_3026_, v___y_3029_, v___y_3033_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3033_);
lean_dec(v___y_3032_);
v___y_3014_ = v___y_3030_;
v___y_3015_ = v___y_3031_;
v___y_3016_ = v___x_3037_;
goto v___jp_3013_;
}
else
{
size_t v_lo_3038_; size_t v_hi_3039_; lean_object* v___x_3040_; 
lean_dec(v___y_3032_);
v_lo_3038_ = lean_usize_of_nat(v___y_3029_);
lean_dec(v___y_3029_);
v_hi_3039_ = lean_usize_of_nat(v___y_3033_);
lean_dec(v___y_3033_);
v___x_3040_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_fst_3026_, v_lo_3038_, v_hi_3039_, v_lo_3038_, v_lo_3038_);
v___y_3014_ = v___y_3030_;
v___y_3015_ = v___y_3031_;
v___y_3016_ = v___x_3040_;
goto v___jp_3013_;
}
}
v___jp_3041_:
{
uint8_t v___x_3047_; 
v___x_3047_ = lean_nat_dec_le(v___y_3046_, v___y_3042_);
if (v___x_3047_ == 0)
{
lean_dec(v___y_3042_);
lean_inc(v___y_3046_);
v___y_3029_ = v___y_3046_;
v___y_3030_ = v___y_3043_;
v___y_3031_ = v___y_3044_;
v___y_3032_ = v___y_3045_;
v___y_3033_ = v___y_3046_;
goto v___jp_3028_;
}
else
{
v___y_3029_ = v___y_3046_;
v___y_3030_ = v___y_3043_;
v___y_3031_ = v___y_3044_;
v___y_3032_ = v___y_3045_;
v___y_3033_ = v___y_3042_;
goto v___jp_3028_;
}
}
v___jp_3049_:
{
lean_object* v___x_3052_; uint8_t v___x_3053_; 
v___x_3052_ = lean_array_get_size(v_fst_3026_);
v___x_3053_ = lean_nat_dec_eq(v___x_3052_, v___x_3006_);
if (v___x_3053_ == 0)
{
lean_object* v___x_3054_; uint8_t v___x_3055_; 
v___x_3054_ = lean_nat_sub(v___x_3052_, v___x_3048_);
v___x_3055_ = lean_nat_dec_le(v___x_3006_, v___x_3054_);
if (v___x_3055_ == 0)
{
lean_inc(v___x_3054_);
v___y_3042_ = v___x_3054_;
v___y_3043_ = v_a_3051_;
v___y_3044_ = v___y_3050_;
v___y_3045_ = v___x_3052_;
v___y_3046_ = v___x_3054_;
goto v___jp_3041_;
}
else
{
v___y_3042_ = v___x_3054_;
v___y_3043_ = v_a_3051_;
v___y_3044_ = v___y_3050_;
v___y_3045_ = v___x_3052_;
v___y_3046_ = v___x_3006_;
goto v___jp_3041_;
}
}
else
{
v___y_3014_ = v_a_3051_;
v___y_3015_ = v___y_3050_;
v___y_3016_ = v_fst_3026_;
goto v___jp_3013_;
}
}
v___jp_3056_:
{
lean_object* v___x_3058_; uint8_t v___x_3059_; 
v___x_3058_ = lean_array_get_size(v___y_3057_);
v___x_3059_ = lean_nat_dec_lt(v___x_3006_, v___x_3058_);
if (v___x_3059_ == 0)
{
lean_object* v___x_3061_; 
lean_dec_ref(v___y_3057_);
lean_inc_ref(v_k_2997_);
if (v_isShared_3025_ == 0)
{
lean_ctor_set(v___x_3024_, 0, v_k_2997_);
v___x_3061_ = v___x_3024_;
goto v_reusejp_3060_;
}
else
{
lean_object* v_reuseFailAlloc_3062_; 
v_reuseFailAlloc_3062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3062_, 0, v_k_2997_);
v___x_3061_ = v_reuseFailAlloc_3062_;
goto v_reusejp_3060_;
}
v_reusejp_3060_:
{
v___y_3050_ = v___x_3061_;
v_a_3051_ = v_k_2997_;
goto v___jp_3049_;
}
}
else
{
size_t v___x_3063_; lean_object* v___x_3064_; 
lean_del_object(v___x_3024_);
v___x_3063_ = lean_usize_of_nat(v___x_3058_);
v___x_3064_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(v___y_3057_, v___x_3012_, v___x_3063_, v_k_2997_, v_a_2998_);
lean_dec_ref(v___y_3057_);
if (lean_ptr_tag(v___x_3064_) == 0)
{
lean_object* v_a_3065_; 
v_a_3065_ = lean_ctor_get(v___x_3064_, 0);
lean_inc(v_a_3065_);
v___y_3050_ = v___x_3064_;
v_a_3051_ = v_a_3065_;
goto v___jp_3049_;
}
else
{
lean_dec(v_fst_3026_);
return v___x_3064_;
}
}
}
v___jp_3067_:
{
size_t v___x_3070_; lean_object* v___x_3071_; uint8_t v___x_3072_; 
v___x_3070_ = lean_usize_of_nat(v___x_3066_);
v___x_3071_ = lean_usize_to_nat(v___x_3070_);
v___x_3072_ = lean_nat_dec_eq(v___x_3071_, v___x_3066_);
lean_dec(v___x_3071_);
if (v___x_3072_ == 0)
{
lean_object* v___x_3073_; 
v___x_3073_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_3005_, v___x_3066_, v_snd_3027_, v___y_3068_, v___y_3069_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3069_);
v___y_3057_ = v___x_3073_;
goto v___jp_3056_;
}
else
{
size_t v_lo_3074_; size_t v_hi_3075_; lean_object* v___x_3076_; 
v_lo_3074_ = lean_usize_of_nat(v___y_3068_);
lean_dec(v___y_3068_);
v_hi_3075_ = lean_usize_of_nat(v___y_3069_);
lean_dec(v___y_3069_);
v___x_3076_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_snd_3027_, v_lo_3074_, v_hi_3075_, v_lo_3074_, v_lo_3074_);
v___y_3057_ = v___x_3076_;
goto v___jp_3056_;
}
}
}
}
else
{
lean_object* v_a_3084_; lean_object* v___x_3086_; uint8_t v_isShared_3087_; uint8_t v_isSharedCheck_3091_; 
lean_dec_ref(v_k_2997_);
v_a_3084_ = lean_ctor_get(v___x_3021_, 0);
v_isSharedCheck_3091_ = !lean_is_exclusive(v___x_3021_);
if (v_isSharedCheck_3091_ == 0)
{
v___x_3086_ = v___x_3021_;
v_isShared_3087_ = v_isSharedCheck_3091_;
goto v_resetjp_3085_;
}
else
{
lean_inc(v_a_3084_);
lean_dec(v___x_3021_);
v___x_3086_ = lean_box(0);
v_isShared_3087_ = v_isSharedCheck_3091_;
goto v_resetjp_3085_;
}
v_resetjp_3085_:
{
lean_object* v___x_3089_; 
if (v_isShared_3087_ == 0)
{
v___x_3089_ = v___x_3086_;
goto v_reusejp_3088_;
}
else
{
lean_object* v_reuseFailAlloc_3090_; 
v_reuseFailAlloc_3090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3090_, 0, v_a_3084_);
v___x_3089_ = v_reuseFailAlloc_3090_;
goto v_reusejp_3088_;
}
v_reusejp_3088_:
{
return v___x_3089_;
}
}
}
v___jp_3013_:
{
lean_object* v___x_3017_; uint8_t v___x_3018_; 
v___x_3017_ = lean_array_get_size(v___y_3016_);
v___x_3018_ = lean_nat_dec_lt(v___x_3006_, v___x_3017_);
if (v___x_3018_ == 0)
{
lean_dec_ref(v___y_3016_);
lean_dec_ref(v___y_3014_);
return v___y_3015_;
}
else
{
size_t v___x_3019_; lean_object* v___x_3020_; 
lean_dec_ref(v___y_3015_);
v___x_3019_ = lean_usize_of_nat(v___x_3017_);
v___x_3020_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(v___y_3016_, v___x_3012_, v___x_3019_, v___y_3014_, v_a_2998_);
lean_dec_ref(v___y_3016_);
return v___x_3020_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___boxed(lean_object* v_altLiveVars_3092_, lean_object* v_k_3093_, lean_object* v_a_3094_, lean_object* v_a_3095_, lean_object* v_a_3096_, lean_object* v_a_3097_, lean_object* v_a_3098_, lean_object* v_a_3099_, lean_object* v_a_3100_){
_start:
{
lean_object* v_res_3101_; 
v_res_3101_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(v_altLiveVars_3092_, v_k_3093_, v_a_3094_, v_a_3095_, v_a_3096_, v_a_3097_, v_a_3098_, v_a_3099_);
lean_dec(v_a_3099_);
lean_dec_ref(v_a_3098_);
lean_dec(v_a_3097_);
lean_dec_ref(v_a_3096_);
lean_dec(v_a_3095_);
lean_dec_ref(v_a_3094_);
lean_dec_ref(v_altLiveVars_3092_);
return v_res_3101_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0(lean_object* v_altLiveVars_3102_, lean_object* v_a_3103_, lean_object* v_a_3104_, lean_object* v___y_3105_, lean_object* v___y_3106_, lean_object* v___y_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_, lean_object* v___y_3110_){
_start:
{
lean_object* v___x_3112_; 
v___x_3112_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(v_altLiveVars_3102_, v_a_3103_, v_a_3104_, v___y_3105_, v___y_3106_);
return v___x_3112_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___boxed(lean_object* v_altLiveVars_3113_, lean_object* v_a_3114_, lean_object* v_a_3115_, lean_object* v___y_3116_, lean_object* v___y_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_){
_start:
{
lean_object* v_res_3123_; 
v_res_3123_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0(v_altLiveVars_3113_, v_a_3114_, v_a_3115_, v___y_3116_, v___y_3117_, v___y_3118_, v___y_3119_, v___y_3120_, v___y_3121_);
lean_dec(v___y_3121_);
lean_dec_ref(v___y_3120_);
lean_dec(v___y_3119_);
lean_dec_ref(v___y_3118_);
lean_dec(v___y_3117_);
lean_dec_ref(v___y_3116_);
lean_dec(v_a_3114_);
lean_dec_ref(v_altLiveVars_3113_);
return v_res_3123_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2(lean_object* v_as_3124_, size_t v_i_3125_, size_t v_stop_3126_, lean_object* v_b_3127_, lean_object* v___y_3128_, lean_object* v___y_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_, lean_object* v___y_3132_, lean_object* v___y_3133_){
_start:
{
lean_object* v___x_3135_; 
v___x_3135_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(v_as_3124_, v_i_3125_, v_stop_3126_, v_b_3127_, v___y_3128_);
return v___x_3135_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___boxed(lean_object* v_as_3136_, lean_object* v_i_3137_, lean_object* v_stop_3138_, lean_object* v_b_3139_, lean_object* v___y_3140_, lean_object* v___y_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_, lean_object* v___y_3144_, lean_object* v___y_3145_, lean_object* v___y_3146_){
_start:
{
size_t v_i_boxed_3147_; size_t v_stop_boxed_3148_; lean_object* v_res_3149_; 
v_i_boxed_3147_ = lean_unbox_usize(v_i_3137_);
lean_dec(v_i_3137_);
v_stop_boxed_3148_ = lean_unbox_usize(v_stop_3138_);
lean_dec(v_stop_3138_);
v_res_3149_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2(v_as_3136_, v_i_boxed_3147_, v_stop_boxed_3148_, v_b_3139_, v___y_3140_, v___y_3141_, v___y_3142_, v___y_3143_, v___y_3144_, v___y_3145_);
lean_dec(v___y_3145_);
lean_dec_ref(v___y_3144_);
lean_dec(v___y_3143_);
lean_dec_ref(v___y_3142_);
lean_dec(v___y_3141_);
lean_dec_ref(v___y_3140_);
lean_dec_ref(v_as_3136_);
return v_res_3149_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3(lean_object* v_n_3150_, lean_object* v_as_3151_, size_t v_lo_3152_, size_t v_hi_3153_, size_t v_i_3154_, size_t v_k_3155_, lean_object* v_hli_3156_, lean_object* v_hik_3157_, lean_object* v_hkh_3158_, lean_object* v_hhn_3159_){
_start:
{
lean_object* v___x_3160_; 
v___x_3160_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_as_3151_, v_lo_3152_, v_hi_3153_, v_i_3154_, v_k_3155_);
return v___x_3160_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___boxed(lean_object* v_n_3161_, lean_object* v_as_3162_, lean_object* v_lo_3163_, lean_object* v_hi_3164_, lean_object* v_i_3165_, lean_object* v_k_3166_, lean_object* v_hli_3167_, lean_object* v_hik_3168_, lean_object* v_hkh_3169_, lean_object* v_hhn_3170_){
_start:
{
size_t v_lo_boxed_3171_; size_t v_hi_boxed_3172_; size_t v_i_boxed_3173_; size_t v_k_boxed_3174_; lean_object* v_res_3175_; 
v_lo_boxed_3171_ = lean_unbox_usize(v_lo_3163_);
lean_dec(v_lo_3163_);
v_hi_boxed_3172_ = lean_unbox_usize(v_hi_3164_);
lean_dec(v_hi_3164_);
v_i_boxed_3173_ = lean_unbox_usize(v_i_3165_);
lean_dec(v_i_3165_);
v_k_boxed_3174_ = lean_unbox_usize(v_k_3166_);
lean_dec(v_k_3166_);
v_res_3175_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3(v_n_3161_, v_as_3162_, v_lo_boxed_3171_, v_hi_boxed_3172_, v_i_boxed_3173_, v_k_boxed_3174_, v_hli_3167_, v_hik_3168_, v_hkh_3169_, v_hhn_3170_);
lean_dec(v_n_3161_);
return v_res_3175_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4(lean_object* v_as_3176_, size_t v_i_3177_, size_t v_stop_3178_, lean_object* v_b_3179_, lean_object* v___y_3180_, lean_object* v___y_3181_, lean_object* v___y_3182_, lean_object* v___y_3183_, lean_object* v___y_3184_, lean_object* v___y_3185_){
_start:
{
lean_object* v___x_3187_; 
v___x_3187_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(v_as_3176_, v_i_3177_, v_stop_3178_, v_b_3179_, v___y_3180_);
return v___x_3187_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___boxed(lean_object* v_as_3188_, lean_object* v_i_3189_, lean_object* v_stop_3190_, lean_object* v_b_3191_, lean_object* v___y_3192_, lean_object* v___y_3193_, lean_object* v___y_3194_, lean_object* v___y_3195_, lean_object* v___y_3196_, lean_object* v___y_3197_, lean_object* v___y_3198_){
_start:
{
size_t v_i_boxed_3199_; size_t v_stop_boxed_3200_; lean_object* v_res_3201_; 
v_i_boxed_3199_ = lean_unbox_usize(v_i_3189_);
lean_dec(v_i_3189_);
v_stop_boxed_3200_ = lean_unbox_usize(v_stop_3190_);
lean_dec(v_stop_3190_);
v_res_3201_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4(v_as_3188_, v_i_boxed_3199_, v_stop_boxed_3200_, v_b_3191_, v___y_3192_, v___y_3193_, v___y_3194_, v___y_3195_, v___y_3196_, v___y_3197_);
lean_dec(v___y_3197_);
lean_dec_ref(v___y_3196_);
lean_dec(v___y_3195_);
lean_dec_ref(v___y_3194_);
lean_dec(v___y_3193_);
lean_dec_ref(v___y_3192_);
lean_dec_ref(v_as_3188_);
return v_res_3201_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(lean_object* v_args_3202_, lean_object* v_x_3203_, lean_object* v_n_3204_, lean_object* v_i_3205_){
_start:
{
lean_object* v_zero_3206_; uint8_t v_isZero_3207_; 
v_zero_3206_ = lean_unsigned_to_nat(0u);
v_isZero_3207_ = lean_nat_dec_eq(v_i_3205_, v_zero_3206_);
if (v_isZero_3207_ == 1)
{
lean_dec(v_i_3205_);
return v_isZero_3207_;
}
else
{
lean_object* v___x_3208_; lean_object* v___x_3209_; lean_object* v___x_3210_; uint8_t v___x_3211_; 
v___x_3208_ = lean_box(0);
v___x_3209_ = lean_nat_sub(v_n_3204_, v_i_3205_);
v___x_3210_ = lean_array_get_borrowed(v___x_3208_, v_args_3202_, v___x_3209_);
lean_dec(v___x_3209_);
v___x_3211_ = l_Lean_Compiler_LCNF_instBEqArg_beq___redArg(v___x_3210_, v_x_3203_);
if (v___x_3211_ == 0)
{
lean_object* v_one_3212_; lean_object* v_n_3213_; 
v_one_3212_ = lean_unsigned_to_nat(1u);
v_n_3213_ = lean_nat_sub(v_i_3205_, v_one_3212_);
lean_dec(v_i_3205_);
v_i_3205_ = v_n_3213_;
goto _start;
}
else
{
lean_dec(v_i_3205_);
return v_isZero_3207_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg___boxed(lean_object* v_args_3215_, lean_object* v_x_3216_, lean_object* v_n_3217_, lean_object* v_i_3218_){
_start:
{
uint8_t v_res_3219_; lean_object* v_r_3220_; 
v_res_3219_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(v_args_3215_, v_x_3216_, v_n_3217_, v_i_3218_);
lean_dec(v_n_3217_);
lean_dec(v_x_3216_);
lean_dec_ref(v_args_3215_);
v_r_3220_ = lean_box(v_res_3219_);
return v_r_3220_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(lean_object* v_args_3221_, lean_object* v_i_3222_){
_start:
{
lean_object* v___x_3223_; lean_object* v_x_3224_; uint8_t v___x_3225_; 
v___x_3223_ = lean_box(0);
v_x_3224_ = lean_array_get_borrowed(v___x_3223_, v_args_3221_, v_i_3222_);
lean_inc(v_i_3222_);
v___x_3225_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(v_args_3221_, v_x_3224_, v_i_3222_, v_i_3222_);
lean_dec(v_i_3222_);
return v___x_3225_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc___boxed(lean_object* v_args_3226_, lean_object* v_i_3227_){
_start:
{
uint8_t v_res_3228_; lean_object* v_r_3229_; 
v_res_3228_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(v_args_3226_, v_i_3227_);
lean_dec_ref(v_args_3226_);
v_r_3229_ = lean_box(v_res_3228_);
return v_r_3229_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0(lean_object* v_args_3230_, lean_object* v_x_3231_, lean_object* v_n_3232_, lean_object* v_i_3233_, lean_object* v_a_3234_){
_start:
{
uint8_t v___x_3235_; 
v___x_3235_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(v_args_3230_, v_x_3231_, v_n_3232_, v_i_3233_);
return v___x_3235_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___boxed(lean_object* v_args_3236_, lean_object* v_x_3237_, lean_object* v_n_3238_, lean_object* v_i_3239_, lean_object* v_a_3240_){
_start:
{
uint8_t v_res_3241_; lean_object* v_r_3242_; 
v_res_3241_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0(v_args_3236_, v_x_3237_, v_n_3238_, v_i_3239_, v_a_3240_);
lean_dec(v_n_3238_);
lean_dec(v_x_3237_);
lean_dec_ref(v_args_3236_);
v_r_3242_ = lean_box(v_res_3241_);
return v_r_3242_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(lean_object* v_args_3243_, lean_object* v_arg_3244_, lean_object* v_consumeParamPred_3245_, lean_object* v_n_3246_, lean_object* v_i_3247_){
_start:
{
lean_object* v_zero_3248_; uint8_t v_isZero_3249_; 
v_zero_3248_ = lean_unsigned_to_nat(0u);
v_isZero_3249_ = lean_nat_dec_eq(v_i_3247_, v_zero_3248_);
if (v_isZero_3249_ == 1)
{
uint8_t v___x_3250_; 
lean_dec(v_i_3247_);
lean_dec_ref(v_consumeParamPred_3245_);
v___x_3250_ = 0;
return v___x_3250_;
}
else
{
lean_object* v_one_3251_; lean_object* v_n_3252_; lean_object* v___x_3253_; lean_object* v_arg_x27_3254_; 
v_one_3251_ = lean_unsigned_to_nat(1u);
v_n_3252_ = lean_nat_sub(v_i_3247_, v_one_3251_);
v___x_3253_ = lean_nat_sub(v_n_3246_, v_i_3247_);
lean_dec(v_i_3247_);
v_arg_x27_3254_ = lean_array_fget_borrowed(v_args_3243_, v___x_3253_);
if (!lean_is_scalar(v_arg_x27_3254_))
{
lean_object* v_fvarId_3256_; uint8_t v___x_3257_; 
v_fvarId_3256_ = lean_ctor_get(v_arg_x27_3254_, 0);
v___x_3257_ = l_Lean_instBEqFVarId_beq(v_arg_3244_, v_fvarId_3256_);
if (v___x_3257_ == 0)
{
lean_dec(v___x_3253_);
v_i_3247_ = v_n_3252_;
goto _start;
}
else
{
lean_object* v___x_3259_; uint8_t v___x_3260_; 
lean_inc_ref(v_consumeParamPred_3245_);
v___x_3259_ = lean_apply_1(v_consumeParamPred_3245_, v___x_3253_);
v___x_3260_ = lean_unbox(v___x_3259_);
if (v___x_3260_ == 0)
{
lean_dec(v_n_3252_);
lean_dec_ref(v_consumeParamPred_3245_);
return v___x_3257_;
}
else
{
v_i_3247_ = v_n_3252_;
goto _start;
}
}
}
else
{
lean_dec(v___x_3253_);
v_i_3247_ = v_n_3252_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg___boxed(lean_object* v_args_3262_, lean_object* v_arg_3263_, lean_object* v_consumeParamPred_3264_, lean_object* v_n_3265_, lean_object* v_i_3266_){
_start:
{
uint8_t v_res_3267_; lean_object* v_r_3268_; 
v_res_3267_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(v_args_3262_, v_arg_3263_, v_consumeParamPred_3264_, v_n_3265_, v_i_3266_);
lean_dec(v_n_3265_);
lean_dec(v_arg_3263_);
lean_dec_ref(v_args_3262_);
v_r_3268_ = lean_box(v_res_3267_);
return v_r_3268_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(lean_object* v_arg_3269_, lean_object* v_args_3270_, lean_object* v_consumeParamPred_3271_){
_start:
{
lean_object* v___x_3272_; uint8_t v___x_3273_; 
v___x_3272_ = lean_array_get_size(v_args_3270_);
v___x_3273_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(v_args_3270_, v_arg_3269_, v_consumeParamPred_3271_, v___x_3272_, v___x_3272_);
return v___x_3273_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux___boxed(lean_object* v_arg_3274_, lean_object* v_args_3275_, lean_object* v_consumeParamPred_3276_){
_start:
{
uint8_t v_res_3277_; lean_object* v_r_3278_; 
v_res_3277_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(v_arg_3274_, v_args_3275_, v_consumeParamPred_3276_);
lean_dec_ref(v_args_3275_);
lean_dec(v_arg_3274_);
v_r_3278_ = lean_box(v_res_3277_);
return v_r_3278_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0(lean_object* v_args_3279_, lean_object* v_arg_3280_, lean_object* v_consumeParamPred_3281_, lean_object* v_n_3282_, lean_object* v_i_3283_, lean_object* v_a_3284_){
_start:
{
uint8_t v___x_3285_; 
v___x_3285_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(v_args_3279_, v_arg_3280_, v_consumeParamPred_3281_, v_n_3282_, v_i_3283_);
return v___x_3285_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___boxed(lean_object* v_args_3286_, lean_object* v_arg_3287_, lean_object* v_consumeParamPred_3288_, lean_object* v_n_3289_, lean_object* v_i_3290_, lean_object* v_a_3291_){
_start:
{
uint8_t v_res_3292_; lean_object* v_r_3293_; 
v_res_3292_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0(v_args_3286_, v_arg_3287_, v_consumeParamPred_3288_, v_n_3289_, v_i_3290_, v_a_3291_);
lean_dec(v_n_3289_);
lean_dec(v_arg_3287_);
lean_dec_ref(v_args_3286_);
v_r_3293_ = lean_box(v_res_3292_);
return v_r_3293_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3294_; 
v___x_3294_ = l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
return v___x_3294_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0(lean_object* v_ps_3295_, lean_object* v_i_3296_){
_start:
{
lean_object* v___x_3297_; lean_object* v___x_3298_; uint8_t v_borrow_3299_; 
v___x_3297_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0);
v___x_3298_ = lean_array_get_borrowed(v___x_3297_, v_ps_3295_, v_i_3296_);
v_borrow_3299_ = lean_ctor_get_uint8(v___x_3298_, sizeof(void*)*3);
if (v_borrow_3299_ == 0)
{
uint8_t v___x_3300_; 
v___x_3300_ = 1;
return v___x_3300_;
}
else
{
uint8_t v___x_3301_; 
v___x_3301_ = 0;
return v___x_3301_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed(lean_object* v_ps_3302_, lean_object* v_i_3303_){
_start:
{
uint8_t v_res_3304_; lean_object* v_r_3305_; 
v_res_3304_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0(v_ps_3302_, v_i_3303_);
lean_dec(v_i_3303_);
lean_dec_ref(v_ps_3302_);
v_r_3305_ = lean_box(v_res_3304_);
return v_r_3305_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(lean_object* v_arg_3306_, lean_object* v_args_3307_, lean_object* v_ps_3308_){
_start:
{
lean_object* v___f_3309_; uint8_t v___x_3310_; 
v___f_3309_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3309_, 0, v_ps_3308_);
v___x_3310_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(v_arg_3306_, v_args_3307_, v___f_3309_);
return v___x_3310_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___boxed(lean_object* v_arg_3311_, lean_object* v_args_3312_, lean_object* v_ps_3313_){
_start:
{
uint8_t v_res_3314_; lean_object* v_r_3315_; 
v_res_3314_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(v_arg_3311_, v_args_3312_, v_ps_3313_);
lean_dec_ref(v_args_3312_);
lean_dec(v_arg_3311_);
v_r_3315_ = lean_box(v_res_3314_);
return v_r_3315_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(lean_object* v_upperBound_3316_, lean_object* v_args_3317_, lean_object* v_arg_3318_, lean_object* v_consumeParamPred_3319_, lean_object* v_a_3320_, lean_object* v_b_3321_){
_start:
{
lean_object* v_a_3323_; uint8_t v___x_3327_; 
v___x_3327_ = lean_nat_dec_lt(v_a_3320_, v_upperBound_3316_);
if (v___x_3327_ == 0)
{
lean_dec(v_a_3320_);
lean_dec_ref(v_consumeParamPred_3319_);
return v_b_3321_;
}
else
{
lean_object* v___x_3328_; 
v___x_3328_ = lean_array_fget_borrowed(v_args_3317_, v_a_3320_);
if (lean_obj_tag(v___x_3328_) == 1)
{
lean_object* v_fvarId_3329_; uint8_t v___x_3330_; 
v_fvarId_3329_ = lean_ctor_get(v___x_3328_, 0);
v___x_3330_ = l_Lean_instBEqFVarId_beq(v_arg_3318_, v_fvarId_3329_);
if (v___x_3330_ == 0)
{
v_a_3323_ = v_b_3321_;
goto v___jp_3322_;
}
else
{
lean_object* v___x_3331_; uint8_t v___x_3332_; 
lean_inc_ref(v_consumeParamPred_3319_);
lean_inc(v_a_3320_);
v___x_3331_ = lean_apply_1(v_consumeParamPred_3319_, v_a_3320_);
v___x_3332_ = lean_unbox(v___x_3331_);
if (v___x_3332_ == 0)
{
v_a_3323_ = v_b_3321_;
goto v___jp_3322_;
}
else
{
lean_object* v___x_3333_; lean_object* v___x_3334_; 
v___x_3333_ = lean_unsigned_to_nat(1u);
v___x_3334_ = lean_nat_add(v_b_3321_, v___x_3333_);
lean_dec(v_b_3321_);
v_a_3323_ = v___x_3334_;
goto v___jp_3322_;
}
}
}
else
{
v_a_3323_ = v_b_3321_;
goto v___jp_3322_;
}
}
v___jp_3322_:
{
lean_object* v___x_3324_; lean_object* v___x_3325_; 
v___x_3324_ = lean_unsigned_to_nat(1u);
v___x_3325_ = lean_nat_add(v_a_3320_, v___x_3324_);
lean_dec(v_a_3320_);
v_a_3320_ = v___x_3325_;
v_b_3321_ = v_a_3323_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg___boxed(lean_object* v_upperBound_3335_, lean_object* v_args_3336_, lean_object* v_arg_3337_, lean_object* v_consumeParamPred_3338_, lean_object* v_a_3339_, lean_object* v_b_3340_){
_start:
{
lean_object* v_res_3341_; 
v_res_3341_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(v_upperBound_3335_, v_args_3336_, v_arg_3337_, v_consumeParamPred_3338_, v_a_3339_, v_b_3340_);
lean_dec(v_arg_3337_);
lean_dec_ref(v_args_3336_);
lean_dec(v_upperBound_3335_);
return v_res_3341_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(lean_object* v_arg_3342_, lean_object* v_args_3343_, lean_object* v_consumeParamPred_3344_){
_start:
{
lean_object* v_num_3345_; lean_object* v___x_3346_; lean_object* v___x_3347_; 
v_num_3345_ = lean_unsigned_to_nat(0u);
v___x_3346_ = lean_array_get_size(v_args_3343_);
v___x_3347_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(v___x_3346_, v_args_3343_, v_arg_3342_, v_consumeParamPred_3344_, v_num_3345_, v_num_3345_);
return v___x_3347_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions___boxed(lean_object* v_arg_3348_, lean_object* v_args_3349_, lean_object* v_consumeParamPred_3350_){
_start:
{
lean_object* v_res_3351_; 
v_res_3351_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(v_arg_3348_, v_args_3349_, v_consumeParamPred_3350_);
lean_dec_ref(v_args_3349_);
lean_dec(v_arg_3348_);
return v_res_3351_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0(lean_object* v_upperBound_3352_, lean_object* v_args_3353_, lean_object* v_arg_3354_, lean_object* v_consumeParamPred_3355_, lean_object* v_inst_3356_, lean_object* v_R_3357_, lean_object* v_a_3358_, lean_object* v_b_3359_, lean_object* v_c_3360_){
_start:
{
lean_object* v___x_3361_; 
v___x_3361_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(v_upperBound_3352_, v_args_3353_, v_arg_3354_, v_consumeParamPred_3355_, v_a_3358_, v_b_3359_);
return v___x_3361_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___boxed(lean_object* v_upperBound_3362_, lean_object* v_args_3363_, lean_object* v_arg_3364_, lean_object* v_consumeParamPred_3365_, lean_object* v_inst_3366_, lean_object* v_R_3367_, lean_object* v_a_3368_, lean_object* v_b_3369_, lean_object* v_c_3370_){
_start:
{
lean_object* v_res_3371_; 
v_res_3371_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0(v_upperBound_3362_, v_args_3363_, v_arg_3364_, v_consumeParamPred_3365_, v_inst_3366_, v_R_3367_, v_a_3368_, v_b_3369_, v_c_3370_);
lean_dec(v_arg_3364_);
lean_dec_ref(v_args_3363_);
lean_dec(v_upperBound_3362_);
return v_res_3371_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(lean_object* v_fvarId_3372_, lean_object* v_b_3373_, uint8_t v___x_3374_, lean_object* v_numIncs_3375_, lean_object* v___y_3376_, lean_object* v___y_3377_, lean_object* v___y_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_){
_start:
{
lean_object* v_a_3384_; lean_object* v___x_3387_; uint8_t v___x_3388_; 
v___x_3387_ = lean_unsigned_to_nat(0u);
v___x_3388_ = lean_nat_dec_eq(v_numIncs_3375_, v___x_3387_);
if (v___x_3388_ == 0)
{
lean_object* v_varMap_3389_; lean_object* v___x_3390_; uint8_t v_isDefiniteRef_3391_; uint8_t v_persistent_3392_; uint8_t v___y_3394_; 
v_varMap_3389_ = lean_ctor_get(v___y_3376_, 3);
v___x_3390_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3389_, v_fvarId_3372_);
v_isDefiniteRef_3391_ = lean_ctor_get_uint8(v___x_3390_, sizeof(void*)*2 + 1);
v_persistent_3392_ = lean_ctor_get_uint8(v___x_3390_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_3390_);
if (v_isDefiniteRef_3391_ == 0)
{
v___y_3394_ = v___x_3374_;
goto v___jp_3393_;
}
else
{
v___y_3394_ = v___x_3388_;
goto v___jp_3393_;
}
v___jp_3393_:
{
lean_object* v___x_3395_; 
v___x_3395_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_3395_, 0, v_fvarId_3372_);
lean_ctor_set(v___x_3395_, 1, v_numIncs_3375_);
lean_ctor_set(v___x_3395_, 2, v_b_3373_);
lean_ctor_set_uint8(v___x_3395_, sizeof(void*)*3, v___y_3394_);
lean_ctor_set_uint8(v___x_3395_, sizeof(void*)*3 + 1, v_persistent_3392_);
v_a_3384_ = v___x_3395_;
goto v___jp_3383_;
}
}
else
{
lean_dec(v_numIncs_3375_);
lean_dec(v_fvarId_3372_);
v_a_3384_ = v_b_3373_;
goto v___jp_3383_;
}
v___jp_3383_:
{
lean_object* v___x_3385_; lean_object* v___x_3386_; 
v___x_3385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3385_, 0, v_a_3384_);
v___x_3386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3386_, 0, v___x_3385_);
return v___x_3386_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0___boxed(lean_object* v_fvarId_3396_, lean_object* v_b_3397_, lean_object* v___x_3398_, lean_object* v_numIncs_3399_, lean_object* v___y_3400_, lean_object* v___y_3401_, lean_object* v___y_3402_, lean_object* v___y_3403_, lean_object* v___y_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_){
_start:
{
uint8_t v___x_6142__boxed_3407_; lean_object* v_res_3408_; 
v___x_6142__boxed_3407_ = lean_unbox(v___x_3398_);
v_res_3408_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(v_fvarId_3396_, v_b_3397_, v___x_6142__boxed_3407_, v_numIncs_3399_, v___y_3400_, v___y_3401_, v___y_3402_, v___y_3403_, v___y_3404_, v___y_3405_);
lean_dec(v___y_3405_);
lean_dec_ref(v___y_3404_);
lean_dec(v___y_3403_);
lean_dec_ref(v___y_3402_);
lean_dec(v___y_3401_);
lean_dec_ref(v___y_3400_);
return v_res_3408_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(lean_object* v_upperBound_3409_, lean_object* v_args_3410_, lean_object* v_consumeParamPred_3411_, lean_object* v_a_3412_, lean_object* v_b_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_){
_start:
{
lean_object* v_a_3422_; lean_object* v___y_3427_; uint8_t v___x_3446_; 
v___x_3446_ = lean_nat_dec_lt(v_a_3412_, v_upperBound_3409_);
if (v___x_3446_ == 0)
{
lean_object* v___x_3447_; 
lean_dec(v_a_3412_);
lean_dec_ref(v_consumeParamPred_3411_);
v___x_3447_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3447_, 0, v_b_3413_);
return v___x_3447_;
}
else
{
lean_object* v___x_3448_; 
v___x_3448_ = lean_array_fget_borrowed(v_args_3410_, v_a_3412_);
if (lean_obj_tag(v___x_3448_) == 1)
{
lean_object* v_fvarId_3449_; lean_object* v_varMap_3450_; lean_object* v___x_3451_; uint8_t v_isPossibleRef_3452_; 
v_fvarId_3449_ = lean_ctor_get(v___x_3448_, 0);
v_varMap_3450_ = lean_ctor_get(v___y_3414_, 3);
v___x_3451_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3450_, v_fvarId_3449_);
v_isPossibleRef_3452_ = lean_ctor_get_uint8(v___x_3451_, sizeof(void*)*2);
lean_dec_ref(v___x_3451_);
if (v_isPossibleRef_3452_ == 0)
{
v_a_3422_ = v_b_3413_;
goto v___jp_3421_;
}
else
{
uint8_t v___x_3453_; 
lean_inc(v_a_3412_);
v___x_3453_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(v_args_3410_, v_a_3412_);
if (v___x_3453_ == 0)
{
v_a_3422_ = v_b_3413_;
goto v___jp_3421_;
}
else
{
lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v_vars_3456_; uint8_t v___x_3457_; lean_object* v___x_3458_; 
lean_inc_ref(v_consumeParamPred_3411_);
v___x_3454_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(v_fvarId_3449_, v_args_3410_, v_consumeParamPred_3411_);
v___x_3455_ = lean_st_ref_get(v___y_3415_);
v_vars_3456_ = lean_ctor_get(v___x_3455_, 0);
lean_inc_ref(v_vars_3456_);
lean_dec(v___x_3455_);
v___x_3457_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_3456_, v_fvarId_3449_);
lean_dec_ref(v_vars_3456_);
v___x_3458_ = lean_st_ref_get(v___y_3415_);
if (v___x_3457_ == 0)
{
lean_object* v_borrows_3461_; uint8_t v___x_3462_; 
v_borrows_3461_ = lean_ctor_get(v___x_3458_, 1);
lean_inc_ref(v_borrows_3461_);
lean_dec(v___x_3458_);
v___x_3462_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_3461_, v_fvarId_3449_);
lean_dec_ref(v_borrows_3461_);
if (v___x_3462_ == 0)
{
uint8_t v___x_3463_; 
lean_inc_ref(v_consumeParamPred_3411_);
v___x_3463_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(v_fvarId_3449_, v_args_3410_, v_consumeParamPred_3411_);
if (v___x_3463_ == 0)
{
lean_object* v___x_3464_; lean_object* v___x_3465_; lean_object* v___x_3466_; 
v___x_3464_ = lean_unsigned_to_nat(1u);
v___x_3465_ = lean_nat_sub(v___x_3454_, v___x_3464_);
lean_dec(v___x_3454_);
lean_inc(v_fvarId_3449_);
v___x_3466_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(v_fvarId_3449_, v_b_3413_, v___x_3446_, v___x_3465_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_, v___y_3419_);
v___y_3427_ = v___x_3466_;
goto v___jp_3426_;
}
else
{
goto v___jp_3459_;
}
}
else
{
goto v___jp_3459_;
}
}
else
{
lean_dec(v___x_3458_);
goto v___jp_3459_;
}
v___jp_3459_:
{
lean_object* v___x_3460_; 
lean_inc(v_fvarId_3449_);
v___x_3460_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(v_fvarId_3449_, v_b_3413_, v___x_3446_, v___x_3454_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_, v___y_3419_);
v___y_3427_ = v___x_3460_;
goto v___jp_3426_;
}
}
}
}
else
{
v_a_3422_ = v_b_3413_;
goto v___jp_3421_;
}
}
v___jp_3421_:
{
lean_object* v___x_3423_; lean_object* v___x_3424_; 
v___x_3423_ = lean_unsigned_to_nat(1u);
v___x_3424_ = lean_nat_add(v_a_3412_, v___x_3423_);
lean_dec(v_a_3412_);
v_a_3412_ = v___x_3424_;
v_b_3413_ = v_a_3422_;
goto _start;
}
v___jp_3426_:
{
if (lean_ptr_tag(v___y_3427_) == 0)
{
lean_object* v_a_3428_; lean_object* v___x_3430_; uint8_t v_isShared_3431_; uint8_t v_isSharedCheck_3437_; 
v_a_3428_ = lean_ctor_get(v___y_3427_, 0);
v_isSharedCheck_3437_ = !lean_is_exclusive(v___y_3427_);
if (v_isSharedCheck_3437_ == 0)
{
v___x_3430_ = v___y_3427_;
v_isShared_3431_ = v_isSharedCheck_3437_;
goto v_resetjp_3429_;
}
else
{
lean_inc(v_a_3428_);
lean_dec(v___y_3427_);
v___x_3430_ = lean_box(0);
v_isShared_3431_ = v_isSharedCheck_3437_;
goto v_resetjp_3429_;
}
v_resetjp_3429_:
{
if (lean_obj_tag(v_a_3428_) == 0)
{
lean_object* v_a_3432_; lean_object* v___x_3434_; 
lean_dec(v_a_3412_);
lean_dec_ref(v_consumeParamPred_3411_);
v_a_3432_ = lean_ctor_get(v_a_3428_, 0);
lean_inc(v_a_3432_);
lean_dec_ref_known(v_a_3428_, 1);
if (v_isShared_3431_ == 0)
{
lean_ctor_set(v___x_3430_, 0, v_a_3432_);
v___x_3434_ = v___x_3430_;
goto v_reusejp_3433_;
}
else
{
lean_object* v_reuseFailAlloc_3435_; 
v_reuseFailAlloc_3435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3435_, 0, v_a_3432_);
v___x_3434_ = v_reuseFailAlloc_3435_;
goto v_reusejp_3433_;
}
v_reusejp_3433_:
{
return v___x_3434_;
}
}
else
{
lean_object* v_a_3436_; 
lean_del_object(v___x_3430_);
v_a_3436_ = lean_ctor_get(v_a_3428_, 0);
lean_inc(v_a_3436_);
lean_dec_ref_known(v_a_3428_, 1);
v_a_3422_ = v_a_3436_;
goto v___jp_3421_;
}
}
}
else
{
lean_object* v_a_3438_; lean_object* v___x_3440_; uint8_t v_isShared_3441_; uint8_t v_isSharedCheck_3445_; 
lean_dec(v_a_3412_);
lean_dec_ref(v_consumeParamPred_3411_);
v_a_3438_ = lean_ctor_get(v___y_3427_, 0);
v_isSharedCheck_3445_ = !lean_is_exclusive(v___y_3427_);
if (v_isSharedCheck_3445_ == 0)
{
v___x_3440_ = v___y_3427_;
v_isShared_3441_ = v_isSharedCheck_3445_;
goto v_resetjp_3439_;
}
else
{
lean_inc(v_a_3438_);
lean_dec(v___y_3427_);
v___x_3440_ = lean_box(0);
v_isShared_3441_ = v_isSharedCheck_3445_;
goto v_resetjp_3439_;
}
v_resetjp_3439_:
{
lean_object* v___x_3443_; 
if (v_isShared_3441_ == 0)
{
v___x_3443_ = v___x_3440_;
goto v_reusejp_3442_;
}
else
{
lean_object* v_reuseFailAlloc_3444_; 
v_reuseFailAlloc_3444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3444_, 0, v_a_3438_);
v___x_3443_ = v_reuseFailAlloc_3444_;
goto v_reusejp_3442_;
}
v_reusejp_3442_:
{
return v___x_3443_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___boxed(lean_object* v_upperBound_3467_, lean_object* v_args_3468_, lean_object* v_consumeParamPred_3469_, lean_object* v_a_3470_, lean_object* v_b_3471_, lean_object* v___y_3472_, lean_object* v___y_3473_, lean_object* v___y_3474_, lean_object* v___y_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_){
_start:
{
lean_object* v_res_3479_; 
v_res_3479_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(v_upperBound_3467_, v_args_3468_, v_consumeParamPred_3469_, v_a_3470_, v_b_3471_, v___y_3472_, v___y_3473_, v___y_3474_, v___y_3475_, v___y_3476_, v___y_3477_);
lean_dec(v___y_3477_);
lean_dec_ref(v___y_3476_);
lean_dec(v___y_3475_);
lean_dec_ref(v___y_3474_);
lean_dec(v___y_3473_);
lean_dec_ref(v___y_3472_);
lean_dec_ref(v_args_3468_);
lean_dec(v_upperBound_3467_);
return v_res_3479_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(lean_object* v_args_3480_, lean_object* v_consumeParamPred_3481_, lean_object* v_k_3482_, lean_object* v_a_3483_, lean_object* v_a_3484_, lean_object* v_a_3485_, lean_object* v_a_3486_, lean_object* v_a_3487_, lean_object* v_a_3488_){
_start:
{
lean_object* v___x_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; 
v___x_3490_ = lean_unsigned_to_nat(0u);
v___x_3491_ = lean_array_get_size(v_args_3480_);
v___x_3492_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(v___x_3491_, v_args_3480_, v_consumeParamPred_3481_, v___x_3490_, v_k_3482_, v_a_3483_, v_a_3484_, v_a_3485_, v_a_3486_, v_a_3487_, v_a_3488_);
return v___x_3492_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux___boxed(lean_object* v_args_3493_, lean_object* v_consumeParamPred_3494_, lean_object* v_k_3495_, lean_object* v_a_3496_, lean_object* v_a_3497_, lean_object* v_a_3498_, lean_object* v_a_3499_, lean_object* v_a_3500_, lean_object* v_a_3501_, lean_object* v_a_3502_){
_start:
{
lean_object* v_res_3503_; 
v_res_3503_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(v_args_3493_, v_consumeParamPred_3494_, v_k_3495_, v_a_3496_, v_a_3497_, v_a_3498_, v_a_3499_, v_a_3500_, v_a_3501_);
lean_dec(v_a_3501_);
lean_dec_ref(v_a_3500_);
lean_dec(v_a_3499_);
lean_dec_ref(v_a_3498_);
lean_dec(v_a_3497_);
lean_dec_ref(v_a_3496_);
lean_dec_ref(v_args_3493_);
return v_res_3503_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0(lean_object* v_upperBound_3504_, lean_object* v_args_3505_, lean_object* v_consumeParamPred_3506_, lean_object* v_inst_3507_, lean_object* v_R_3508_, lean_object* v_a_3509_, lean_object* v_b_3510_, lean_object* v_c_3511_, lean_object* v___y_3512_, lean_object* v___y_3513_, lean_object* v___y_3514_, lean_object* v___y_3515_, lean_object* v___y_3516_, lean_object* v___y_3517_){
_start:
{
lean_object* v___x_3519_; 
v___x_3519_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(v_upperBound_3504_, v_args_3505_, v_consumeParamPred_3506_, v_a_3509_, v_b_3510_, v___y_3512_, v___y_3513_, v___y_3514_, v___y_3515_, v___y_3516_, v___y_3517_);
return v___x_3519_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___boxed(lean_object* v_upperBound_3520_, lean_object* v_args_3521_, lean_object* v_consumeParamPred_3522_, lean_object* v_inst_3523_, lean_object* v_R_3524_, lean_object* v_a_3525_, lean_object* v_b_3526_, lean_object* v_c_3527_, lean_object* v___y_3528_, lean_object* v___y_3529_, lean_object* v___y_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_){
_start:
{
lean_object* v_res_3535_; 
v_res_3535_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0(v_upperBound_3520_, v_args_3521_, v_consumeParamPred_3522_, v_inst_3523_, v_R_3524_, v_a_3525_, v_b_3526_, v_c_3527_, v___y_3528_, v___y_3529_, v___y_3530_, v___y_3531_, v___y_3532_, v___y_3533_);
lean_dec(v___y_3533_);
lean_dec_ref(v___y_3532_);
lean_dec(v___y_3531_);
lean_dec_ref(v___y_3530_);
lean_dec(v___y_3529_);
lean_dec_ref(v___y_3528_);
lean_dec_ref(v_args_3521_);
lean_dec(v_upperBound_3520_);
return v_res_3535_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(lean_object* v_args_3536_, lean_object* v_ps_3537_, lean_object* v_k_3538_, lean_object* v_a_3539_, lean_object* v_a_3540_, lean_object* v_a_3541_, lean_object* v_a_3542_, lean_object* v_a_3543_, lean_object* v_a_3544_){
_start:
{
lean_object* v___f_3546_; lean_object* v___x_3547_; 
v___f_3546_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3546_, 0, v_ps_3537_);
v___x_3547_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(v_args_3536_, v___f_3546_, v_k_3538_, v_a_3539_, v_a_3540_, v_a_3541_, v_a_3542_, v_a_3543_, v_a_3544_);
return v___x_3547_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore___boxed(lean_object* v_args_3548_, lean_object* v_ps_3549_, lean_object* v_k_3550_, lean_object* v_a_3551_, lean_object* v_a_3552_, lean_object* v_a_3553_, lean_object* v_a_3554_, lean_object* v_a_3555_, lean_object* v_a_3556_, lean_object* v_a_3557_){
_start:
{
lean_object* v_res_3558_; 
v_res_3558_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_3548_, v_ps_3549_, v_k_3550_, v_a_3551_, v_a_3552_, v_a_3553_, v_a_3554_, v_a_3555_, v_a_3556_);
lean_dec(v_a_3556_);
lean_dec_ref(v_a_3555_);
lean_dec(v_a_3554_);
lean_dec_ref(v_a_3553_);
lean_dec(v_a_3552_);
lean_dec_ref(v_a_3551_);
lean_dec_ref(v_args_3548_);
return v_res_3558_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0(lean_object* v_x_3559_){
_start:
{
uint8_t v___x_3560_; 
v___x_3560_ = 1;
return v___x_3560_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0___boxed(lean_object* v_x_3561_){
_start:
{
uint8_t v_res_3562_; lean_object* v_r_3563_; 
v_res_3562_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0(v_x_3561_);
lean_dec(v_x_3561_);
v_r_3563_ = lean_box(v_res_3562_);
return v_r_3563_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(lean_object* v_args_3565_, lean_object* v_k_3566_, lean_object* v_a_3567_, lean_object* v_a_3568_, lean_object* v_a_3569_, lean_object* v_a_3570_, lean_object* v_a_3571_, lean_object* v_a_3572_){
_start:
{
lean_object* v___f_3574_; lean_object* v___x_3575_; 
v___f_3574_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___closed__0));
v___x_3575_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(v_args_3565_, v___f_3574_, v_k_3566_, v_a_3567_, v_a_3568_, v_a_3569_, v_a_3570_, v_a_3571_, v_a_3572_);
return v___x_3575_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___boxed(lean_object* v_args_3576_, lean_object* v_k_3577_, lean_object* v_a_3578_, lean_object* v_a_3579_, lean_object* v_a_3580_, lean_object* v_a_3581_, lean_object* v_a_3582_, lean_object* v_a_3583_, lean_object* v_a_3584_){
_start:
{
lean_object* v_res_3585_; 
v_res_3585_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_3576_, v_k_3577_, v_a_3578_, v_a_3579_, v_a_3580_, v_a_3581_, v_a_3582_, v_a_3583_);
lean_dec(v_a_3583_);
lean_dec_ref(v_a_3582_);
lean_dec(v_a_3581_);
lean_dec_ref(v_a_3580_);
lean_dec(v_a_3579_);
lean_dec_ref(v_a_3578_);
lean_dec_ref(v_args_3576_);
return v_res_3585_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(lean_object* v_upperBound_3586_, lean_object* v_args_3587_, lean_object* v_ps_3588_, lean_object* v_a_3589_, lean_object* v_b_3590_, lean_object* v___y_3591_, lean_object* v___y_3592_){
_start:
{
lean_object* v_a_3595_; uint8_t v___x_3599_; 
v___x_3599_ = lean_nat_dec_lt(v_a_3589_, v_upperBound_3586_);
if (v___x_3599_ == 0)
{
lean_object* v___x_3600_; 
lean_dec(v_a_3589_);
lean_dec_ref(v_ps_3588_);
v___x_3600_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3600_, 0, v_b_3590_);
return v___x_3600_;
}
else
{
lean_object* v___x_3601_; 
v___x_3601_ = lean_array_fget_borrowed(v_args_3587_, v_a_3589_);
if (!lean_is_scalar(v___x_3601_))
{
lean_object* v_fvarId_3602_; lean_object* v_varMap_3603_; lean_object* v___x_3604_; lean_object* v___x_3605_; lean_object* v_vars_3606_; uint8_t v___x_3607_; lean_object* v___x_3608_; uint8_t v_isPossibleRef_3609_; 
v_fvarId_3602_ = lean_ctor_get(v___x_3601_, 0);
v_varMap_3603_ = lean_ctor_get(v___y_3591_, 3);
v___x_3604_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3603_, v_fvarId_3602_);
v___x_3605_ = lean_st_ref_get(v___y_3592_);
v_vars_3606_ = lean_ctor_get(v___x_3605_, 0);
lean_inc_ref(v_vars_3606_);
lean_dec(v___x_3605_);
v___x_3607_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_3606_, v_fvarId_3602_);
lean_dec_ref(v_vars_3606_);
v___x_3608_ = lean_st_ref_get(v___y_3592_);
v_isPossibleRef_3609_ = lean_ctor_get_uint8(v___x_3604_, sizeof(void*)*2);
lean_dec_ref(v___x_3604_);
if (v_isPossibleRef_3609_ == 0)
{
lean_dec(v___x_3608_);
v_a_3595_ = v_b_3590_;
goto v___jp_3594_;
}
else
{
uint8_t v___x_3610_; 
lean_inc(v_a_3589_);
v___x_3610_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(v_args_3587_, v_a_3589_);
if (v___x_3610_ == 0)
{
lean_dec(v___x_3608_);
v_a_3595_ = v_b_3590_;
goto v___jp_3594_;
}
else
{
uint8_t v___x_3611_; 
lean_inc_ref(v_ps_3588_);
v___x_3611_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(v_fvarId_3602_, v_args_3587_, v_ps_3588_);
if (v___x_3611_ == 0)
{
lean_dec(v___x_3608_);
v_a_3595_ = v_b_3590_;
goto v___jp_3594_;
}
else
{
if (v___x_3607_ == 0)
{
lean_object* v_borrows_3612_; uint8_t v___x_3613_; 
v_borrows_3612_ = lean_ctor_get(v___x_3608_, 1);
lean_inc_ref(v_borrows_3612_);
lean_dec(v___x_3608_);
v___x_3613_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_3612_, v_fvarId_3602_);
lean_dec_ref(v_borrows_3612_);
if (v___x_3613_ == 0)
{
lean_object* v___x_3614_; 
lean_inc(v_fvarId_3602_);
v___x_3614_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_3602_, v_b_3590_, v___y_3591_);
if (lean_ptr_tag(v___x_3614_) == 0)
{
lean_object* v_a_3615_; 
v_a_3615_ = lean_ctor_get(v___x_3614_, 0);
lean_inc(v_a_3615_);
lean_dec_ref_known(v___x_3614_, 1);
v_a_3595_ = v_a_3615_;
goto v___jp_3594_;
}
else
{
lean_dec(v_a_3589_);
lean_dec_ref(v_ps_3588_);
return v___x_3614_;
}
}
else
{
v_a_3595_ = v_b_3590_;
goto v___jp_3594_;
}
}
else
{
lean_dec(v___x_3608_);
v_a_3595_ = v_b_3590_;
goto v___jp_3594_;
}
}
}
}
}
else
{
v_a_3595_ = v_b_3590_;
goto v___jp_3594_;
}
}
v___jp_3594_:
{
lean_object* v___x_3596_; lean_object* v___x_3597_; 
v___x_3596_ = lean_unsigned_to_nat(1u);
v___x_3597_ = lean_nat_add(v_a_3589_, v___x_3596_);
lean_dec(v_a_3589_);
v_a_3589_ = v___x_3597_;
v_b_3590_ = v_a_3595_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg___boxed(lean_object* v_upperBound_3616_, lean_object* v_args_3617_, lean_object* v_ps_3618_, lean_object* v_a_3619_, lean_object* v_b_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_){
_start:
{
lean_object* v_res_3624_; 
v_res_3624_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(v_upperBound_3616_, v_args_3617_, v_ps_3618_, v_a_3619_, v_b_3620_, v___y_3621_, v___y_3622_);
lean_dec(v___y_3622_);
lean_dec_ref(v___y_3621_);
lean_dec_ref(v_args_3617_);
lean_dec(v_upperBound_3616_);
return v_res_3624_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(lean_object* v_args_3625_, lean_object* v_ps_3626_, lean_object* v_k_3627_, lean_object* v_a_3628_, lean_object* v_a_3629_, lean_object* v_a_3630_, lean_object* v_a_3631_, lean_object* v_a_3632_, lean_object* v_a_3633_){
_start:
{
lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; 
v___x_3635_ = lean_unsigned_to_nat(0u);
v___x_3636_ = lean_array_get_size(v_args_3625_);
v___x_3637_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(v___x_3636_, v_args_3625_, v_ps_3626_, v___x_3635_, v_k_3627_, v_a_3628_, v_a_3629_);
return v___x_3637_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp___boxed(lean_object* v_args_3638_, lean_object* v_ps_3639_, lean_object* v_k_3640_, lean_object* v_a_3641_, lean_object* v_a_3642_, lean_object* v_a_3643_, lean_object* v_a_3644_, lean_object* v_a_3645_, lean_object* v_a_3646_, lean_object* v_a_3647_){
_start:
{
lean_object* v_res_3648_; 
v_res_3648_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(v_args_3638_, v_ps_3639_, v_k_3640_, v_a_3641_, v_a_3642_, v_a_3643_, v_a_3644_, v_a_3645_, v_a_3646_);
lean_dec(v_a_3646_);
lean_dec_ref(v_a_3645_);
lean_dec(v_a_3644_);
lean_dec_ref(v_a_3643_);
lean_dec(v_a_3642_);
lean_dec_ref(v_a_3641_);
lean_dec_ref(v_args_3638_);
return v_res_3648_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0(lean_object* v_upperBound_3649_, lean_object* v_args_3650_, lean_object* v_ps_3651_, lean_object* v_inst_3652_, lean_object* v_R_3653_, lean_object* v_a_3654_, lean_object* v_b_3655_, lean_object* v_c_3656_, lean_object* v___y_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_, lean_object* v___y_3660_, lean_object* v___y_3661_, lean_object* v___y_3662_){
_start:
{
lean_object* v___x_3664_; 
v___x_3664_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(v_upperBound_3649_, v_args_3650_, v_ps_3651_, v_a_3654_, v_b_3655_, v___y_3657_, v___y_3658_);
return v___x_3664_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___boxed(lean_object* v_upperBound_3665_, lean_object* v_args_3666_, lean_object* v_ps_3667_, lean_object* v_inst_3668_, lean_object* v_R_3669_, lean_object* v_a_3670_, lean_object* v_b_3671_, lean_object* v_c_3672_, lean_object* v___y_3673_, lean_object* v___y_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_){
_start:
{
lean_object* v_res_3680_; 
v_res_3680_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0(v_upperBound_3665_, v_args_3666_, v_ps_3667_, v_inst_3668_, v_R_3669_, v_a_3670_, v_b_3671_, v_c_3672_, v___y_3673_, v___y_3674_, v___y_3675_, v___y_3676_, v___y_3677_, v___y_3678_);
lean_dec(v___y_3678_);
lean_dec_ref(v___y_3677_);
lean_dec(v___y_3676_);
lean_dec_ref(v___y_3675_);
lean_dec(v___y_3674_);
lean_dec_ref(v___y_3673_);
lean_dec_ref(v_args_3666_);
lean_dec(v_upperBound_3665_);
return v_res_3680_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(lean_object* v_fvarId_3681_, lean_object* v_k_3682_, lean_object* v_a_3683_, lean_object* v_a_3684_){
_start:
{
lean_object* v_varMap_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; lean_object* v_borrows_3689_; uint8_t v___x_3690_; lean_object* v___x_3691_; uint8_t v_isPossibleRef_3692_; 
v_varMap_3686_ = lean_ctor_get(v_a_3683_, 3);
v___x_3687_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3686_, v_fvarId_3681_);
v___x_3688_ = lean_st_ref_get(v_a_3684_);
v_borrows_3689_ = lean_ctor_get(v___x_3688_, 1);
lean_inc_ref(v_borrows_3689_);
lean_dec(v___x_3688_);
v___x_3690_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_3689_, v_fvarId_3681_);
lean_dec_ref(v_borrows_3689_);
v___x_3691_ = lean_st_ref_get(v_a_3684_);
v_isPossibleRef_3692_ = lean_ctor_get_uint8(v___x_3687_, sizeof(void*)*2);
lean_dec_ref(v___x_3687_);
if (v_isPossibleRef_3692_ == 0)
{
lean_object* v___x_3693_; 
lean_dec(v___x_3691_);
lean_dec(v_fvarId_3681_);
v___x_3693_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3693_, 0, v_k_3682_);
return v___x_3693_;
}
else
{
if (v___x_3690_ == 0)
{
lean_object* v_vars_3694_; uint8_t v___x_3695_; 
v_vars_3694_ = lean_ctor_get(v___x_3691_, 0);
lean_inc_ref(v_vars_3694_);
lean_dec(v___x_3691_);
v___x_3695_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_3694_, v_fvarId_3681_);
lean_dec_ref(v_vars_3694_);
if (v___x_3695_ == 0)
{
lean_object* v___x_3696_; 
v___x_3696_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_3681_, v_k_3682_, v_a_3683_);
return v___x_3696_;
}
else
{
lean_object* v___x_3697_; 
lean_dec(v_fvarId_3681_);
v___x_3697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3697_, 0, v_k_3682_);
return v___x_3697_;
}
}
else
{
lean_object* v___x_3698_; 
lean_dec(v___x_3691_);
lean_dec(v_fvarId_3681_);
v___x_3698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3698_, 0, v_k_3682_);
return v___x_3698_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg___boxed(lean_object* v_fvarId_3699_, lean_object* v_k_3700_, lean_object* v_a_3701_, lean_object* v_a_3702_, lean_object* v_a_3703_){
_start:
{
lean_object* v_res_3704_; 
v_res_3704_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3699_, v_k_3700_, v_a_3701_, v_a_3702_);
lean_dec(v_a_3702_);
lean_dec_ref(v_a_3701_);
return v_res_3704_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded(lean_object* v_fvarId_3705_, lean_object* v_k_3706_, lean_object* v_a_3707_, lean_object* v_a_3708_, lean_object* v_a_3709_, lean_object* v_a_3710_, lean_object* v_a_3711_, lean_object* v_a_3712_){
_start:
{
lean_object* v___x_3714_; 
v___x_3714_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3705_, v_k_3706_, v_a_3707_, v_a_3708_);
return v___x_3714_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___boxed(lean_object* v_fvarId_3715_, lean_object* v_k_3716_, lean_object* v_a_3717_, lean_object* v_a_3718_, lean_object* v_a_3719_, lean_object* v_a_3720_, lean_object* v_a_3721_, lean_object* v_a_3722_, lean_object* v_a_3723_){
_start:
{
lean_object* v_res_3724_; 
v_res_3724_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded(v_fvarId_3715_, v_k_3716_, v_a_3717_, v_a_3718_, v_a_3719_, v_a_3720_, v_a_3721_, v_a_3722_);
lean_dec(v_a_3722_);
lean_dec_ref(v_a_3721_);
lean_dec(v_a_3720_);
lean_dec_ref(v_a_3719_);
lean_dec(v_a_3718_);
lean_dec_ref(v_a_3717_);
return v_res_3724_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(lean_object* v_a_3725_, lean_object* v_x_3726_){
_start:
{
if (!lean_is_scalar(v_x_3726_))
{
lean_object* v_key_3727_; lean_object* v_value_3728_; lean_object* v_tail_3729_; lean_object* v___x_3731_; uint8_t v_isShared_3732_; uint8_t v_isSharedCheck_3738_; 
v_key_3727_ = lean_ctor_get(v_x_3726_, 0);
v_value_3728_ = lean_ctor_get(v_x_3726_, 1);
v_tail_3729_ = lean_ctor_get(v_x_3726_, 2);
v_isSharedCheck_3738_ = !lean_is_exclusive(v_x_3726_);
if (v_isSharedCheck_3738_ == 0)
{
v___x_3731_ = v_x_3726_;
v_isShared_3732_ = v_isSharedCheck_3738_;
goto v_resetjp_3730_;
}
else
{
lean_inc(v_tail_3729_);
lean_inc(v_value_3728_);
lean_inc(v_key_3727_);
lean_dec(v_x_3726_);
v___x_3731_ = lean_box(0);
v_isShared_3732_ = v_isSharedCheck_3738_;
goto v_resetjp_3730_;
}
v_resetjp_3730_:
{
uint8_t v___x_3733_; 
v___x_3733_ = l_Lean_instBEqFVarId_beq(v_key_3727_, v_a_3725_);
if (v___x_3733_ == 0)
{
lean_object* v___x_3734_; lean_object* v___x_3736_; 
v___x_3734_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3725_, v_tail_3729_);
if (v_isShared_3732_ == 0)
{
lean_ctor_set(v___x_3731_, 2, v___x_3734_);
v___x_3736_ = v___x_3731_;
goto v_reusejp_3735_;
}
else
{
lean_object* v_reuseFailAlloc_3737_; 
v_reuseFailAlloc_3737_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3737_, 0, v_key_3727_);
lean_ctor_set(v_reuseFailAlloc_3737_, 1, v_value_3728_);
lean_ctor_set(v_reuseFailAlloc_3737_, 2, v___x_3734_);
v___x_3736_ = v_reuseFailAlloc_3737_;
goto v_reusejp_3735_;
}
v_reusejp_3735_:
{
return v___x_3736_;
}
}
else
{
lean_del_object(v___x_3731_);
lean_dec(v_value_3728_);
lean_dec(v_key_3727_);
return v_tail_3729_;
}
}
}
else
{
return v_x_3726_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg___boxed(lean_object* v_a_3739_, lean_object* v_x_3740_){
_start:
{
lean_object* v_res_3741_; 
v_res_3741_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3739_, v_x_3740_);
lean_dec(v_a_3739_);
return v_res_3741_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(lean_object* v_m_3742_, lean_object* v_a_3743_){
_start:
{
lean_object* v_size_3744_; lean_object* v_buckets_3745_; lean_object* v___x_3746_; uint64_t v___x_3747_; uint64_t v___x_3748_; uint64_t v___x_3749_; uint64_t v_fold_3750_; uint64_t v___x_3751_; uint64_t v___x_3752_; uint64_t v___x_3753_; size_t v___x_3754_; size_t v___x_3755_; size_t v___x_3756_; size_t v___x_3757_; size_t v___x_3758_; lean_object* v_bkt_3759_; uint8_t v___x_3760_; 
v_size_3744_ = lean_ctor_get(v_m_3742_, 0);
v_buckets_3745_ = lean_ctor_get(v_m_3742_, 1);
v___x_3746_ = lean_array_get_size(v_buckets_3745_);
v___x_3747_ = l_Lean_instHashableFVarId_hash(v_a_3743_);
v___x_3748_ = 32ULL;
v___x_3749_ = lean_uint64_shift_right(v___x_3747_, v___x_3748_);
v_fold_3750_ = lean_uint64_xor(v___x_3747_, v___x_3749_);
v___x_3751_ = 16ULL;
v___x_3752_ = lean_uint64_shift_right(v_fold_3750_, v___x_3751_);
v___x_3753_ = lean_uint64_xor(v_fold_3750_, v___x_3752_);
v___x_3754_ = lean_uint64_to_usize(v___x_3753_);
v___x_3755_ = lean_usize_of_nat(v___x_3746_);
v___x_3756_ = ((size_t)1ULL);
v___x_3757_ = lean_usize_sub(v___x_3755_, v___x_3756_);
v___x_3758_ = lean_usize_land(v___x_3754_, v___x_3757_);
v_bkt_3759_ = lean_array_uget_borrowed(v_buckets_3745_, v___x_3758_);
v___x_3760_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_3743_, v_bkt_3759_);
if (v___x_3760_ == 0)
{
return v_m_3742_;
}
else
{
lean_object* v___x_3762_; uint8_t v_isShared_3763_; uint8_t v_isSharedCheck_3773_; 
lean_inc(v_bkt_3759_);
lean_inc_ref(v_buckets_3745_);
lean_inc(v_size_3744_);
v_isSharedCheck_3773_ = !lean_is_exclusive(v_m_3742_);
if (v_isSharedCheck_3773_ == 0)
{
lean_object* v_unused_3774_; lean_object* v_unused_3775_; 
v_unused_3774_ = lean_ctor_get(v_m_3742_, 1);
lean_dec(v_unused_3774_);
v_unused_3775_ = lean_ctor_get(v_m_3742_, 0);
lean_dec(v_unused_3775_);
v___x_3762_ = v_m_3742_;
v_isShared_3763_ = v_isSharedCheck_3773_;
goto v_resetjp_3761_;
}
else
{
lean_dec(v_m_3742_);
v___x_3762_ = lean_box(0);
v_isShared_3763_ = v_isSharedCheck_3773_;
goto v_resetjp_3761_;
}
v_resetjp_3761_:
{
lean_object* v___x_3764_; lean_object* v_buckets_x27_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; lean_object* v___x_3771_; 
v___x_3764_ = lean_box(0);
v_buckets_x27_3765_ = lean_array_uset(v_buckets_3745_, v___x_3758_, v___x_3764_);
v___x_3766_ = lean_unsigned_to_nat(1u);
v___x_3767_ = lean_nat_sub(v_size_3744_, v___x_3766_);
lean_dec(v_size_3744_);
v___x_3768_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3743_, v_bkt_3759_);
v___x_3769_ = lean_array_uset(v_buckets_x27_3765_, v___x_3758_, v___x_3768_);
if (v_isShared_3763_ == 0)
{
lean_ctor_set(v___x_3762_, 1, v___x_3769_);
lean_ctor_set(v___x_3762_, 0, v___x_3767_);
v___x_3771_ = v___x_3762_;
goto v_reusejp_3770_;
}
else
{
lean_object* v_reuseFailAlloc_3772_; 
v_reuseFailAlloc_3772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3772_, 0, v___x_3767_);
lean_ctor_set(v_reuseFailAlloc_3772_, 1, v___x_3769_);
v___x_3771_ = v_reuseFailAlloc_3772_;
goto v_reusejp_3770_;
}
v_reusejp_3770_:
{
return v___x_3771_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg___boxed(lean_object* v_m_3776_, lean_object* v_a_3777_){
_start:
{
lean_object* v_res_3778_; 
v_res_3778_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_m_3776_, v_a_3777_);
lean_dec(v_a_3777_);
return v_res_3778_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(lean_object* v_as_3779_, size_t v_i_3780_, size_t v_stop_3781_, lean_object* v_b_3782_, lean_object* v___y_3783_, lean_object* v___y_3784_){
_start:
{
uint8_t v___x_3786_; 
v___x_3786_ = lean_usize_dec_eq(v_i_3780_, v_stop_3781_);
if (v___x_3786_ == 0)
{
lean_object* v___x_3787_; lean_object* v_fvarId_3788_; lean_object* v___x_3789_; 
v___x_3787_ = lean_array_uget_borrowed(v_as_3779_, v_i_3780_);
v_fvarId_3788_ = lean_ctor_get(v___x_3787_, 0);
lean_inc(v_fvarId_3788_);
v___x_3789_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3788_, v_b_3782_, v___y_3783_, v___y_3784_);
if (lean_ptr_tag(v___x_3789_) == 0)
{
lean_object* v_a_3790_; lean_object* v___x_3791_; lean_object* v_vars_3792_; lean_object* v_borrows_3793_; lean_object* v___x_3795_; uint8_t v_isShared_3796_; uint8_t v_isSharedCheck_3806_; 
v_a_3790_ = lean_ctor_get(v___x_3789_, 0);
lean_inc(v_a_3790_);
lean_dec_ref_known(v___x_3789_, 1);
v___x_3791_ = lean_st_ref_take(v___y_3784_);
v_vars_3792_ = lean_ctor_get(v___x_3791_, 0);
v_borrows_3793_ = lean_ctor_get(v___x_3791_, 1);
v_isSharedCheck_3806_ = !lean_is_exclusive(v___x_3791_);
if (v_isSharedCheck_3806_ == 0)
{
v___x_3795_ = v___x_3791_;
v_isShared_3796_ = v_isSharedCheck_3806_;
goto v_resetjp_3794_;
}
else
{
lean_inc(v_borrows_3793_);
lean_inc(v_vars_3792_);
lean_dec(v___x_3791_);
v___x_3795_ = lean_box(0);
v_isShared_3796_ = v_isSharedCheck_3806_;
goto v_resetjp_3794_;
}
v_resetjp_3794_:
{
lean_object* v_vars_3797_; lean_object* v_borrows_3798_; lean_object* v___x_3800_; 
v_vars_3797_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_vars_3792_, v_fvarId_3788_);
v_borrows_3798_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_borrows_3793_, v_fvarId_3788_);
if (v_isShared_3796_ == 0)
{
lean_ctor_set(v___x_3795_, 1, v_borrows_3798_);
lean_ctor_set(v___x_3795_, 0, v_vars_3797_);
v___x_3800_ = v___x_3795_;
goto v_reusejp_3799_;
}
else
{
lean_object* v_reuseFailAlloc_3805_; 
v_reuseFailAlloc_3805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3805_, 0, v_vars_3797_);
lean_ctor_set(v_reuseFailAlloc_3805_, 1, v_borrows_3798_);
v___x_3800_ = v_reuseFailAlloc_3805_;
goto v_reusejp_3799_;
}
v_reusejp_3799_:
{
lean_object* v___x_3801_; size_t v___x_3802_; size_t v___x_3803_; 
v___x_3801_ = lean_st_ref_put(v___y_3784_, v___x_3800_);
v___x_3802_ = ((size_t)1ULL);
v___x_3803_ = lean_usize_add(v_i_3780_, v___x_3802_);
v_i_3780_ = v___x_3803_;
v_b_3782_ = v_a_3790_;
goto _start;
}
}
}
else
{
return v___x_3789_;
}
}
else
{
lean_object* v___x_3807_; 
v___x_3807_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3807_, 0, v_b_3782_);
return v___x_3807_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg___boxed(lean_object* v_as_3808_, lean_object* v_i_3809_, lean_object* v_stop_3810_, lean_object* v_b_3811_, lean_object* v___y_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_){
_start:
{
size_t v_i_boxed_3815_; size_t v_stop_boxed_3816_; lean_object* v_res_3817_; 
v_i_boxed_3815_ = lean_unbox_usize(v_i_3809_);
lean_dec(v_i_3809_);
v_stop_boxed_3816_ = lean_unbox_usize(v_stop_3810_);
lean_dec(v_stop_3810_);
v_res_3817_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(v_as_3808_, v_i_boxed_3815_, v_stop_boxed_3816_, v_b_3811_, v___y_3812_, v___y_3813_);
lean_dec(v___y_3813_);
lean_dec_ref(v___y_3812_);
lean_dec_ref(v_as_3808_);
return v_res_3817_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(lean_object* v_ps_3818_, lean_object* v_k_3819_, lean_object* v_a_3820_, lean_object* v_a_3821_, lean_object* v_a_3822_, lean_object* v_a_3823_, lean_object* v_a_3824_, lean_object* v_a_3825_){
_start:
{
lean_object* v___x_3827_; lean_object* v___x_3828_; uint8_t v___x_3829_; 
v___x_3827_ = lean_unsigned_to_nat(0u);
v___x_3828_ = lean_array_get_size(v_ps_3818_);
v___x_3829_ = lean_nat_dec_lt(v___x_3827_, v___x_3828_);
if (v___x_3829_ == 0)
{
lean_object* v___x_3830_; 
v___x_3830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3830_, 0, v_k_3819_);
return v___x_3830_;
}
else
{
size_t v___x_3831_; size_t v___x_3832_; lean_object* v___x_3833_; 
v___x_3831_ = ((size_t)0ULL);
v___x_3832_ = lean_usize_of_nat(v___x_3828_);
v___x_3833_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(v_ps_3818_, v___x_3831_, v___x_3832_, v_k_3819_, v_a_3820_, v_a_3821_);
return v___x_3833_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams___boxed(lean_object* v_ps_3834_, lean_object* v_k_3835_, lean_object* v_a_3836_, lean_object* v_a_3837_, lean_object* v_a_3838_, lean_object* v_a_3839_, lean_object* v_a_3840_, lean_object* v_a_3841_, lean_object* v_a_3842_){
_start:
{
lean_object* v_res_3843_; 
v_res_3843_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_ps_3834_, v_k_3835_, v_a_3836_, v_a_3837_, v_a_3838_, v_a_3839_, v_a_3840_, v_a_3841_);
lean_dec(v_a_3841_);
lean_dec_ref(v_a_3840_);
lean_dec(v_a_3839_);
lean_dec_ref(v_a_3838_);
lean_dec(v_a_3837_);
lean_dec_ref(v_a_3836_);
lean_dec_ref(v_ps_3834_);
return v_res_3843_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0(lean_object* v_00_u03b2_3844_, lean_object* v_m_3845_, lean_object* v_a_3846_){
_start:
{
lean_object* v___x_3847_; 
v___x_3847_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_m_3845_, v_a_3846_);
return v___x_3847_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___boxed(lean_object* v_00_u03b2_3848_, lean_object* v_m_3849_, lean_object* v_a_3850_){
_start:
{
lean_object* v_res_3851_; 
v_res_3851_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0(v_00_u03b2_3848_, v_m_3849_, v_a_3850_);
lean_dec(v_a_3850_);
return v_res_3851_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1(lean_object* v_as_3852_, size_t v_i_3853_, size_t v_stop_3854_, lean_object* v_b_3855_, lean_object* v___y_3856_, lean_object* v___y_3857_, lean_object* v___y_3858_, lean_object* v___y_3859_, lean_object* v___y_3860_, lean_object* v___y_3861_){
_start:
{
lean_object* v___x_3863_; 
v___x_3863_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(v_as_3852_, v_i_3853_, v_stop_3854_, v_b_3855_, v___y_3856_, v___y_3857_);
return v___x_3863_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___boxed(lean_object* v_as_3864_, lean_object* v_i_3865_, lean_object* v_stop_3866_, lean_object* v_b_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_, lean_object* v___y_3872_, lean_object* v___y_3873_, lean_object* v___y_3874_){
_start:
{
size_t v_i_boxed_3875_; size_t v_stop_boxed_3876_; lean_object* v_res_3877_; 
v_i_boxed_3875_ = lean_unbox_usize(v_i_3865_);
lean_dec(v_i_3865_);
v_stop_boxed_3876_ = lean_unbox_usize(v_stop_3866_);
lean_dec(v_stop_3866_);
v_res_3877_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1(v_as_3864_, v_i_boxed_3875_, v_stop_boxed_3876_, v_b_3867_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_, v___y_3873_);
lean_dec(v___y_3873_);
lean_dec_ref(v___y_3872_);
lean_dec(v___y_3871_);
lean_dec_ref(v___y_3870_);
lean_dec(v___y_3869_);
lean_dec_ref(v___y_3868_);
lean_dec_ref(v_as_3864_);
return v_res_3877_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0(lean_object* v_00_u03b2_3878_, lean_object* v_a_3879_, lean_object* v_x_3880_){
_start:
{
lean_object* v___x_3881_; 
v___x_3881_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3879_, v_x_3880_);
return v___x_3881_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3882_, lean_object* v_a_3883_, lean_object* v_x_3884_){
_start:
{
lean_object* v_res_3885_; 
v_res_3885_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0(v_00_u03b2_3882_, v_a_3883_, v_x_3884_);
lean_dec(v_a_3883_);
return v_res_3885_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3886_; 
v___x_3886_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_3886_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(lean_object* v_msg_3887_){
_start:
{
lean_object* v___x_3888_; lean_object* v___x_3889_; 
v___x_3888_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0);
v___x_3889_ = lean_panic_fn_borrowed(v___x_3888_, v_msg_3887_);
return v___x_3889_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0(void){
_start:
{
lean_object* v___x_3890_; 
v___x_3890_ = l_Lean_Compiler_LCNF_instInhabitedSignature_default___redArg();
return v___x_3890_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1(lean_object* v_msg_3891_){
_start:
{
lean_object* v___x_3892_; lean_object* v___x_3893_; 
v___x_3892_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0);
v___x_3893_ = lean_panic_fn_borrowed(v___x_3892_, v_msg_3891_);
return v___x_3893_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(lean_object* v_msg_3894_, lean_object* v___y_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_, lean_object* v___y_3900_){
_start:
{
lean_object* v___x_3902_; lean_object* v___x_3903_; lean_object* v_toApplicative_3904_; lean_object* v___x_3906_; uint8_t v_isShared_3907_; uint8_t v_isSharedCheck_3967_; 
v___x_3902_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0);
v___x_3903_ = l_StateRefT_x27_instMonad___redArg(v___x_3902_);
v_toApplicative_3904_ = lean_ctor_get(v___x_3903_, 0);
v_isSharedCheck_3967_ = !lean_is_exclusive(v___x_3903_);
if (v_isSharedCheck_3967_ == 0)
{
lean_object* v_unused_3968_; 
v_unused_3968_ = lean_ctor_get(v___x_3903_, 1);
lean_dec(v_unused_3968_);
v___x_3906_ = v___x_3903_;
v_isShared_3907_ = v_isSharedCheck_3967_;
goto v_resetjp_3905_;
}
else
{
lean_inc(v_toApplicative_3904_);
lean_dec(v___x_3903_);
v___x_3906_ = lean_box(0);
v_isShared_3907_ = v_isSharedCheck_3967_;
goto v_resetjp_3905_;
}
v_resetjp_3905_:
{
lean_object* v_toFunctor_3908_; lean_object* v_toSeq_3909_; lean_object* v_toSeqLeft_3910_; lean_object* v_toSeqRight_3911_; lean_object* v___x_3913_; uint8_t v_isShared_3914_; uint8_t v_isSharedCheck_3965_; 
v_toFunctor_3908_ = lean_ctor_get(v_toApplicative_3904_, 0);
v_toSeq_3909_ = lean_ctor_get(v_toApplicative_3904_, 2);
v_toSeqLeft_3910_ = lean_ctor_get(v_toApplicative_3904_, 3);
v_toSeqRight_3911_ = lean_ctor_get(v_toApplicative_3904_, 4);
v_isSharedCheck_3965_ = !lean_is_exclusive(v_toApplicative_3904_);
if (v_isSharedCheck_3965_ == 0)
{
lean_object* v_unused_3966_; 
v_unused_3966_ = lean_ctor_get(v_toApplicative_3904_, 1);
lean_dec(v_unused_3966_);
v___x_3913_ = v_toApplicative_3904_;
v_isShared_3914_ = v_isSharedCheck_3965_;
goto v_resetjp_3912_;
}
else
{
lean_inc(v_toSeqRight_3911_);
lean_inc(v_toSeqLeft_3910_);
lean_inc(v_toSeq_3909_);
lean_inc(v_toFunctor_3908_);
lean_dec(v_toApplicative_3904_);
v___x_3913_ = lean_box(0);
v_isShared_3914_ = v_isSharedCheck_3965_;
goto v_resetjp_3912_;
}
v_resetjp_3912_:
{
lean_object* v___f_3915_; lean_object* v___f_3916_; lean_object* v___f_3917_; lean_object* v___f_3918_; lean_object* v___x_3919_; lean_object* v___f_3920_; lean_object* v___f_3921_; lean_object* v___f_3922_; lean_object* v___x_3924_; 
v___f_3915_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__1));
v___f_3916_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__2));
lean_inc_ref(v_toFunctor_3908_);
v___f_3917_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3917_, 0, v_toFunctor_3908_);
v___f_3918_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3918_, 0, v_toFunctor_3908_);
v___x_3919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3919_, 0, v___f_3917_);
lean_ctor_set(v___x_3919_, 1, v___f_3918_);
v___f_3920_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3920_, 0, v_toSeqRight_3911_);
v___f_3921_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3921_, 0, v_toSeqLeft_3910_);
v___f_3922_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3922_, 0, v_toSeq_3909_);
if (v_isShared_3914_ == 0)
{
lean_ctor_set(v___x_3913_, 4, v___f_3920_);
lean_ctor_set(v___x_3913_, 3, v___f_3921_);
lean_ctor_set(v___x_3913_, 2, v___f_3922_);
lean_ctor_set(v___x_3913_, 1, v___f_3915_);
lean_ctor_set(v___x_3913_, 0, v___x_3919_);
v___x_3924_ = v___x_3913_;
goto v_reusejp_3923_;
}
else
{
lean_object* v_reuseFailAlloc_3964_; 
v_reuseFailAlloc_3964_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3964_, 0, v___x_3919_);
lean_ctor_set(v_reuseFailAlloc_3964_, 1, v___f_3915_);
lean_ctor_set(v_reuseFailAlloc_3964_, 2, v___f_3922_);
lean_ctor_set(v_reuseFailAlloc_3964_, 3, v___f_3921_);
lean_ctor_set(v_reuseFailAlloc_3964_, 4, v___f_3920_);
v___x_3924_ = v_reuseFailAlloc_3964_;
goto v_reusejp_3923_;
}
v_reusejp_3923_:
{
lean_object* v___x_3926_; 
if (v_isShared_3907_ == 0)
{
lean_ctor_set(v___x_3906_, 1, v___f_3916_);
lean_ctor_set(v___x_3906_, 0, v___x_3924_);
v___x_3926_ = v___x_3906_;
goto v_reusejp_3925_;
}
else
{
lean_object* v_reuseFailAlloc_3963_; 
v_reuseFailAlloc_3963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3963_, 0, v___x_3924_);
lean_ctor_set(v_reuseFailAlloc_3963_, 1, v___f_3916_);
v___x_3926_ = v_reuseFailAlloc_3963_;
goto v_reusejp_3925_;
}
v_reusejp_3925_:
{
lean_object* v___x_3927_; lean_object* v_toApplicative_3928_; lean_object* v___x_3930_; uint8_t v_isShared_3931_; uint8_t v_isSharedCheck_3961_; 
v___x_3927_ = l_StateRefT_x27_instMonad___redArg(v___x_3926_);
v_toApplicative_3928_ = lean_ctor_get(v___x_3927_, 0);
v_isSharedCheck_3961_ = !lean_is_exclusive(v___x_3927_);
if (v_isSharedCheck_3961_ == 0)
{
lean_object* v_unused_3962_; 
v_unused_3962_ = lean_ctor_get(v___x_3927_, 1);
lean_dec(v_unused_3962_);
v___x_3930_ = v___x_3927_;
v_isShared_3931_ = v_isSharedCheck_3961_;
goto v_resetjp_3929_;
}
else
{
lean_inc(v_toApplicative_3928_);
lean_dec(v___x_3927_);
v___x_3930_ = lean_box(0);
v_isShared_3931_ = v_isSharedCheck_3961_;
goto v_resetjp_3929_;
}
v_resetjp_3929_:
{
lean_object* v_toFunctor_3932_; lean_object* v_toSeq_3933_; lean_object* v_toSeqLeft_3934_; lean_object* v_toSeqRight_3935_; lean_object* v___x_3937_; uint8_t v_isShared_3938_; uint8_t v_isSharedCheck_3959_; 
v_toFunctor_3932_ = lean_ctor_get(v_toApplicative_3928_, 0);
v_toSeq_3933_ = lean_ctor_get(v_toApplicative_3928_, 2);
v_toSeqLeft_3934_ = lean_ctor_get(v_toApplicative_3928_, 3);
v_toSeqRight_3935_ = lean_ctor_get(v_toApplicative_3928_, 4);
v_isSharedCheck_3959_ = !lean_is_exclusive(v_toApplicative_3928_);
if (v_isSharedCheck_3959_ == 0)
{
lean_object* v_unused_3960_; 
v_unused_3960_ = lean_ctor_get(v_toApplicative_3928_, 1);
lean_dec(v_unused_3960_);
v___x_3937_ = v_toApplicative_3928_;
v_isShared_3938_ = v_isSharedCheck_3959_;
goto v_resetjp_3936_;
}
else
{
lean_inc(v_toSeqRight_3935_);
lean_inc(v_toSeqLeft_3934_);
lean_inc(v_toSeq_3933_);
lean_inc(v_toFunctor_3932_);
lean_dec(v_toApplicative_3928_);
v___x_3937_ = lean_box(0);
v_isShared_3938_ = v_isSharedCheck_3959_;
goto v_resetjp_3936_;
}
v_resetjp_3936_:
{
lean_object* v___f_3939_; lean_object* v___f_3940_; lean_object* v___f_3941_; lean_object* v___f_3942_; lean_object* v___x_3943_; lean_object* v___f_3944_; lean_object* v___f_3945_; lean_object* v___f_3946_; lean_object* v___x_3948_; 
v___f_3939_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__3));
v___f_3940_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__4));
lean_inc_ref(v_toFunctor_3932_);
v___f_3941_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3941_, 0, v_toFunctor_3932_);
v___f_3942_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3942_, 0, v_toFunctor_3932_);
v___x_3943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3943_, 0, v___f_3941_);
lean_ctor_set(v___x_3943_, 1, v___f_3942_);
v___f_3944_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3944_, 0, v_toSeqRight_3935_);
v___f_3945_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3945_, 0, v_toSeqLeft_3934_);
v___f_3946_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3946_, 0, v_toSeq_3933_);
if (v_isShared_3938_ == 0)
{
lean_ctor_set(v___x_3937_, 4, v___f_3944_);
lean_ctor_set(v___x_3937_, 3, v___f_3945_);
lean_ctor_set(v___x_3937_, 2, v___f_3946_);
lean_ctor_set(v___x_3937_, 1, v___f_3939_);
lean_ctor_set(v___x_3937_, 0, v___x_3943_);
v___x_3948_ = v___x_3937_;
goto v_reusejp_3947_;
}
else
{
lean_object* v_reuseFailAlloc_3958_; 
v_reuseFailAlloc_3958_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3958_, 0, v___x_3943_);
lean_ctor_set(v_reuseFailAlloc_3958_, 1, v___f_3939_);
lean_ctor_set(v_reuseFailAlloc_3958_, 2, v___f_3946_);
lean_ctor_set(v_reuseFailAlloc_3958_, 3, v___f_3945_);
lean_ctor_set(v_reuseFailAlloc_3958_, 4, v___f_3944_);
v___x_3948_ = v_reuseFailAlloc_3958_;
goto v_reusejp_3947_;
}
v_reusejp_3947_:
{
lean_object* v___x_3950_; 
if (v_isShared_3931_ == 0)
{
lean_ctor_set(v___x_3930_, 1, v___f_3940_);
lean_ctor_set(v___x_3930_, 0, v___x_3948_);
v___x_3950_ = v___x_3930_;
goto v_reusejp_3949_;
}
else
{
lean_object* v_reuseFailAlloc_3957_; 
v_reuseFailAlloc_3957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3957_, 0, v___x_3948_);
lean_ctor_set(v_reuseFailAlloc_3957_, 1, v___f_3940_);
v___x_3950_ = v_reuseFailAlloc_3957_;
goto v_reusejp_3949_;
}
v_reusejp_3949_:
{
lean_object* v___x_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; lean_object* v___f_3954_; lean_object* v___x_13511__overap_3955_; lean_object* v___x_3956_; 
v___x_3951_ = l_StateRefT_x27_instMonad___redArg(v___x_3950_);
v___x_3952_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0);
v___x_3953_ = l_instInhabitedOfMonad___redArg(v___x_3951_, v___x_3952_);
v___f_3954_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3954_, 0, v___x_3953_);
v___x_13511__overap_3955_ = lean_panic_fn_borrowed(v___f_3954_, v_msg_3894_);
lean_dec_ref(v___f_3954_);
lean_inc(v___y_3900_);
lean_inc_ref(v___y_3899_);
lean_inc(v___y_3898_);
lean_inc_ref(v___y_3897_);
lean_inc(v___y_3896_);
lean_inc_ref(v___y_3895_);
v___x_3956_ = lean_apply_7(v___x_13511__overap_3955_, v___y_3895_, v___y_3896_, v___y_3897_, v___y_3898_, v___y_3899_, v___y_3900_, lean_box(0));
return v___x_3956_;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2___boxed(lean_object* v_msg_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_, lean_object* v___y_3974_, lean_object* v___y_3975_, lean_object* v___y_3976_){
_start:
{
lean_object* v_res_3977_; 
v_res_3977_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(v_msg_3969_, v___y_3970_, v___y_3971_, v___y_3972_, v___y_3973_, v___y_3974_, v___y_3975_);
lean_dec(v___y_3975_);
lean_dec_ref(v___y_3974_);
lean_dec(v___y_3973_);
lean_dec_ref(v___y_3972_);
lean_dec(v___y_3971_);
lean_dec_ref(v___y_3970_);
return v_res_3977_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2(void){
_start:
{
lean_object* v___x_3980_; lean_object* v___x_3981_; lean_object* v___x_3982_; lean_object* v___x_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; 
v___x_3980_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_3981_ = lean_unsigned_to_nat(9u);
v___x_3982_ = lean_unsigned_to_nat(639u);
v___x_3983_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__1));
v___x_3984_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__0));
v___x_3985_ = l_mkPanicMessageWithDecl(v___x_3984_, v___x_3983_, v___x_3982_, v___x_3981_, v___x_3980_);
return v___x_3985_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11(void){
_start:
{
lean_object* v___x_3998_; lean_object* v___x_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; 
v___x_3998_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__10));
v___x_3999_ = lean_unsigned_to_nat(14u);
v___x_4000_ = lean_unsigned_to_nat(22u);
v___x_4001_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__9));
v___x_4002_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__8));
v___x_4003_ = l_mkPanicMessageWithDecl(v___x_4002_, v___x_4001_, v___x_4000_, v___x_3999_, v___x_3998_);
return v___x_4003_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13(void){
_start:
{
lean_object* v___x_4005_; lean_object* v___x_4006_; lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___x_4009_; lean_object* v___x_4010_; 
v___x_4005_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_4006_ = lean_unsigned_to_nat(22u);
v___x_4007_ = lean_unsigned_to_nat(575u);
v___x_4008_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__12));
v___x_4009_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_4010_ = l_mkPanicMessageWithDecl(v___x_4009_, v___x_4008_, v___x_4007_, v___x_4006_, v___x_4005_);
return v___x_4010_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(lean_object* v_code_4011_, lean_object* v_decl_4012_, lean_object* v_k_4013_, lean_object* v_a_4014_, lean_object* v_a_4015_, lean_object* v_a_4016_, lean_object* v_a_4017_, lean_object* v_a_4018_, lean_object* v_a_4019_){
_start:
{
lean_object* v_fvarId_4021_; lean_object* v_value_4022_; lean_object* v_k_4024_; lean_object* v___y_4025_; lean_object* v___y_4026_; lean_object* v___y_4027_; lean_object* v___y_4028_; lean_object* v___y_4029_; lean_object* v___y_4030_; lean_object* v_k_4062_; lean_object* v___y_4063_; lean_object* v___y_4064_; lean_object* v___y_4065_; lean_object* v___y_4066_; lean_object* v___y_4067_; lean_object* v___y_4068_; lean_object* v___x_4097_; 
v_fvarId_4021_ = lean_ctor_get(v_decl_4012_, 0);
lean_inc_n(v_fvarId_4021_, 2);
v_value_4022_ = lean_ctor_get(v_decl_4012_, 3);
lean_inc(v_value_4022_);
v___x_4097_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_4021_, v_k_4013_, v_a_4014_, v_a_4015_);
switch(lean_obj_tag(v_value_4022_))
{
case 4:
{
lean_object* v_a_4098_; lean_object* v___x_4100_; uint8_t v_isShared_4101_; uint8_t v_isSharedCheck_4140_; 
v_a_4098_ = lean_ctor_get(v___x_4097_, 0);
v_isSharedCheck_4140_ = !lean_is_exclusive(v___x_4097_);
if (v_isSharedCheck_4140_ == 0)
{
v___x_4100_ = v___x_4097_;
v_isShared_4101_ = v_isSharedCheck_4140_;
goto v_resetjp_4099_;
}
else
{
lean_inc(v_a_4098_);
lean_dec(v___x_4097_);
v___x_4100_ = lean_box(0);
v_isShared_4101_ = v_isSharedCheck_4140_;
goto v_resetjp_4099_;
}
v_resetjp_4099_:
{
lean_object* v_fvarId_4102_; lean_object* v_args_4103_; lean_object* v___x_4105_; 
v_fvarId_4102_ = lean_ctor_get(v_value_4022_, 0);
v_args_4103_ = lean_ctor_get(v_value_4022_, 1);
lean_inc(v_fvarId_4102_);
if (v_isShared_4101_ == 0)
{
lean_ctor_set_tag(v___x_4100_, 1);
lean_ctor_set(v___x_4100_, 0, v_fvarId_4102_);
v___x_4105_ = v___x_4100_;
goto v_reusejp_4104_;
}
else
{
lean_object* v_reuseFailAlloc_4139_; 
v_reuseFailAlloc_4139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4139_, 0, v_fvarId_4102_);
v___x_4105_ = v_reuseFailAlloc_4139_;
goto v_reusejp_4104_;
}
v_reusejp_4104_:
{
lean_object* v___x_4106_; lean_object* v___y_4108_; 
lean_inc_ref(v_args_4103_);
v___x_4106_ = lean_array_push(v_args_4103_, v___x_4105_);
if (lean_ptr_tag(v_code_4011_) == 0)
{
lean_object* v_decl_4111_; lean_object* v_k_4112_; size_t v___x_4113_; size_t v___x_4114_; uint8_t v___x_4115_; 
v_decl_4111_ = lean_ctor_get(v_code_4011_, 0);
v_k_4112_ = lean_ctor_get(v_code_4011_, 1);
v___x_4113_ = lean_ptr_addr(v_k_4112_);
v___x_4114_ = lean_ptr_addr(v_a_4098_);
v___x_4115_ = lean_usize_dec_eq(v___x_4113_, v___x_4114_);
if (v___x_4115_ == 0)
{
lean_object* v___x_4117_; uint8_t v_isShared_4118_; uint8_t v_isSharedCheck_4122_; 
v_isSharedCheck_4122_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4122_ == 0)
{
lean_object* v_unused_4123_; lean_object* v_unused_4124_; 
v_unused_4123_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4123_);
v_unused_4124_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4124_);
v___x_4117_ = v_code_4011_;
v_isShared_4118_ = v_isSharedCheck_4122_;
goto v_resetjp_4116_;
}
else
{
lean_dec(v_code_4011_);
v___x_4117_ = lean_box(0);
v_isShared_4118_ = v_isSharedCheck_4122_;
goto v_resetjp_4116_;
}
v_resetjp_4116_:
{
lean_object* v___x_4120_; 
if (v_isShared_4118_ == 0)
{
lean_ctor_set(v___x_4117_, 1, v_a_4098_);
lean_ctor_set(v___x_4117_, 0, v_decl_4012_);
v___x_4120_ = v___x_4117_;
goto v_reusejp_4119_;
}
else
{
lean_object* v_reuseFailAlloc_4121_; 
v_reuseFailAlloc_4121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4121_, 0, v_decl_4012_);
lean_ctor_set(v_reuseFailAlloc_4121_, 1, v_a_4098_);
v___x_4120_ = v_reuseFailAlloc_4121_;
goto v_reusejp_4119_;
}
v_reusejp_4119_:
{
v___y_4108_ = v___x_4120_;
goto v___jp_4107_;
}
}
}
else
{
size_t v___x_4125_; size_t v___x_4126_; uint8_t v___x_4127_; 
v___x_4125_ = lean_ptr_addr(v_decl_4111_);
v___x_4126_ = lean_ptr_addr(v_decl_4012_);
v___x_4127_ = lean_usize_dec_eq(v___x_4125_, v___x_4126_);
if (v___x_4127_ == 0)
{
lean_object* v___x_4129_; uint8_t v_isShared_4130_; uint8_t v_isSharedCheck_4134_; 
v_isSharedCheck_4134_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4134_ == 0)
{
lean_object* v_unused_4135_; lean_object* v_unused_4136_; 
v_unused_4135_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4135_);
v_unused_4136_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4136_);
v___x_4129_ = v_code_4011_;
v_isShared_4130_ = v_isSharedCheck_4134_;
goto v_resetjp_4128_;
}
else
{
lean_dec(v_code_4011_);
v___x_4129_ = lean_box(0);
v_isShared_4130_ = v_isSharedCheck_4134_;
goto v_resetjp_4128_;
}
v_resetjp_4128_:
{
lean_object* v___x_4132_; 
if (v_isShared_4130_ == 0)
{
lean_ctor_set(v___x_4129_, 1, v_a_4098_);
lean_ctor_set(v___x_4129_, 0, v_decl_4012_);
v___x_4132_ = v___x_4129_;
goto v_reusejp_4131_;
}
else
{
lean_object* v_reuseFailAlloc_4133_; 
v_reuseFailAlloc_4133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4133_, 0, v_decl_4012_);
lean_ctor_set(v_reuseFailAlloc_4133_, 1, v_a_4098_);
v___x_4132_ = v_reuseFailAlloc_4133_;
goto v_reusejp_4131_;
}
v_reusejp_4131_:
{
v___y_4108_ = v___x_4132_;
goto v___jp_4107_;
}
}
}
else
{
lean_dec(v_a_4098_);
lean_dec_ref(v_decl_4012_);
v___y_4108_ = v_code_4011_;
goto v___jp_4107_;
}
}
}
else
{
lean_object* v___x_4137_; lean_object* v___x_4138_; 
lean_dec(v_a_4098_);
lean_dec_ref(v_decl_4012_);
lean_dec_ref(v_code_4011_);
v___x_4137_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4138_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4137_);
v___y_4108_ = v___x_4138_;
goto v___jp_4107_;
}
v___jp_4107_:
{
lean_object* v___x_4109_; 
v___x_4109_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v___x_4106_, v___y_4108_, v_a_4014_, v_a_4015_, v_a_4016_, v_a_4017_, v_a_4018_, v_a_4019_);
lean_dec_ref(v___x_4106_);
if (lean_ptr_tag(v___x_4109_) == 0)
{
lean_object* v_a_4110_; 
v_a_4110_ = lean_ctor_get(v___x_4109_, 0);
lean_inc(v_a_4110_);
lean_dec_ref_known(v___x_4109_, 1);
v_k_4024_ = v_a_4110_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
else
{
lean_dec_ref_known(v_value_4022_, 2);
lean_dec(v_fvarId_4021_);
return v___x_4109_;
}
}
}
}
}
case 5:
{
lean_object* v_a_4141_; lean_object* v_args_4142_; lean_object* v___y_4144_; 
v_a_4141_ = lean_ctor_get(v___x_4097_, 0);
lean_inc(v_a_4141_);
lean_dec_ref(v___x_4097_);
v_args_4142_ = lean_ctor_get(v_value_4022_, 1);
if (lean_ptr_tag(v_code_4011_) == 0)
{
lean_object* v_decl_4147_; lean_object* v_k_4148_; size_t v___x_4149_; size_t v___x_4150_; uint8_t v___x_4151_; 
v_decl_4147_ = lean_ctor_get(v_code_4011_, 0);
v_k_4148_ = lean_ctor_get(v_code_4011_, 1);
v___x_4149_ = lean_ptr_addr(v_k_4148_);
v___x_4150_ = lean_ptr_addr(v_a_4141_);
v___x_4151_ = lean_usize_dec_eq(v___x_4149_, v___x_4150_);
if (v___x_4151_ == 0)
{
lean_object* v___x_4153_; uint8_t v_isShared_4154_; uint8_t v_isSharedCheck_4158_; 
v_isSharedCheck_4158_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4158_ == 0)
{
lean_object* v_unused_4159_; lean_object* v_unused_4160_; 
v_unused_4159_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4159_);
v_unused_4160_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4160_);
v___x_4153_ = v_code_4011_;
v_isShared_4154_ = v_isSharedCheck_4158_;
goto v_resetjp_4152_;
}
else
{
lean_dec(v_code_4011_);
v___x_4153_ = lean_box(0);
v_isShared_4154_ = v_isSharedCheck_4158_;
goto v_resetjp_4152_;
}
v_resetjp_4152_:
{
lean_object* v___x_4156_; 
if (v_isShared_4154_ == 0)
{
lean_ctor_set(v___x_4153_, 1, v_a_4141_);
lean_ctor_set(v___x_4153_, 0, v_decl_4012_);
v___x_4156_ = v___x_4153_;
goto v_reusejp_4155_;
}
else
{
lean_object* v_reuseFailAlloc_4157_; 
v_reuseFailAlloc_4157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4157_, 0, v_decl_4012_);
lean_ctor_set(v_reuseFailAlloc_4157_, 1, v_a_4141_);
v___x_4156_ = v_reuseFailAlloc_4157_;
goto v_reusejp_4155_;
}
v_reusejp_4155_:
{
v___y_4144_ = v___x_4156_;
goto v___jp_4143_;
}
}
}
else
{
size_t v___x_4161_; size_t v___x_4162_; uint8_t v___x_4163_; 
v___x_4161_ = lean_ptr_addr(v_decl_4147_);
v___x_4162_ = lean_ptr_addr(v_decl_4012_);
v___x_4163_ = lean_usize_dec_eq(v___x_4161_, v___x_4162_);
if (v___x_4163_ == 0)
{
lean_object* v___x_4165_; uint8_t v_isShared_4166_; uint8_t v_isSharedCheck_4170_; 
v_isSharedCheck_4170_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4170_ == 0)
{
lean_object* v_unused_4171_; lean_object* v_unused_4172_; 
v_unused_4171_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4171_);
v_unused_4172_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4172_);
v___x_4165_ = v_code_4011_;
v_isShared_4166_ = v_isSharedCheck_4170_;
goto v_resetjp_4164_;
}
else
{
lean_dec(v_code_4011_);
v___x_4165_ = lean_box(0);
v_isShared_4166_ = v_isSharedCheck_4170_;
goto v_resetjp_4164_;
}
v_resetjp_4164_:
{
lean_object* v___x_4168_; 
if (v_isShared_4166_ == 0)
{
lean_ctor_set(v___x_4165_, 1, v_a_4141_);
lean_ctor_set(v___x_4165_, 0, v_decl_4012_);
v___x_4168_ = v___x_4165_;
goto v_reusejp_4167_;
}
else
{
lean_object* v_reuseFailAlloc_4169_; 
v_reuseFailAlloc_4169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4169_, 0, v_decl_4012_);
lean_ctor_set(v_reuseFailAlloc_4169_, 1, v_a_4141_);
v___x_4168_ = v_reuseFailAlloc_4169_;
goto v_reusejp_4167_;
}
v_reusejp_4167_:
{
v___y_4144_ = v___x_4168_;
goto v___jp_4143_;
}
}
}
else
{
lean_dec(v_a_4141_);
lean_dec_ref(v_decl_4012_);
v___y_4144_ = v_code_4011_;
goto v___jp_4143_;
}
}
}
else
{
lean_object* v___x_4173_; lean_object* v___x_4174_; 
lean_dec(v_a_4141_);
lean_dec_ref(v_decl_4012_);
lean_dec_ref(v_code_4011_);
v___x_4173_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4174_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4173_);
v___y_4144_ = v___x_4174_;
goto v___jp_4143_;
}
v___jp_4143_:
{
lean_object* v___x_4145_; 
v___x_4145_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_4142_, v___y_4144_, v_a_4014_, v_a_4015_, v_a_4016_, v_a_4017_, v_a_4018_, v_a_4019_);
if (lean_ptr_tag(v___x_4145_) == 0)
{
lean_object* v_a_4146_; 
v_a_4146_ = lean_ctor_get(v___x_4145_, 0);
lean_inc(v_a_4146_);
lean_dec_ref_known(v___x_4145_, 1);
v_k_4024_ = v_a_4146_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
else
{
lean_dec_ref_known(v_value_4022_, 2);
lean_dec(v_fvarId_4021_);
return v___x_4145_;
}
}
}
case 6:
{
lean_object* v_a_4175_; lean_object* v_var_4176_; lean_object* v___x_4177_; lean_object* v_a_4178_; lean_object* v___x_4179_; lean_object* v_borrows_4180_; uint8_t v___x_4181_; 
v_a_4175_ = lean_ctor_get(v___x_4097_, 0);
lean_inc(v_a_4175_);
lean_dec_ref(v___x_4097_);
v_var_4176_ = lean_ctor_get(v_value_4022_, 1);
lean_inc(v_var_4176_);
v___x_4177_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_var_4176_, v_a_4175_, v_a_4014_, v_a_4015_);
v_a_4178_ = lean_ctor_get(v___x_4177_, 0);
lean_inc(v_a_4178_);
lean_dec_ref(v___x_4177_);
v___x_4179_ = lean_st_ref_get(v_a_4015_);
v_borrows_4180_ = lean_ctor_get(v___x_4179_, 1);
lean_inc_ref(v_borrows_4180_);
lean_dec(v___x_4179_);
v___x_4181_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4180_, v_fvarId_4021_);
lean_dec_ref(v_borrows_4180_);
if (v___x_4181_ == 0)
{
lean_object* v_varMap_4182_; lean_object* v___x_4183_; uint8_t v_isDefiniteRef_4184_; uint8_t v_persistent_4185_; lean_object* v___x_4186_; uint8_t v___y_4188_; 
v_varMap_4182_ = lean_ctor_get(v_a_4014_, 3);
v___x_4183_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_4182_, v_fvarId_4021_);
v_isDefiniteRef_4184_ = lean_ctor_get_uint8(v___x_4183_, sizeof(void*)*2 + 1);
v_persistent_4185_ = lean_ctor_get_uint8(v___x_4183_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_4183_);
v___x_4186_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_4184_ == 0)
{
uint8_t v___x_4190_; 
v___x_4190_ = 1;
v___y_4188_ = v___x_4190_;
goto v___jp_4187_;
}
else
{
v___y_4188_ = v___x_4181_;
goto v___jp_4187_;
}
v___jp_4187_:
{
lean_object* v___x_4189_; 
lean_inc(v_fvarId_4021_);
v___x_4189_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_4189_, 0, v_fvarId_4021_);
lean_ctor_set(v___x_4189_, 1, v___x_4186_);
lean_ctor_set(v___x_4189_, 2, v_a_4178_);
lean_ctor_set_uint8(v___x_4189_, sizeof(void*)*3, v___y_4188_);
lean_ctor_set_uint8(v___x_4189_, sizeof(void*)*3 + 1, v_persistent_4185_);
v_k_4062_ = v___x_4189_;
v___y_4063_ = v_a_4014_;
v___y_4064_ = v_a_4015_;
v___y_4065_ = v_a_4016_;
v___y_4066_ = v_a_4017_;
v___y_4067_ = v_a_4018_;
v___y_4068_ = v_a_4019_;
goto v___jp_4061_;
}
}
else
{
v_k_4062_ = v_a_4178_;
v___y_4063_ = v_a_4014_;
v___y_4064_ = v_a_4015_;
v___y_4065_ = v_a_4016_;
v___y_4066_ = v_a_4017_;
v___y_4067_ = v_a_4018_;
v___y_4068_ = v_a_4019_;
goto v___jp_4061_;
}
}
case 7:
{
lean_object* v_a_4191_; lean_object* v_var_4192_; lean_object* v___x_4193_; 
v_a_4191_ = lean_ctor_get(v___x_4097_, 0);
lean_inc(v_a_4191_);
lean_dec_ref(v___x_4097_);
v_var_4192_ = lean_ctor_get(v_value_4022_, 1);
lean_inc(v_var_4192_);
v___x_4193_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_var_4192_, v_a_4191_, v_a_4014_, v_a_4015_);
if (lean_ptr_tag(v_code_4011_) == 0)
{
lean_object* v_a_4194_; lean_object* v_decl_4195_; lean_object* v_k_4196_; size_t v___x_4197_; size_t v___x_4198_; uint8_t v___x_4199_; 
v_a_4194_ = lean_ctor_get(v___x_4193_, 0);
lean_inc(v_a_4194_);
lean_dec_ref(v___x_4193_);
v_decl_4195_ = lean_ctor_get(v_code_4011_, 0);
v_k_4196_ = lean_ctor_get(v_code_4011_, 1);
v___x_4197_ = lean_ptr_addr(v_k_4196_);
v___x_4198_ = lean_ptr_addr(v_a_4194_);
v___x_4199_ = lean_usize_dec_eq(v___x_4197_, v___x_4198_);
if (v___x_4199_ == 0)
{
lean_object* v___x_4201_; uint8_t v_isShared_4202_; uint8_t v_isSharedCheck_4206_; 
v_isSharedCheck_4206_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4206_ == 0)
{
lean_object* v_unused_4207_; lean_object* v_unused_4208_; 
v_unused_4207_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4207_);
v_unused_4208_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4208_);
v___x_4201_ = v_code_4011_;
v_isShared_4202_ = v_isSharedCheck_4206_;
goto v_resetjp_4200_;
}
else
{
lean_dec(v_code_4011_);
v___x_4201_ = lean_box(0);
v_isShared_4202_ = v_isSharedCheck_4206_;
goto v_resetjp_4200_;
}
v_resetjp_4200_:
{
lean_object* v___x_4204_; 
if (v_isShared_4202_ == 0)
{
lean_ctor_set(v___x_4201_, 1, v_a_4194_);
lean_ctor_set(v___x_4201_, 0, v_decl_4012_);
v___x_4204_ = v___x_4201_;
goto v_reusejp_4203_;
}
else
{
lean_object* v_reuseFailAlloc_4205_; 
v_reuseFailAlloc_4205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4205_, 0, v_decl_4012_);
lean_ctor_set(v_reuseFailAlloc_4205_, 1, v_a_4194_);
v___x_4204_ = v_reuseFailAlloc_4205_;
goto v_reusejp_4203_;
}
v_reusejp_4203_:
{
v_k_4024_ = v___x_4204_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
}
}
else
{
size_t v___x_4209_; size_t v___x_4210_; uint8_t v___x_4211_; 
v___x_4209_ = lean_ptr_addr(v_decl_4195_);
v___x_4210_ = lean_ptr_addr(v_decl_4012_);
v___x_4211_ = lean_usize_dec_eq(v___x_4209_, v___x_4210_);
if (v___x_4211_ == 0)
{
lean_object* v___x_4213_; uint8_t v_isShared_4214_; uint8_t v_isSharedCheck_4218_; 
v_isSharedCheck_4218_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4218_ == 0)
{
lean_object* v_unused_4219_; lean_object* v_unused_4220_; 
v_unused_4219_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4219_);
v_unused_4220_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4220_);
v___x_4213_ = v_code_4011_;
v_isShared_4214_ = v_isSharedCheck_4218_;
goto v_resetjp_4212_;
}
else
{
lean_dec(v_code_4011_);
v___x_4213_ = lean_box(0);
v_isShared_4214_ = v_isSharedCheck_4218_;
goto v_resetjp_4212_;
}
v_resetjp_4212_:
{
lean_object* v___x_4216_; 
if (v_isShared_4214_ == 0)
{
lean_ctor_set(v___x_4213_, 1, v_a_4194_);
lean_ctor_set(v___x_4213_, 0, v_decl_4012_);
v___x_4216_ = v___x_4213_;
goto v_reusejp_4215_;
}
else
{
lean_object* v_reuseFailAlloc_4217_; 
v_reuseFailAlloc_4217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4217_, 0, v_decl_4012_);
lean_ctor_set(v_reuseFailAlloc_4217_, 1, v_a_4194_);
v___x_4216_ = v_reuseFailAlloc_4217_;
goto v_reusejp_4215_;
}
v_reusejp_4215_:
{
v_k_4024_ = v___x_4216_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
}
}
else
{
lean_dec(v_a_4194_);
lean_dec_ref(v_decl_4012_);
v_k_4024_ = v_code_4011_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
}
}
else
{
lean_object* v___x_4221_; lean_object* v___x_4222_; 
lean_dec_ref(v___x_4193_);
lean_dec_ref(v_decl_4012_);
lean_dec_ref(v_code_4011_);
v___x_4221_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4222_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4221_);
v_k_4024_ = v___x_4222_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
}
case 8:
{
lean_object* v_a_4223_; lean_object* v_var_4224_; lean_object* v___x_4225_; 
v_a_4223_ = lean_ctor_get(v___x_4097_, 0);
lean_inc(v_a_4223_);
lean_dec_ref(v___x_4097_);
v_var_4224_ = lean_ctor_get(v_value_4022_, 2);
lean_inc(v_var_4224_);
v___x_4225_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_var_4224_, v_a_4223_, v_a_4014_, v_a_4015_);
if (lean_ptr_tag(v_code_4011_) == 0)
{
lean_object* v_a_4226_; lean_object* v_decl_4227_; lean_object* v_k_4228_; size_t v___x_4229_; size_t v___x_4230_; uint8_t v___x_4231_; 
v_a_4226_ = lean_ctor_get(v___x_4225_, 0);
lean_inc(v_a_4226_);
lean_dec_ref(v___x_4225_);
v_decl_4227_ = lean_ctor_get(v_code_4011_, 0);
v_k_4228_ = lean_ctor_get(v_code_4011_, 1);
v___x_4229_ = lean_ptr_addr(v_k_4228_);
v___x_4230_ = lean_ptr_addr(v_a_4226_);
v___x_4231_ = lean_usize_dec_eq(v___x_4229_, v___x_4230_);
if (v___x_4231_ == 0)
{
lean_object* v___x_4233_; uint8_t v_isShared_4234_; uint8_t v_isSharedCheck_4238_; 
v_isSharedCheck_4238_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4238_ == 0)
{
lean_object* v_unused_4239_; lean_object* v_unused_4240_; 
v_unused_4239_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4239_);
v_unused_4240_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4240_);
v___x_4233_ = v_code_4011_;
v_isShared_4234_ = v_isSharedCheck_4238_;
goto v_resetjp_4232_;
}
else
{
lean_dec(v_code_4011_);
v___x_4233_ = lean_box(0);
v_isShared_4234_ = v_isSharedCheck_4238_;
goto v_resetjp_4232_;
}
v_resetjp_4232_:
{
lean_object* v___x_4236_; 
if (v_isShared_4234_ == 0)
{
lean_ctor_set(v___x_4233_, 1, v_a_4226_);
lean_ctor_set(v___x_4233_, 0, v_decl_4012_);
v___x_4236_ = v___x_4233_;
goto v_reusejp_4235_;
}
else
{
lean_object* v_reuseFailAlloc_4237_; 
v_reuseFailAlloc_4237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4237_, 0, v_decl_4012_);
lean_ctor_set(v_reuseFailAlloc_4237_, 1, v_a_4226_);
v___x_4236_ = v_reuseFailAlloc_4237_;
goto v_reusejp_4235_;
}
v_reusejp_4235_:
{
v_k_4024_ = v___x_4236_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
}
}
else
{
size_t v___x_4241_; size_t v___x_4242_; uint8_t v___x_4243_; 
v___x_4241_ = lean_ptr_addr(v_decl_4227_);
v___x_4242_ = lean_ptr_addr(v_decl_4012_);
v___x_4243_ = lean_usize_dec_eq(v___x_4241_, v___x_4242_);
if (v___x_4243_ == 0)
{
lean_object* v___x_4245_; uint8_t v_isShared_4246_; uint8_t v_isSharedCheck_4250_; 
v_isSharedCheck_4250_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4250_ == 0)
{
lean_object* v_unused_4251_; lean_object* v_unused_4252_; 
v_unused_4251_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4251_);
v_unused_4252_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4252_);
v___x_4245_ = v_code_4011_;
v_isShared_4246_ = v_isSharedCheck_4250_;
goto v_resetjp_4244_;
}
else
{
lean_dec(v_code_4011_);
v___x_4245_ = lean_box(0);
v_isShared_4246_ = v_isSharedCheck_4250_;
goto v_resetjp_4244_;
}
v_resetjp_4244_:
{
lean_object* v___x_4248_; 
if (v_isShared_4246_ == 0)
{
lean_ctor_set(v___x_4245_, 1, v_a_4226_);
lean_ctor_set(v___x_4245_, 0, v_decl_4012_);
v___x_4248_ = v___x_4245_;
goto v_reusejp_4247_;
}
else
{
lean_object* v_reuseFailAlloc_4249_; 
v_reuseFailAlloc_4249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4249_, 0, v_decl_4012_);
lean_ctor_set(v_reuseFailAlloc_4249_, 1, v_a_4226_);
v___x_4248_ = v_reuseFailAlloc_4249_;
goto v_reusejp_4247_;
}
v_reusejp_4247_:
{
v_k_4024_ = v___x_4248_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
}
}
else
{
lean_dec(v_a_4226_);
lean_dec_ref(v_decl_4012_);
v_k_4024_ = v_code_4011_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
}
}
else
{
lean_object* v___x_4253_; lean_object* v___x_4254_; 
lean_dec_ref(v___x_4225_);
lean_dec_ref(v_decl_4012_);
lean_dec_ref(v_code_4011_);
v___x_4253_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4254_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4253_);
v_k_4024_ = v___x_4254_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
}
case 9:
{
lean_object* v_a_4255_; lean_object* v_fn_4256_; lean_object* v_args_4257_; lean_object* v___y_4259_; lean_object* v___y_4260_; lean_object* v___y_4261_; lean_object* v___y_4262_; lean_object* v___y_4263_; lean_object* v___y_4264_; lean_object* v___y_4265_; lean_object* v___y_4266_; lean_object* v___x_4269_; 
v_a_4255_ = lean_ctor_get(v___x_4097_, 0);
lean_inc(v_a_4255_);
lean_dec_ref(v___x_4097_);
v_fn_4256_ = lean_ctor_get(v_value_4022_, 0);
v_args_4257_ = lean_ctor_get(v_value_4022_, 1);
lean_inc(v_fn_4256_);
v___x_4269_ = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_4256_, v_a_4019_);
if (lean_ptr_tag(v___x_4269_) == 0)
{
lean_object* v_a_4270_; uint8_t v___x_4271_; lean_object* v___y_4273_; lean_object* v___y_4274_; lean_object* v_value_4275_; lean_object* v___y_4276_; lean_object* v___y_4277_; lean_object* v___y_4278_; lean_object* v___y_4279_; lean_object* v___y_4280_; lean_object* v___y_4281_; uint8_t v___y_4321_; lean_object* v___y_4322_; lean_object* v___y_4323_; lean_object* v___y_4324_; uint8_t v___y_4332_; uint8_t v___y_4333_; lean_object* v___y_4334_; lean_object* v___y_4335_; lean_object* v___y_4336_; lean_object* v___y_4344_; 
v_a_4270_ = lean_ctor_get(v___x_4269_, 0);
lean_inc(v_a_4270_);
lean_dec_ref_known(v___x_4269_, 1);
v___x_4271_ = 1;
if (!lean_is_scalar(v_a_4270_))
{
lean_object* v_val_4371_; 
v_val_4371_ = lean_ctor_get(v_a_4270_, 0);
lean_inc(v_val_4371_);
lean_dec_ref_known(v_a_4270_, 1);
v___y_4344_ = v_val_4371_;
goto v___jp_4343_;
}
else
{
lean_object* v___x_4369_; lean_object* v___x_4370_; 
v___x_4369_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11);
v___x_4370_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1(v___x_4369_);
v___y_4344_ = v___x_4370_;
goto v___jp_4343_;
}
v___jp_4272_:
{
lean_object* v___x_4282_; 
v___x_4282_ = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_4271_, v_decl_4012_, v_value_4275_, v___y_4279_);
if (lean_ptr_tag(v___x_4282_) == 0)
{
if (lean_ptr_tag(v_code_4011_) == 0)
{
lean_object* v_a_4283_; lean_object* v_decl_4284_; lean_object* v_k_4285_; size_t v___x_4286_; size_t v___x_4287_; uint8_t v___x_4288_; 
v_a_4283_ = lean_ctor_get(v___x_4282_, 0);
lean_inc(v_a_4283_);
lean_dec_ref_known(v___x_4282_, 1);
v_decl_4284_ = lean_ctor_get(v_code_4011_, 0);
v_k_4285_ = lean_ctor_get(v_code_4011_, 1);
v___x_4286_ = lean_ptr_addr(v_k_4285_);
v___x_4287_ = lean_ptr_addr(v___y_4274_);
v___x_4288_ = lean_usize_dec_eq(v___x_4286_, v___x_4287_);
if (v___x_4288_ == 0)
{
lean_object* v___x_4290_; uint8_t v_isShared_4291_; uint8_t v_isSharedCheck_4295_; 
v_isSharedCheck_4295_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4295_ == 0)
{
lean_object* v_unused_4296_; lean_object* v_unused_4297_; 
v_unused_4296_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4296_);
v_unused_4297_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4297_);
v___x_4290_ = v_code_4011_;
v_isShared_4291_ = v_isSharedCheck_4295_;
goto v_resetjp_4289_;
}
else
{
lean_dec(v_code_4011_);
v___x_4290_ = lean_box(0);
v_isShared_4291_ = v_isSharedCheck_4295_;
goto v_resetjp_4289_;
}
v_resetjp_4289_:
{
lean_object* v___x_4293_; 
if (v_isShared_4291_ == 0)
{
lean_ctor_set(v___x_4290_, 1, v___y_4274_);
lean_ctor_set(v___x_4290_, 0, v_a_4283_);
v___x_4293_ = v___x_4290_;
goto v_reusejp_4292_;
}
else
{
lean_object* v_reuseFailAlloc_4294_; 
v_reuseFailAlloc_4294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4294_, 0, v_a_4283_);
lean_ctor_set(v_reuseFailAlloc_4294_, 1, v___y_4274_);
v___x_4293_ = v_reuseFailAlloc_4294_;
goto v_reusejp_4292_;
}
v_reusejp_4292_:
{
v___y_4259_ = v___y_4281_;
v___y_4260_ = v___y_4276_;
v___y_4261_ = v___y_4280_;
v___y_4262_ = v___y_4278_;
v___y_4263_ = v___y_4279_;
v___y_4264_ = v___y_4273_;
v___y_4265_ = v___y_4277_;
v___y_4266_ = v___x_4293_;
goto v___jp_4258_;
}
}
}
else
{
size_t v___x_4298_; size_t v___x_4299_; uint8_t v___x_4300_; 
v___x_4298_ = lean_ptr_addr(v_decl_4284_);
v___x_4299_ = lean_ptr_addr(v_a_4283_);
v___x_4300_ = lean_usize_dec_eq(v___x_4298_, v___x_4299_);
if (v___x_4300_ == 0)
{
lean_object* v___x_4302_; uint8_t v_isShared_4303_; uint8_t v_isSharedCheck_4307_; 
v_isSharedCheck_4307_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4307_ == 0)
{
lean_object* v_unused_4308_; lean_object* v_unused_4309_; 
v_unused_4308_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4308_);
v_unused_4309_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4309_);
v___x_4302_ = v_code_4011_;
v_isShared_4303_ = v_isSharedCheck_4307_;
goto v_resetjp_4301_;
}
else
{
lean_dec(v_code_4011_);
v___x_4302_ = lean_box(0);
v_isShared_4303_ = v_isSharedCheck_4307_;
goto v_resetjp_4301_;
}
v_resetjp_4301_:
{
lean_object* v___x_4305_; 
if (v_isShared_4303_ == 0)
{
lean_ctor_set(v___x_4302_, 1, v___y_4274_);
lean_ctor_set(v___x_4302_, 0, v_a_4283_);
v___x_4305_ = v___x_4302_;
goto v_reusejp_4304_;
}
else
{
lean_object* v_reuseFailAlloc_4306_; 
v_reuseFailAlloc_4306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4306_, 0, v_a_4283_);
lean_ctor_set(v_reuseFailAlloc_4306_, 1, v___y_4274_);
v___x_4305_ = v_reuseFailAlloc_4306_;
goto v_reusejp_4304_;
}
v_reusejp_4304_:
{
v___y_4259_ = v___y_4281_;
v___y_4260_ = v___y_4276_;
v___y_4261_ = v___y_4280_;
v___y_4262_ = v___y_4278_;
v___y_4263_ = v___y_4279_;
v___y_4264_ = v___y_4273_;
v___y_4265_ = v___y_4277_;
v___y_4266_ = v___x_4305_;
goto v___jp_4258_;
}
}
}
else
{
lean_dec(v_a_4283_);
lean_dec_ref(v___y_4274_);
v___y_4259_ = v___y_4281_;
v___y_4260_ = v___y_4276_;
v___y_4261_ = v___y_4280_;
v___y_4262_ = v___y_4278_;
v___y_4263_ = v___y_4279_;
v___y_4264_ = v___y_4273_;
v___y_4265_ = v___y_4277_;
v___y_4266_ = v_code_4011_;
goto v___jp_4258_;
}
}
}
else
{
lean_object* v___x_4310_; lean_object* v___x_4311_; 
lean_dec_ref_known(v___x_4282_, 1);
lean_dec_ref(v___y_4274_);
lean_dec_ref(v_code_4011_);
v___x_4310_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4311_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4310_);
v___y_4259_ = v___y_4281_;
v___y_4260_ = v___y_4276_;
v___y_4261_ = v___y_4280_;
v___y_4262_ = v___y_4278_;
v___y_4263_ = v___y_4279_;
v___y_4264_ = v___y_4273_;
v___y_4265_ = v___y_4277_;
v___y_4266_ = v___x_4311_;
goto v___jp_4258_;
}
}
else
{
lean_object* v_a_4312_; lean_object* v___x_4314_; uint8_t v_isShared_4315_; uint8_t v_isSharedCheck_4319_; 
lean_dec_ref(v___y_4274_);
lean_dec_ref(v___y_4273_);
lean_dec_ref_known(v_value_4022_, 2);
lean_dec(v_fvarId_4021_);
lean_dec_ref(v_code_4011_);
v_a_4312_ = lean_ctor_get(v___x_4282_, 0);
v_isSharedCheck_4319_ = !lean_is_exclusive(v___x_4282_);
if (v_isSharedCheck_4319_ == 0)
{
v___x_4314_ = v___x_4282_;
v_isShared_4315_ = v_isSharedCheck_4319_;
goto v_resetjp_4313_;
}
else
{
lean_inc(v_a_4312_);
lean_dec(v___x_4282_);
v___x_4314_ = lean_box(0);
v_isShared_4315_ = v_isSharedCheck_4319_;
goto v_resetjp_4313_;
}
v_resetjp_4313_:
{
lean_object* v___x_4317_; 
if (v_isShared_4315_ == 0)
{
v___x_4317_ = v___x_4314_;
goto v_reusejp_4316_;
}
else
{
lean_object* v_reuseFailAlloc_4318_; 
v_reuseFailAlloc_4318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4318_, 0, v_a_4312_);
v___x_4317_ = v_reuseFailAlloc_4318_;
goto v_reusejp_4316_;
}
v_reusejp_4316_:
{
return v___x_4317_;
}
}
}
}
v___jp_4320_:
{
lean_object* v___x_4325_; lean_object* v___x_4326_; uint8_t v___x_4327_; 
v___x_4325_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__3));
lean_inc_ref(v___y_4324_);
v___x_4326_ = l_Lean_Name_mkStr2(v___y_4324_, v___x_4325_);
v___x_4327_ = lean_name_eq(v_fn_4256_, v___x_4326_);
lean_dec(v___x_4326_);
if (v___x_4327_ == 0)
{
lean_inc_ref(v_value_4022_);
v___y_4273_ = v___y_4322_;
v___y_4274_ = v___y_4323_;
v_value_4275_ = v_value_4022_;
v___y_4276_ = v_a_4014_;
v___y_4277_ = v_a_4015_;
v___y_4278_ = v_a_4016_;
v___y_4279_ = v_a_4017_;
v___y_4280_ = v_a_4018_;
v___y_4281_ = v_a_4019_;
goto v___jp_4272_;
}
else
{
if (v___y_4321_ == 0)
{
lean_inc_ref(v_value_4022_);
v___y_4273_ = v___y_4322_;
v___y_4274_ = v___y_4323_;
v_value_4275_ = v_value_4022_;
v___y_4276_ = v_a_4014_;
v___y_4277_ = v_a_4015_;
v___y_4278_ = v_a_4016_;
v___y_4279_ = v_a_4017_;
v___y_4280_ = v_a_4018_;
v___y_4281_ = v_a_4019_;
goto v___jp_4272_;
}
else
{
lean_object* v___x_4328_; lean_object* v___x_4329_; lean_object* v___x_4330_; 
v___x_4328_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__3));
lean_inc_ref(v___y_4324_);
v___x_4329_ = l_Lean_Name_mkStr2(v___y_4324_, v___x_4328_);
lean_inc_ref(v_args_4257_);
v___x_4330_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_4330_, 0, v___x_4329_);
lean_ctor_set(v___x_4330_, 1, v_args_4257_);
v___y_4273_ = v___y_4322_;
v___y_4274_ = v___y_4323_;
v_value_4275_ = v___x_4330_;
v___y_4276_ = v_a_4014_;
v___y_4277_ = v_a_4015_;
v___y_4278_ = v_a_4016_;
v___y_4279_ = v_a_4017_;
v___y_4280_ = v_a_4018_;
v___y_4281_ = v_a_4019_;
goto v___jp_4272_;
}
}
}
v___jp_4331_:
{
lean_object* v___x_4337_; lean_object* v___x_4338_; uint8_t v___x_4339_; 
v___x_4337_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__2));
lean_inc_ref(v___y_4336_);
v___x_4338_ = l_Lean_Name_mkStr2(v___y_4336_, v___x_4337_);
v___x_4339_ = lean_name_eq(v_fn_4256_, v___x_4338_);
lean_dec(v___x_4338_);
if (v___x_4339_ == 0)
{
v___y_4321_ = v___y_4333_;
v___y_4322_ = v___y_4334_;
v___y_4323_ = v___y_4335_;
v___y_4324_ = v___y_4336_;
goto v___jp_4320_;
}
else
{
if (v___y_4332_ == 0)
{
v___y_4321_ = v___y_4333_;
v___y_4322_ = v___y_4334_;
v___y_4323_ = v___y_4335_;
v___y_4324_ = v___y_4336_;
goto v___jp_4320_;
}
else
{
lean_object* v___x_4340_; lean_object* v___x_4341_; lean_object* v___x_4342_; 
v___x_4340_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__4));
lean_inc_ref(v___y_4336_);
v___x_4341_ = l_Lean_Name_mkStr2(v___y_4336_, v___x_4340_);
lean_inc_ref(v_args_4257_);
v___x_4342_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_4342_, 0, v___x_4341_);
lean_ctor_set(v___x_4342_, 1, v_args_4257_);
v___y_4273_ = v___y_4334_;
v___y_4274_ = v___y_4335_;
v_value_4275_ = v___x_4342_;
v___y_4276_ = v_a_4014_;
v___y_4277_ = v_a_4015_;
v___y_4278_ = v_a_4016_;
v___y_4279_ = v_a_4017_;
v___y_4280_ = v_a_4018_;
v___y_4281_ = v_a_4019_;
goto v___jp_4272_;
}
}
}
v___jp_4343_:
{
lean_object* v_params_4345_; lean_object* v___x_4346_; 
v_params_4345_ = lean_ctor_get(v___y_4344_, 3);
lean_inc_ref_n(v_params_4345_, 2);
lean_dec_ref(v___y_4344_);
v___x_4346_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(v_args_4257_, v_params_4345_, v_a_4255_, v_a_4014_, v_a_4015_, v_a_4016_, v_a_4017_, v_a_4018_, v_a_4019_);
if (lean_ptr_tag(v___x_4346_) == 0)
{
lean_object* v_a_4347_; lean_object* v___x_4348_; lean_object* v_borrows_4349_; uint8_t v___x_4350_; lean_object* v___x_4351_; lean_object* v_borrows_4352_; uint8_t v___x_4353_; lean_object* v___x_4354_; lean_object* v_borrows_4355_; lean_object* v___x_4357_; uint8_t v_isShared_4358_; uint8_t v_isSharedCheck_4367_; 
v_a_4347_ = lean_ctor_get(v___x_4346_, 0);
lean_inc(v_a_4347_);
lean_dec_ref_known(v___x_4346_, 1);
v___x_4348_ = lean_st_ref_get(v_a_4015_);
v_borrows_4349_ = lean_ctor_get(v___x_4348_, 1);
lean_inc_ref(v_borrows_4349_);
lean_dec(v___x_4348_);
v___x_4350_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4349_, v_fvarId_4021_);
lean_dec_ref(v_borrows_4349_);
v___x_4351_ = lean_st_ref_get(v_a_4015_);
v_borrows_4352_ = lean_ctor_get(v___x_4351_, 1);
lean_inc_ref(v_borrows_4352_);
lean_dec(v___x_4351_);
v___x_4353_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4352_, v_fvarId_4021_);
lean_dec_ref(v_borrows_4352_);
v___x_4354_ = lean_st_ref_get(v_a_4015_);
v_borrows_4355_ = lean_ctor_get(v___x_4354_, 1);
v_isSharedCheck_4367_ = !lean_is_exclusive(v___x_4354_);
if (v_isSharedCheck_4367_ == 0)
{
lean_object* v_unused_4368_; 
v_unused_4368_ = lean_ctor_get(v___x_4354_, 0);
lean_dec(v_unused_4368_);
v___x_4357_ = v___x_4354_;
v_isShared_4358_ = v_isSharedCheck_4367_;
goto v_resetjp_4356_;
}
else
{
lean_inc(v_borrows_4355_);
lean_dec(v___x_4354_);
v___x_4357_ = lean_box(0);
v_isShared_4358_ = v_isSharedCheck_4367_;
goto v_resetjp_4356_;
}
v_resetjp_4356_:
{
uint8_t v___x_4359_; lean_object* v___x_4360_; lean_object* v___x_4361_; uint8_t v___x_4362_; 
v___x_4359_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4355_, v_fvarId_4021_);
lean_dec_ref(v_borrows_4355_);
v___x_4360_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__0));
v___x_4361_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__5));
v___x_4362_ = lean_name_eq(v_fn_4256_, v___x_4361_);
if (v___x_4362_ == 0)
{
lean_del_object(v___x_4357_);
v___y_4332_ = v___x_4353_;
v___y_4333_ = v___x_4359_;
v___y_4334_ = v_params_4345_;
v___y_4335_ = v_a_4347_;
v___y_4336_ = v___x_4360_;
goto v___jp_4331_;
}
else
{
if (v___x_4350_ == 0)
{
lean_del_object(v___x_4357_);
v___y_4332_ = v___x_4353_;
v___y_4333_ = v___x_4359_;
v___y_4334_ = v_params_4345_;
v___y_4335_ = v_a_4347_;
v___y_4336_ = v___x_4360_;
goto v___jp_4331_;
}
else
{
lean_object* v___x_4363_; lean_object* v___x_4365_; 
v___x_4363_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__7));
lean_inc_ref(v_args_4257_);
if (v_isShared_4358_ == 0)
{
lean_ctor_set_tag(v___x_4357_, 9);
lean_ctor_set(v___x_4357_, 1, v_args_4257_);
lean_ctor_set(v___x_4357_, 0, v___x_4363_);
v___x_4365_ = v___x_4357_;
goto v_reusejp_4364_;
}
else
{
lean_object* v_reuseFailAlloc_4366_; 
v_reuseFailAlloc_4366_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4366_, 0, v___x_4363_);
lean_ctor_set(v_reuseFailAlloc_4366_, 1, v_args_4257_);
v___x_4365_ = v_reuseFailAlloc_4366_;
goto v_reusejp_4364_;
}
v_reusejp_4364_:
{
v___y_4273_ = v_params_4345_;
v___y_4274_ = v_a_4347_;
v_value_4275_ = v___x_4365_;
v___y_4276_ = v_a_4014_;
v___y_4277_ = v_a_4015_;
v___y_4278_ = v_a_4016_;
v___y_4279_ = v_a_4017_;
v___y_4280_ = v_a_4018_;
v___y_4281_ = v_a_4019_;
goto v___jp_4272_;
}
}
}
}
}
else
{
lean_dec_ref(v_params_4345_);
lean_dec_ref_known(v_value_4022_, 2);
lean_dec(v_fvarId_4021_);
lean_dec_ref(v_decl_4012_);
lean_dec_ref(v_code_4011_);
return v___x_4346_;
}
}
}
else
{
lean_object* v_a_4372_; lean_object* v___x_4374_; uint8_t v_isShared_4375_; uint8_t v_isSharedCheck_4379_; 
lean_dec_ref_known(v_value_4022_, 2);
lean_dec(v_a_4255_);
lean_dec(v_fvarId_4021_);
lean_dec_ref(v_decl_4012_);
lean_dec_ref(v_code_4011_);
v_a_4372_ = lean_ctor_get(v___x_4269_, 0);
v_isSharedCheck_4379_ = !lean_is_exclusive(v___x_4269_);
if (v_isSharedCheck_4379_ == 0)
{
v___x_4374_ = v___x_4269_;
v_isShared_4375_ = v_isSharedCheck_4379_;
goto v_resetjp_4373_;
}
else
{
lean_inc(v_a_4372_);
lean_dec(v___x_4269_);
v___x_4374_ = lean_box(0);
v_isShared_4375_ = v_isSharedCheck_4379_;
goto v_resetjp_4373_;
}
v_resetjp_4373_:
{
lean_object* v___x_4377_; 
if (v_isShared_4375_ == 0)
{
v___x_4377_ = v___x_4374_;
goto v_reusejp_4376_;
}
else
{
lean_object* v_reuseFailAlloc_4378_; 
v_reuseFailAlloc_4378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4378_, 0, v_a_4372_);
v___x_4377_ = v_reuseFailAlloc_4378_;
goto v_reusejp_4376_;
}
v_reusejp_4376_:
{
return v___x_4377_;
}
}
}
v___jp_4258_:
{
lean_object* v___x_4267_; 
v___x_4267_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_4257_, v___y_4264_, v___y_4266_, v___y_4260_, v___y_4265_, v___y_4262_, v___y_4263_, v___y_4261_, v___y_4259_);
if (lean_ptr_tag(v___x_4267_) == 0)
{
lean_object* v_a_4268_; 
v_a_4268_ = lean_ctor_get(v___x_4267_, 0);
lean_inc(v_a_4268_);
lean_dec_ref_known(v___x_4267_, 1);
v_k_4024_ = v_a_4268_;
v___y_4025_ = v___y_4260_;
v___y_4026_ = v___y_4265_;
v___y_4027_ = v___y_4262_;
v___y_4028_ = v___y_4263_;
v___y_4029_ = v___y_4261_;
v___y_4030_ = v___y_4259_;
goto v___jp_4023_;
}
else
{
lean_dec_ref_known(v_value_4022_, 2);
lean_dec(v_fvarId_4021_);
return v___x_4267_;
}
}
}
case 10:
{
lean_object* v_a_4380_; lean_object* v_args_4381_; lean_object* v___y_4383_; 
v_a_4380_ = lean_ctor_get(v___x_4097_, 0);
lean_inc(v_a_4380_);
lean_dec_ref(v___x_4097_);
v_args_4381_ = lean_ctor_get(v_value_4022_, 1);
if (lean_ptr_tag(v_code_4011_) == 0)
{
lean_object* v_decl_4386_; lean_object* v_k_4387_; size_t v___x_4388_; size_t v___x_4389_; uint8_t v___x_4390_; 
v_decl_4386_ = lean_ctor_get(v_code_4011_, 0);
v_k_4387_ = lean_ctor_get(v_code_4011_, 1);
v___x_4388_ = lean_ptr_addr(v_k_4387_);
v___x_4389_ = lean_ptr_addr(v_a_4380_);
v___x_4390_ = lean_usize_dec_eq(v___x_4388_, v___x_4389_);
if (v___x_4390_ == 0)
{
lean_object* v___x_4392_; uint8_t v_isShared_4393_; uint8_t v_isSharedCheck_4397_; 
v_isSharedCheck_4397_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4397_ == 0)
{
lean_object* v_unused_4398_; lean_object* v_unused_4399_; 
v_unused_4398_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4398_);
v_unused_4399_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4399_);
v___x_4392_ = v_code_4011_;
v_isShared_4393_ = v_isSharedCheck_4397_;
goto v_resetjp_4391_;
}
else
{
lean_dec(v_code_4011_);
v___x_4392_ = lean_box(0);
v_isShared_4393_ = v_isSharedCheck_4397_;
goto v_resetjp_4391_;
}
v_resetjp_4391_:
{
lean_object* v___x_4395_; 
if (v_isShared_4393_ == 0)
{
lean_ctor_set(v___x_4392_, 1, v_a_4380_);
lean_ctor_set(v___x_4392_, 0, v_decl_4012_);
v___x_4395_ = v___x_4392_;
goto v_reusejp_4394_;
}
else
{
lean_object* v_reuseFailAlloc_4396_; 
v_reuseFailAlloc_4396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4396_, 0, v_decl_4012_);
lean_ctor_set(v_reuseFailAlloc_4396_, 1, v_a_4380_);
v___x_4395_ = v_reuseFailAlloc_4396_;
goto v_reusejp_4394_;
}
v_reusejp_4394_:
{
v___y_4383_ = v___x_4395_;
goto v___jp_4382_;
}
}
}
else
{
size_t v___x_4400_; size_t v___x_4401_; uint8_t v___x_4402_; 
v___x_4400_ = lean_ptr_addr(v_decl_4386_);
v___x_4401_ = lean_ptr_addr(v_decl_4012_);
v___x_4402_ = lean_usize_dec_eq(v___x_4400_, v___x_4401_);
if (v___x_4402_ == 0)
{
lean_object* v___x_4404_; uint8_t v_isShared_4405_; uint8_t v_isSharedCheck_4409_; 
v_isSharedCheck_4409_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4409_ == 0)
{
lean_object* v_unused_4410_; lean_object* v_unused_4411_; 
v_unused_4410_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4410_);
v_unused_4411_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4411_);
v___x_4404_ = v_code_4011_;
v_isShared_4405_ = v_isSharedCheck_4409_;
goto v_resetjp_4403_;
}
else
{
lean_dec(v_code_4011_);
v___x_4404_ = lean_box(0);
v_isShared_4405_ = v_isSharedCheck_4409_;
goto v_resetjp_4403_;
}
v_resetjp_4403_:
{
lean_object* v___x_4407_; 
if (v_isShared_4405_ == 0)
{
lean_ctor_set(v___x_4404_, 1, v_a_4380_);
lean_ctor_set(v___x_4404_, 0, v_decl_4012_);
v___x_4407_ = v___x_4404_;
goto v_reusejp_4406_;
}
else
{
lean_object* v_reuseFailAlloc_4408_; 
v_reuseFailAlloc_4408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4408_, 0, v_decl_4012_);
lean_ctor_set(v_reuseFailAlloc_4408_, 1, v_a_4380_);
v___x_4407_ = v_reuseFailAlloc_4408_;
goto v_reusejp_4406_;
}
v_reusejp_4406_:
{
v___y_4383_ = v___x_4407_;
goto v___jp_4382_;
}
}
}
else
{
lean_dec(v_a_4380_);
lean_dec_ref(v_decl_4012_);
v___y_4383_ = v_code_4011_;
goto v___jp_4382_;
}
}
}
else
{
lean_object* v___x_4412_; lean_object* v___x_4413_; 
lean_dec(v_a_4380_);
lean_dec_ref(v_decl_4012_);
lean_dec_ref(v_code_4011_);
v___x_4412_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4413_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4412_);
v___y_4383_ = v___x_4413_;
goto v___jp_4382_;
}
v___jp_4382_:
{
lean_object* v___x_4384_; 
v___x_4384_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_4381_, v___y_4383_, v_a_4014_, v_a_4015_, v_a_4016_, v_a_4017_, v_a_4018_, v_a_4019_);
if (lean_ptr_tag(v___x_4384_) == 0)
{
lean_object* v_a_4385_; 
v_a_4385_ = lean_ctor_get(v___x_4384_, 0);
lean_inc(v_a_4385_);
lean_dec_ref_known(v___x_4384_, 1);
v_k_4024_ = v_a_4385_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
else
{
lean_dec_ref_known(v_value_4022_, 2);
lean_dec(v_fvarId_4021_);
return v___x_4384_;
}
}
}
case 12:
{
lean_object* v_a_4414_; lean_object* v_args_4415_; lean_object* v___y_4417_; 
v_a_4414_ = lean_ctor_get(v___x_4097_, 0);
lean_inc(v_a_4414_);
lean_dec_ref(v___x_4097_);
v_args_4415_ = lean_ctor_get(v_value_4022_, 2);
if (lean_ptr_tag(v_code_4011_) == 0)
{
lean_object* v_decl_4420_; lean_object* v_k_4421_; size_t v___x_4422_; size_t v___x_4423_; uint8_t v___x_4424_; 
v_decl_4420_ = lean_ctor_get(v_code_4011_, 0);
v_k_4421_ = lean_ctor_get(v_code_4011_, 1);
v___x_4422_ = lean_ptr_addr(v_k_4421_);
v___x_4423_ = lean_ptr_addr(v_a_4414_);
v___x_4424_ = lean_usize_dec_eq(v___x_4422_, v___x_4423_);
if (v___x_4424_ == 0)
{
lean_object* v___x_4426_; uint8_t v_isShared_4427_; uint8_t v_isSharedCheck_4431_; 
v_isSharedCheck_4431_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4431_ == 0)
{
lean_object* v_unused_4432_; lean_object* v_unused_4433_; 
v_unused_4432_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4432_);
v_unused_4433_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4433_);
v___x_4426_ = v_code_4011_;
v_isShared_4427_ = v_isSharedCheck_4431_;
goto v_resetjp_4425_;
}
else
{
lean_dec(v_code_4011_);
v___x_4426_ = lean_box(0);
v_isShared_4427_ = v_isSharedCheck_4431_;
goto v_resetjp_4425_;
}
v_resetjp_4425_:
{
lean_object* v___x_4429_; 
if (v_isShared_4427_ == 0)
{
lean_ctor_set(v___x_4426_, 1, v_a_4414_);
lean_ctor_set(v___x_4426_, 0, v_decl_4012_);
v___x_4429_ = v___x_4426_;
goto v_reusejp_4428_;
}
else
{
lean_object* v_reuseFailAlloc_4430_; 
v_reuseFailAlloc_4430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4430_, 0, v_decl_4012_);
lean_ctor_set(v_reuseFailAlloc_4430_, 1, v_a_4414_);
v___x_4429_ = v_reuseFailAlloc_4430_;
goto v_reusejp_4428_;
}
v_reusejp_4428_:
{
v___y_4417_ = v___x_4429_;
goto v___jp_4416_;
}
}
}
else
{
size_t v___x_4434_; size_t v___x_4435_; uint8_t v___x_4436_; 
v___x_4434_ = lean_ptr_addr(v_decl_4420_);
v___x_4435_ = lean_ptr_addr(v_decl_4012_);
v___x_4436_ = lean_usize_dec_eq(v___x_4434_, v___x_4435_);
if (v___x_4436_ == 0)
{
lean_object* v___x_4438_; uint8_t v_isShared_4439_; uint8_t v_isSharedCheck_4443_; 
v_isSharedCheck_4443_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4443_ == 0)
{
lean_object* v_unused_4444_; lean_object* v_unused_4445_; 
v_unused_4444_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4444_);
v_unused_4445_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4445_);
v___x_4438_ = v_code_4011_;
v_isShared_4439_ = v_isSharedCheck_4443_;
goto v_resetjp_4437_;
}
else
{
lean_dec(v_code_4011_);
v___x_4438_ = lean_box(0);
v_isShared_4439_ = v_isSharedCheck_4443_;
goto v_resetjp_4437_;
}
v_resetjp_4437_:
{
lean_object* v___x_4441_; 
if (v_isShared_4439_ == 0)
{
lean_ctor_set(v___x_4438_, 1, v_a_4414_);
lean_ctor_set(v___x_4438_, 0, v_decl_4012_);
v___x_4441_ = v___x_4438_;
goto v_reusejp_4440_;
}
else
{
lean_object* v_reuseFailAlloc_4442_; 
v_reuseFailAlloc_4442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4442_, 0, v_decl_4012_);
lean_ctor_set(v_reuseFailAlloc_4442_, 1, v_a_4414_);
v___x_4441_ = v_reuseFailAlloc_4442_;
goto v_reusejp_4440_;
}
v_reusejp_4440_:
{
v___y_4417_ = v___x_4441_;
goto v___jp_4416_;
}
}
}
else
{
lean_dec(v_a_4414_);
lean_dec_ref(v_decl_4012_);
v___y_4417_ = v_code_4011_;
goto v___jp_4416_;
}
}
}
else
{
lean_object* v___x_4446_; lean_object* v___x_4447_; 
lean_dec(v_a_4414_);
lean_dec_ref(v_decl_4012_);
lean_dec_ref(v_code_4011_);
v___x_4446_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4447_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4446_);
v___y_4417_ = v___x_4447_;
goto v___jp_4416_;
}
v___jp_4416_:
{
lean_object* v___x_4418_; 
v___x_4418_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_4415_, v___y_4417_, v_a_4014_, v_a_4015_, v_a_4016_, v_a_4017_, v_a_4018_, v_a_4019_);
if (lean_ptr_tag(v___x_4418_) == 0)
{
lean_object* v_a_4419_; 
v_a_4419_ = lean_ctor_get(v___x_4418_, 0);
lean_inc(v_a_4419_);
lean_dec_ref_known(v___x_4418_, 1);
v_k_4024_ = v_a_4419_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
else
{
lean_dec_ref_known(v_value_4022_, 3);
lean_dec(v_fvarId_4021_);
return v___x_4418_;
}
}
}
case 14:
{
lean_object* v_a_4448_; lean_object* v_fvarId_4449_; lean_object* v___x_4450_; 
v_a_4448_ = lean_ctor_get(v___x_4097_, 0);
lean_inc(v_a_4448_);
lean_dec_ref(v___x_4097_);
v_fvarId_4449_ = lean_ctor_get(v_value_4022_, 0);
lean_inc(v_fvarId_4449_);
v___x_4450_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_4449_, v_a_4448_, v_a_4014_, v_a_4015_);
if (lean_ptr_tag(v_code_4011_) == 0)
{
lean_object* v_a_4451_; lean_object* v_decl_4452_; lean_object* v_k_4453_; size_t v___x_4454_; size_t v___x_4455_; uint8_t v___x_4456_; 
v_a_4451_ = lean_ctor_get(v___x_4450_, 0);
lean_inc(v_a_4451_);
lean_dec_ref(v___x_4450_);
v_decl_4452_ = lean_ctor_get(v_code_4011_, 0);
v_k_4453_ = lean_ctor_get(v_code_4011_, 1);
v___x_4454_ = lean_ptr_addr(v_k_4453_);
v___x_4455_ = lean_ptr_addr(v_a_4451_);
v___x_4456_ = lean_usize_dec_eq(v___x_4454_, v___x_4455_);
if (v___x_4456_ == 0)
{
lean_object* v___x_4458_; uint8_t v_isShared_4459_; uint8_t v_isSharedCheck_4463_; 
v_isSharedCheck_4463_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4463_ == 0)
{
lean_object* v_unused_4464_; lean_object* v_unused_4465_; 
v_unused_4464_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4464_);
v_unused_4465_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4465_);
v___x_4458_ = v_code_4011_;
v_isShared_4459_ = v_isSharedCheck_4463_;
goto v_resetjp_4457_;
}
else
{
lean_dec(v_code_4011_);
v___x_4458_ = lean_box(0);
v_isShared_4459_ = v_isSharedCheck_4463_;
goto v_resetjp_4457_;
}
v_resetjp_4457_:
{
lean_object* v___x_4461_; 
if (v_isShared_4459_ == 0)
{
lean_ctor_set(v___x_4458_, 1, v_a_4451_);
lean_ctor_set(v___x_4458_, 0, v_decl_4012_);
v___x_4461_ = v___x_4458_;
goto v_reusejp_4460_;
}
else
{
lean_object* v_reuseFailAlloc_4462_; 
v_reuseFailAlloc_4462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4462_, 0, v_decl_4012_);
lean_ctor_set(v_reuseFailAlloc_4462_, 1, v_a_4451_);
v___x_4461_ = v_reuseFailAlloc_4462_;
goto v_reusejp_4460_;
}
v_reusejp_4460_:
{
v_k_4024_ = v___x_4461_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
}
}
else
{
size_t v___x_4466_; size_t v___x_4467_; uint8_t v___x_4468_; 
v___x_4466_ = lean_ptr_addr(v_decl_4452_);
v___x_4467_ = lean_ptr_addr(v_decl_4012_);
v___x_4468_ = lean_usize_dec_eq(v___x_4466_, v___x_4467_);
if (v___x_4468_ == 0)
{
lean_object* v___x_4470_; uint8_t v_isShared_4471_; uint8_t v_isSharedCheck_4475_; 
v_isSharedCheck_4475_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4475_ == 0)
{
lean_object* v_unused_4476_; lean_object* v_unused_4477_; 
v_unused_4476_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4476_);
v_unused_4477_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4477_);
v___x_4470_ = v_code_4011_;
v_isShared_4471_ = v_isSharedCheck_4475_;
goto v_resetjp_4469_;
}
else
{
lean_dec(v_code_4011_);
v___x_4470_ = lean_box(0);
v_isShared_4471_ = v_isSharedCheck_4475_;
goto v_resetjp_4469_;
}
v_resetjp_4469_:
{
lean_object* v___x_4473_; 
if (v_isShared_4471_ == 0)
{
lean_ctor_set(v___x_4470_, 1, v_a_4451_);
lean_ctor_set(v___x_4470_, 0, v_decl_4012_);
v___x_4473_ = v___x_4470_;
goto v_reusejp_4472_;
}
else
{
lean_object* v_reuseFailAlloc_4474_; 
v_reuseFailAlloc_4474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4474_, 0, v_decl_4012_);
lean_ctor_set(v_reuseFailAlloc_4474_, 1, v_a_4451_);
v___x_4473_ = v_reuseFailAlloc_4474_;
goto v_reusejp_4472_;
}
v_reusejp_4472_:
{
v_k_4024_ = v___x_4473_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
}
}
else
{
lean_dec(v_a_4451_);
lean_dec_ref(v_decl_4012_);
v_k_4024_ = v_code_4011_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
}
}
else
{
lean_object* v___x_4478_; lean_object* v___x_4479_; 
lean_dec_ref(v___x_4450_);
lean_dec_ref(v_decl_4012_);
lean_dec_ref(v_code_4011_);
v___x_4478_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4479_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4478_);
v_k_4024_ = v___x_4479_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
}
case 15:
{
lean_object* v___x_4480_; lean_object* v___x_4481_; 
lean_dec_ref(v___x_4097_);
lean_dec_ref(v_decl_4012_);
lean_dec_ref(v_code_4011_);
v___x_4480_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13);
v___x_4481_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(v___x_4480_, v_a_4014_, v_a_4015_, v_a_4016_, v_a_4017_, v_a_4018_, v_a_4019_);
if (lean_ptr_tag(v___x_4481_) == 0)
{
lean_object* v_a_4482_; 
v_a_4482_ = lean_ctor_get(v___x_4481_, 0);
lean_inc(v_a_4482_);
lean_dec_ref_known(v___x_4481_, 1);
v_k_4024_ = v_a_4482_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
else
{
lean_dec_ref_known(v_value_4022_, 1);
lean_dec(v_fvarId_4021_);
return v___x_4481_;
}
}
default: 
{
if (lean_ptr_tag(v_code_4011_) == 0)
{
lean_object* v_a_4483_; lean_object* v_decl_4484_; lean_object* v_k_4485_; size_t v___x_4486_; size_t v___x_4487_; uint8_t v___x_4488_; 
v_a_4483_ = lean_ctor_get(v___x_4097_, 0);
lean_inc(v_a_4483_);
lean_dec_ref(v___x_4097_);
v_decl_4484_ = lean_ctor_get(v_code_4011_, 0);
v_k_4485_ = lean_ctor_get(v_code_4011_, 1);
v___x_4486_ = lean_ptr_addr(v_k_4485_);
v___x_4487_ = lean_ptr_addr(v_a_4483_);
v___x_4488_ = lean_usize_dec_eq(v___x_4486_, v___x_4487_);
if (v___x_4488_ == 0)
{
lean_object* v___x_4490_; uint8_t v_isShared_4491_; uint8_t v_isSharedCheck_4495_; 
v_isSharedCheck_4495_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4495_ == 0)
{
lean_object* v_unused_4496_; lean_object* v_unused_4497_; 
v_unused_4496_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4496_);
v_unused_4497_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4497_);
v___x_4490_ = v_code_4011_;
v_isShared_4491_ = v_isSharedCheck_4495_;
goto v_resetjp_4489_;
}
else
{
lean_dec(v_code_4011_);
v___x_4490_ = lean_box(0);
v_isShared_4491_ = v_isSharedCheck_4495_;
goto v_resetjp_4489_;
}
v_resetjp_4489_:
{
lean_object* v___x_4493_; 
if (v_isShared_4491_ == 0)
{
lean_ctor_set(v___x_4490_, 1, v_a_4483_);
lean_ctor_set(v___x_4490_, 0, v_decl_4012_);
v___x_4493_ = v___x_4490_;
goto v_reusejp_4492_;
}
else
{
lean_object* v_reuseFailAlloc_4494_; 
v_reuseFailAlloc_4494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4494_, 0, v_decl_4012_);
lean_ctor_set(v_reuseFailAlloc_4494_, 1, v_a_4483_);
v___x_4493_ = v_reuseFailAlloc_4494_;
goto v_reusejp_4492_;
}
v_reusejp_4492_:
{
v_k_4024_ = v___x_4493_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
}
}
else
{
size_t v___x_4498_; size_t v___x_4499_; uint8_t v___x_4500_; 
v___x_4498_ = lean_ptr_addr(v_decl_4484_);
v___x_4499_ = lean_ptr_addr(v_decl_4012_);
v___x_4500_ = lean_usize_dec_eq(v___x_4498_, v___x_4499_);
if (v___x_4500_ == 0)
{
lean_object* v___x_4502_; uint8_t v_isShared_4503_; uint8_t v_isSharedCheck_4507_; 
v_isSharedCheck_4507_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4507_ == 0)
{
lean_object* v_unused_4508_; lean_object* v_unused_4509_; 
v_unused_4508_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4508_);
v_unused_4509_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4509_);
v___x_4502_ = v_code_4011_;
v_isShared_4503_ = v_isSharedCheck_4507_;
goto v_resetjp_4501_;
}
else
{
lean_dec(v_code_4011_);
v___x_4502_ = lean_box(0);
v_isShared_4503_ = v_isSharedCheck_4507_;
goto v_resetjp_4501_;
}
v_resetjp_4501_:
{
lean_object* v___x_4505_; 
if (v_isShared_4503_ == 0)
{
lean_ctor_set(v___x_4502_, 1, v_a_4483_);
lean_ctor_set(v___x_4502_, 0, v_decl_4012_);
v___x_4505_ = v___x_4502_;
goto v_reusejp_4504_;
}
else
{
lean_object* v_reuseFailAlloc_4506_; 
v_reuseFailAlloc_4506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4506_, 0, v_decl_4012_);
lean_ctor_set(v_reuseFailAlloc_4506_, 1, v_a_4483_);
v___x_4505_ = v_reuseFailAlloc_4506_;
goto v_reusejp_4504_;
}
v_reusejp_4504_:
{
v_k_4024_ = v___x_4505_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
}
}
else
{
lean_dec(v_a_4483_);
lean_dec_ref(v_decl_4012_);
v_k_4024_ = v_code_4011_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
}
}
else
{
lean_object* v___x_4510_; lean_object* v___x_4511_; 
lean_dec_ref(v___x_4097_);
lean_dec_ref(v_decl_4012_);
lean_dec_ref(v_code_4011_);
v___x_4510_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4511_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4510_);
v_k_4024_ = v___x_4511_;
v___y_4025_ = v_a_4014_;
v___y_4026_ = v_a_4015_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
goto v___jp_4023_;
}
}
}
v___jp_4023_:
{
lean_object* v___x_4031_; 
v___x_4031_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue(v_value_4022_, v___y_4025_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_, v___y_4030_);
if (lean_ptr_tag(v___x_4031_) == 0)
{
lean_object* v___x_4033_; uint8_t v_isShared_4034_; uint8_t v_isSharedCheck_4051_; 
v_isSharedCheck_4051_ = !lean_is_exclusive(v___x_4031_);
if (v_isSharedCheck_4051_ == 0)
{
lean_object* v_unused_4052_; 
v_unused_4052_ = lean_ctor_get(v___x_4031_, 0);
lean_dec(v_unused_4052_);
v___x_4033_ = v___x_4031_;
v_isShared_4034_ = v_isSharedCheck_4051_;
goto v_resetjp_4032_;
}
else
{
lean_dec(v___x_4031_);
v___x_4033_ = lean_box(0);
v_isShared_4034_ = v_isSharedCheck_4051_;
goto v_resetjp_4032_;
}
v_resetjp_4032_:
{
lean_object* v___x_4035_; lean_object* v_vars_4036_; lean_object* v_borrows_4037_; lean_object* v___x_4039_; uint8_t v_isShared_4040_; uint8_t v_isSharedCheck_4050_; 
v___x_4035_ = lean_st_ref_take(v___y_4026_);
v_vars_4036_ = lean_ctor_get(v___x_4035_, 0);
v_borrows_4037_ = lean_ctor_get(v___x_4035_, 1);
v_isSharedCheck_4050_ = !lean_is_exclusive(v___x_4035_);
if (v_isSharedCheck_4050_ == 0)
{
v___x_4039_ = v___x_4035_;
v_isShared_4040_ = v_isSharedCheck_4050_;
goto v_resetjp_4038_;
}
else
{
lean_inc(v_borrows_4037_);
lean_inc(v_vars_4036_);
lean_dec(v___x_4035_);
v___x_4039_ = lean_box(0);
v_isShared_4040_ = v_isSharedCheck_4050_;
goto v_resetjp_4038_;
}
v_resetjp_4038_:
{
lean_object* v_vars_4041_; lean_object* v_borrows_4042_; lean_object* v___x_4044_; 
v_vars_4041_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_vars_4036_, v_fvarId_4021_);
v_borrows_4042_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_borrows_4037_, v_fvarId_4021_);
lean_dec(v_fvarId_4021_);
if (v_isShared_4040_ == 0)
{
lean_ctor_set(v___x_4039_, 1, v_borrows_4042_);
lean_ctor_set(v___x_4039_, 0, v_vars_4041_);
v___x_4044_ = v___x_4039_;
goto v_reusejp_4043_;
}
else
{
lean_object* v_reuseFailAlloc_4049_; 
v_reuseFailAlloc_4049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4049_, 0, v_vars_4041_);
lean_ctor_set(v_reuseFailAlloc_4049_, 1, v_borrows_4042_);
v___x_4044_ = v_reuseFailAlloc_4049_;
goto v_reusejp_4043_;
}
v_reusejp_4043_:
{
lean_object* v___x_4045_; lean_object* v___x_4047_; 
v___x_4045_ = lean_st_ref_put(v___y_4026_, v___x_4044_);
if (v_isShared_4034_ == 0)
{
lean_ctor_set(v___x_4033_, 0, v_k_4024_);
v___x_4047_ = v___x_4033_;
goto v_reusejp_4046_;
}
else
{
lean_object* v_reuseFailAlloc_4048_; 
v_reuseFailAlloc_4048_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4048_, 0, v_k_4024_);
v___x_4047_ = v_reuseFailAlloc_4048_;
goto v_reusejp_4046_;
}
v_reusejp_4046_:
{
return v___x_4047_;
}
}
}
}
}
else
{
lean_object* v_a_4053_; lean_object* v___x_4055_; uint8_t v_isShared_4056_; uint8_t v_isSharedCheck_4060_; 
lean_dec_ref(v_k_4024_);
lean_dec(v_fvarId_4021_);
v_a_4053_ = lean_ctor_get(v___x_4031_, 0);
v_isSharedCheck_4060_ = !lean_is_exclusive(v___x_4031_);
if (v_isSharedCheck_4060_ == 0)
{
v___x_4055_ = v___x_4031_;
v_isShared_4056_ = v_isSharedCheck_4060_;
goto v_resetjp_4054_;
}
else
{
lean_inc(v_a_4053_);
lean_dec(v___x_4031_);
v___x_4055_ = lean_box(0);
v_isShared_4056_ = v_isSharedCheck_4060_;
goto v_resetjp_4054_;
}
v_resetjp_4054_:
{
lean_object* v___x_4058_; 
if (v_isShared_4056_ == 0)
{
v___x_4058_ = v___x_4055_;
goto v_reusejp_4057_;
}
else
{
lean_object* v_reuseFailAlloc_4059_; 
v_reuseFailAlloc_4059_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4059_, 0, v_a_4053_);
v___x_4058_ = v_reuseFailAlloc_4059_;
goto v_reusejp_4057_;
}
v_reusejp_4057_:
{
return v___x_4058_;
}
}
}
}
v___jp_4061_:
{
if (lean_ptr_tag(v_code_4011_) == 0)
{
lean_object* v_decl_4069_; lean_object* v_k_4070_; size_t v___x_4071_; size_t v___x_4072_; uint8_t v___x_4073_; 
v_decl_4069_ = lean_ctor_get(v_code_4011_, 0);
v_k_4070_ = lean_ctor_get(v_code_4011_, 1);
v___x_4071_ = lean_ptr_addr(v_k_4070_);
v___x_4072_ = lean_ptr_addr(v_k_4062_);
v___x_4073_ = lean_usize_dec_eq(v___x_4071_, v___x_4072_);
if (v___x_4073_ == 0)
{
lean_object* v___x_4075_; uint8_t v_isShared_4076_; uint8_t v_isSharedCheck_4080_; 
v_isSharedCheck_4080_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4080_ == 0)
{
lean_object* v_unused_4081_; lean_object* v_unused_4082_; 
v_unused_4081_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4081_);
v_unused_4082_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4082_);
v___x_4075_ = v_code_4011_;
v_isShared_4076_ = v_isSharedCheck_4080_;
goto v_resetjp_4074_;
}
else
{
lean_dec(v_code_4011_);
v___x_4075_ = lean_box(0);
v_isShared_4076_ = v_isSharedCheck_4080_;
goto v_resetjp_4074_;
}
v_resetjp_4074_:
{
lean_object* v___x_4078_; 
if (v_isShared_4076_ == 0)
{
lean_ctor_set(v___x_4075_, 1, v_k_4062_);
lean_ctor_set(v___x_4075_, 0, v_decl_4012_);
v___x_4078_ = v___x_4075_;
goto v_reusejp_4077_;
}
else
{
lean_object* v_reuseFailAlloc_4079_; 
v_reuseFailAlloc_4079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4079_, 0, v_decl_4012_);
lean_ctor_set(v_reuseFailAlloc_4079_, 1, v_k_4062_);
v___x_4078_ = v_reuseFailAlloc_4079_;
goto v_reusejp_4077_;
}
v_reusejp_4077_:
{
v_k_4024_ = v___x_4078_;
v___y_4025_ = v___y_4063_;
v___y_4026_ = v___y_4064_;
v___y_4027_ = v___y_4065_;
v___y_4028_ = v___y_4066_;
v___y_4029_ = v___y_4067_;
v___y_4030_ = v___y_4068_;
goto v___jp_4023_;
}
}
}
else
{
size_t v___x_4083_; size_t v___x_4084_; uint8_t v___x_4085_; 
v___x_4083_ = lean_ptr_addr(v_decl_4069_);
v___x_4084_ = lean_ptr_addr(v_decl_4012_);
v___x_4085_ = lean_usize_dec_eq(v___x_4083_, v___x_4084_);
if (v___x_4085_ == 0)
{
lean_object* v___x_4087_; uint8_t v_isShared_4088_; uint8_t v_isSharedCheck_4092_; 
v_isSharedCheck_4092_ = !lean_is_exclusive(v_code_4011_);
if (v_isSharedCheck_4092_ == 0)
{
lean_object* v_unused_4093_; lean_object* v_unused_4094_; 
v_unused_4093_ = lean_ctor_get(v_code_4011_, 1);
lean_dec(v_unused_4093_);
v_unused_4094_ = lean_ctor_get(v_code_4011_, 0);
lean_dec(v_unused_4094_);
v___x_4087_ = v_code_4011_;
v_isShared_4088_ = v_isSharedCheck_4092_;
goto v_resetjp_4086_;
}
else
{
lean_dec(v_code_4011_);
v___x_4087_ = lean_box(0);
v_isShared_4088_ = v_isSharedCheck_4092_;
goto v_resetjp_4086_;
}
v_resetjp_4086_:
{
lean_object* v___x_4090_; 
if (v_isShared_4088_ == 0)
{
lean_ctor_set(v___x_4087_, 1, v_k_4062_);
lean_ctor_set(v___x_4087_, 0, v_decl_4012_);
v___x_4090_ = v___x_4087_;
goto v_reusejp_4089_;
}
else
{
lean_object* v_reuseFailAlloc_4091_; 
v_reuseFailAlloc_4091_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4091_, 0, v_decl_4012_);
lean_ctor_set(v_reuseFailAlloc_4091_, 1, v_k_4062_);
v___x_4090_ = v_reuseFailAlloc_4091_;
goto v_reusejp_4089_;
}
v_reusejp_4089_:
{
v_k_4024_ = v___x_4090_;
v___y_4025_ = v___y_4063_;
v___y_4026_ = v___y_4064_;
v___y_4027_ = v___y_4065_;
v___y_4028_ = v___y_4066_;
v___y_4029_ = v___y_4067_;
v___y_4030_ = v___y_4068_;
goto v___jp_4023_;
}
}
}
else
{
lean_dec_ref(v_k_4062_);
lean_dec_ref(v_decl_4012_);
v_k_4024_ = v_code_4011_;
v___y_4025_ = v___y_4063_;
v___y_4026_ = v___y_4064_;
v___y_4027_ = v___y_4065_;
v___y_4028_ = v___y_4066_;
v___y_4029_ = v___y_4067_;
v___y_4030_ = v___y_4068_;
goto v___jp_4023_;
}
}
}
else
{
lean_object* v___x_4095_; lean_object* v___x_4096_; 
lean_dec_ref(v_k_4062_);
lean_dec_ref(v_decl_4012_);
lean_dec_ref(v_code_4011_);
v___x_4095_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4096_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4095_);
v_k_4024_ = v___x_4096_;
v___y_4025_ = v___y_4063_;
v___y_4026_ = v___y_4064_;
v___y_4027_ = v___y_4065_;
v___y_4028_ = v___y_4066_;
v___y_4029_ = v___y_4067_;
v___y_4030_ = v___y_4068_;
goto v___jp_4023_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___boxed(lean_object* v_code_4512_, lean_object* v_decl_4513_, lean_object* v_k_4514_, lean_object* v_a_4515_, lean_object* v_a_4516_, lean_object* v_a_4517_, lean_object* v_a_4518_, lean_object* v_a_4519_, lean_object* v_a_4520_, lean_object* v_a_4521_){
_start:
{
lean_object* v_res_4522_; 
v_res_4522_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(v_code_4512_, v_decl_4513_, v_k_4514_, v_a_4515_, v_a_4516_, v_a_4517_, v_a_4518_, v_a_4519_, v_a_4520_);
lean_dec(v_a_4520_);
lean_dec_ref(v_a_4519_);
lean_dec(v_a_4518_);
lean_dec_ref(v_a_4517_);
lean_dec(v_a_4516_);
lean_dec_ref(v_a_4515_);
return v_res_4522_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0(void){
_start:
{
lean_object* v___x_4523_; 
v___x_4523_ = l_Lean_Compiler_LCNF_instInhabitedFunDecl_default__1___redArg();
return v___x_4523_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5(lean_object* v_msg_4524_){
_start:
{
lean_object* v___x_4525_; lean_object* v___x_4526_; 
v___x_4525_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0);
v___x_4526_ = lean_panic_fn_borrowed(v___x_4525_, v_msg_4524_);
return v___x_4526_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(lean_object* v_a_4527_, lean_object* v_b_4528_, lean_object* v_x_4529_){
_start:
{
if (!lean_is_scalar(v_x_4529_))
{
lean_object* v_key_4530_; lean_object* v_value_4531_; lean_object* v_tail_4532_; lean_object* v___x_4534_; uint8_t v_isShared_4535_; uint8_t v_isSharedCheck_4544_; 
v_key_4530_ = lean_ctor_get(v_x_4529_, 0);
v_value_4531_ = lean_ctor_get(v_x_4529_, 1);
v_tail_4532_ = lean_ctor_get(v_x_4529_, 2);
v_isSharedCheck_4544_ = !lean_is_exclusive(v_x_4529_);
if (v_isSharedCheck_4544_ == 0)
{
v___x_4534_ = v_x_4529_;
v_isShared_4535_ = v_isSharedCheck_4544_;
goto v_resetjp_4533_;
}
else
{
lean_inc(v_tail_4532_);
lean_inc(v_value_4531_);
lean_inc(v_key_4530_);
lean_dec(v_x_4529_);
v___x_4534_ = lean_box(0);
v_isShared_4535_ = v_isSharedCheck_4544_;
goto v_resetjp_4533_;
}
v_resetjp_4533_:
{
uint8_t v___x_4536_; 
v___x_4536_ = l_Lean_instBEqFVarId_beq(v_key_4530_, v_a_4527_);
if (v___x_4536_ == 0)
{
lean_object* v___x_4537_; lean_object* v___x_4539_; 
v___x_4537_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(v_a_4527_, v_b_4528_, v_tail_4532_);
if (v_isShared_4535_ == 0)
{
lean_ctor_set(v___x_4534_, 2, v___x_4537_);
v___x_4539_ = v___x_4534_;
goto v_reusejp_4538_;
}
else
{
lean_object* v_reuseFailAlloc_4540_; 
v_reuseFailAlloc_4540_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4540_, 0, v_key_4530_);
lean_ctor_set(v_reuseFailAlloc_4540_, 1, v_value_4531_);
lean_ctor_set(v_reuseFailAlloc_4540_, 2, v___x_4537_);
v___x_4539_ = v_reuseFailAlloc_4540_;
goto v_reusejp_4538_;
}
v_reusejp_4538_:
{
return v___x_4539_;
}
}
else
{
lean_object* v___x_4542_; 
lean_dec(v_value_4531_);
lean_dec(v_key_4530_);
if (v_isShared_4535_ == 0)
{
lean_ctor_set(v___x_4534_, 1, v_b_4528_);
lean_ctor_set(v___x_4534_, 0, v_a_4527_);
v___x_4542_ = v___x_4534_;
goto v_reusejp_4541_;
}
else
{
lean_object* v_reuseFailAlloc_4543_; 
v_reuseFailAlloc_4543_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4543_, 0, v_a_4527_);
lean_ctor_set(v_reuseFailAlloc_4543_, 1, v_b_4528_);
lean_ctor_set(v_reuseFailAlloc_4543_, 2, v_tail_4532_);
v___x_4542_ = v_reuseFailAlloc_4543_;
goto v_reusejp_4541_;
}
v_reusejp_4541_:
{
return v___x_4542_;
}
}
}
}
else
{
lean_dec(v_b_4528_);
lean_dec(v_a_4527_);
return v_x_4529_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(lean_object* v_m_4545_, lean_object* v_a_4546_, lean_object* v_b_4547_){
_start:
{
lean_object* v_size_4548_; lean_object* v_buckets_4549_; lean_object* v___x_4551_; uint8_t v_isShared_4552_; uint8_t v_isSharedCheck_4592_; 
v_size_4548_ = lean_ctor_get(v_m_4545_, 0);
v_buckets_4549_ = lean_ctor_get(v_m_4545_, 1);
v_isSharedCheck_4592_ = !lean_is_exclusive(v_m_4545_);
if (v_isSharedCheck_4592_ == 0)
{
v___x_4551_ = v_m_4545_;
v_isShared_4552_ = v_isSharedCheck_4592_;
goto v_resetjp_4550_;
}
else
{
lean_inc(v_buckets_4549_);
lean_inc(v_size_4548_);
lean_dec(v_m_4545_);
v___x_4551_ = lean_box(0);
v_isShared_4552_ = v_isSharedCheck_4592_;
goto v_resetjp_4550_;
}
v_resetjp_4550_:
{
lean_object* v___x_4553_; uint64_t v___x_4554_; uint64_t v___x_4555_; uint64_t v___x_4556_; uint64_t v_fold_4557_; uint64_t v___x_4558_; uint64_t v___x_4559_; uint64_t v___x_4560_; size_t v___x_4561_; size_t v___x_4562_; size_t v___x_4563_; size_t v___x_4564_; size_t v___x_4565_; lean_object* v_bkt_4566_; uint8_t v___x_4567_; 
v___x_4553_ = lean_array_get_size(v_buckets_4549_);
v___x_4554_ = l_Lean_instHashableFVarId_hash(v_a_4546_);
v___x_4555_ = 32ULL;
v___x_4556_ = lean_uint64_shift_right(v___x_4554_, v___x_4555_);
v_fold_4557_ = lean_uint64_xor(v___x_4554_, v___x_4556_);
v___x_4558_ = 16ULL;
v___x_4559_ = lean_uint64_shift_right(v_fold_4557_, v___x_4558_);
v___x_4560_ = lean_uint64_xor(v_fold_4557_, v___x_4559_);
v___x_4561_ = lean_uint64_to_usize(v___x_4560_);
v___x_4562_ = lean_usize_of_nat(v___x_4553_);
v___x_4563_ = ((size_t)1ULL);
v___x_4564_ = lean_usize_sub(v___x_4562_, v___x_4563_);
v___x_4565_ = lean_usize_land(v___x_4561_, v___x_4564_);
v_bkt_4566_ = lean_array_uget_borrowed(v_buckets_4549_, v___x_4565_);
v___x_4567_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_4546_, v_bkt_4566_);
if (v___x_4567_ == 0)
{
lean_object* v___x_4568_; lean_object* v_size_x27_4569_; lean_object* v___x_4570_; lean_object* v_buckets_x27_4571_; lean_object* v___x_4572_; lean_object* v___x_4573_; lean_object* v___x_4574_; lean_object* v___x_4575_; lean_object* v___x_4576_; uint8_t v___x_4577_; 
v___x_4568_ = lean_unsigned_to_nat(1u);
v_size_x27_4569_ = lean_nat_add(v_size_4548_, v___x_4568_);
lean_dec(v_size_4548_);
lean_inc(v_bkt_4566_);
v___x_4570_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4570_, 0, v_a_4546_);
lean_ctor_set(v___x_4570_, 1, v_b_4547_);
lean_ctor_set(v___x_4570_, 2, v_bkt_4566_);
v_buckets_x27_4571_ = lean_array_uset(v_buckets_4549_, v___x_4565_, v___x_4570_);
v___x_4572_ = lean_unsigned_to_nat(4u);
v___x_4573_ = lean_nat_mul(v_size_x27_4569_, v___x_4572_);
v___x_4574_ = lean_unsigned_to_nat(3u);
v___x_4575_ = lean_nat_div(v___x_4573_, v___x_4574_);
lean_dec(v___x_4573_);
v___x_4576_ = lean_array_get_size(v_buckets_x27_4571_);
v___x_4577_ = lean_nat_dec_le(v___x_4575_, v___x_4576_);
lean_dec(v___x_4575_);
if (v___x_4577_ == 0)
{
lean_object* v_val_4578_; lean_object* v___x_4580_; 
v_val_4578_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1___redArg(v_buckets_x27_4571_);
if (v_isShared_4552_ == 0)
{
lean_ctor_set(v___x_4551_, 1, v_val_4578_);
lean_ctor_set(v___x_4551_, 0, v_size_x27_4569_);
v___x_4580_ = v___x_4551_;
goto v_reusejp_4579_;
}
else
{
lean_object* v_reuseFailAlloc_4581_; 
v_reuseFailAlloc_4581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4581_, 0, v_size_x27_4569_);
lean_ctor_set(v_reuseFailAlloc_4581_, 1, v_val_4578_);
v___x_4580_ = v_reuseFailAlloc_4581_;
goto v_reusejp_4579_;
}
v_reusejp_4579_:
{
return v___x_4580_;
}
}
else
{
lean_object* v___x_4583_; 
if (v_isShared_4552_ == 0)
{
lean_ctor_set(v___x_4551_, 1, v_buckets_x27_4571_);
lean_ctor_set(v___x_4551_, 0, v_size_x27_4569_);
v___x_4583_ = v___x_4551_;
goto v_reusejp_4582_;
}
else
{
lean_object* v_reuseFailAlloc_4584_; 
v_reuseFailAlloc_4584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4584_, 0, v_size_x27_4569_);
lean_ctor_set(v_reuseFailAlloc_4584_, 1, v_buckets_x27_4571_);
v___x_4583_ = v_reuseFailAlloc_4584_;
goto v_reusejp_4582_;
}
v_reusejp_4582_:
{
return v___x_4583_;
}
}
}
else
{
lean_object* v___x_4585_; lean_object* v_buckets_x27_4586_; lean_object* v___x_4587_; lean_object* v___x_4588_; lean_object* v___x_4590_; 
lean_inc(v_bkt_4566_);
v___x_4585_ = lean_box(0);
v_buckets_x27_4586_ = lean_array_uset(v_buckets_4549_, v___x_4565_, v___x_4585_);
v___x_4587_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(v_a_4546_, v_b_4547_, v_bkt_4566_);
v___x_4588_ = lean_array_uset(v_buckets_x27_4586_, v___x_4565_, v___x_4587_);
if (v_isShared_4552_ == 0)
{
lean_ctor_set(v___x_4551_, 1, v___x_4588_);
v___x_4590_ = v___x_4551_;
goto v_reusejp_4589_;
}
else
{
lean_object* v_reuseFailAlloc_4591_; 
v_reuseFailAlloc_4591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4591_, 0, v_size_4548_);
lean_ctor_set(v_reuseFailAlloc_4591_, 1, v___x_4588_);
v___x_4590_ = v_reuseFailAlloc_4591_;
goto v_reusejp_4589_;
}
v_reusejp_4589_:
{
return v___x_4590_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__2(lean_object* v_a_4593_, lean_object* v_a_4594_){
_start:
{
if (!lean_is_scalar(v_a_4593_))
{
lean_object* v_key_4596_; lean_object* v_value_4597_; lean_object* v_tail_4598_; lean_object* v_r_4599_; 
v_key_4596_ = lean_ctor_get(v_a_4593_, 0);
lean_inc(v_key_4596_);
v_value_4597_ = lean_ctor_get(v_a_4593_, 1);
lean_inc(v_value_4597_);
v_tail_4598_ = lean_ctor_get(v_a_4593_, 2);
lean_inc(v_tail_4598_);
lean_dec_ref_known(v_a_4593_, 3);
v_r_4599_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(v_a_4594_, v_key_4596_, v_value_4597_);
v_a_4593_ = v_tail_4598_;
v_a_4594_ = v_r_4599_;
goto _start;
}
else
{
lean_object* v___x_4595_; 
v___x_4595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4595_, 0, v_a_4594_);
return v___x_4595_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(lean_object* v_as_4601_, size_t v_sz_4602_, size_t v_i_4603_, lean_object* v_b_4604_){
_start:
{
uint8_t v___x_4605_; 
v___x_4605_ = lean_usize_dec_lt(v_i_4603_, v_sz_4602_);
if (v___x_4605_ == 0)
{
return v_b_4604_;
}
else
{
lean_object* v_a_4606_; lean_object* v___x_4607_; 
v_a_4606_ = lean_array_uget_borrowed(v_as_4601_, v_i_4603_);
lean_inc(v_a_4606_);
v___x_4607_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__2(v_a_4606_, v_b_4604_);
if (lean_ptr_tag(v___x_4607_) == 0)
{
lean_object* v_a_4608_; 
v_a_4608_ = lean_ctor_get(v___x_4607_, 0);
lean_inc(v_a_4608_);
lean_dec_ref_known(v___x_4607_, 1);
return v_a_4608_;
}
else
{
lean_object* v_a_4609_; size_t v___x_4610_; size_t v___x_4611_; 
v_a_4609_ = lean_ctor_get(v___x_4607_, 0);
lean_inc(v_a_4609_);
lean_dec_ref_known(v___x_4607_, 1);
v___x_4610_ = ((size_t)1ULL);
v___x_4611_ = lean_usize_add(v_i_4603_, v___x_4610_);
v_i_4603_ = v___x_4611_;
v_b_4604_ = v_a_4609_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3___boxed(lean_object* v_as_4613_, lean_object* v_sz_4614_, lean_object* v_i_4615_, lean_object* v_b_4616_){
_start:
{
size_t v_sz_boxed_4617_; size_t v_i_boxed_4618_; lean_object* v_res_4619_; 
v_sz_boxed_4617_ = lean_unbox_usize(v_sz_4614_);
lean_dec(v_sz_4614_);
v_i_boxed_4618_ = lean_unbox_usize(v_i_4615_);
lean_dec(v_i_4615_);
v_res_4619_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(v_as_4613_, v_sz_boxed_4617_, v_i_boxed_4618_, v_b_4616_);
lean_dec_ref(v_as_4613_);
return v_res_4619_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(lean_object* v_m_4620_, lean_object* v_l_4621_){
_start:
{
lean_object* v_buckets_4622_; size_t v_sz_4623_; size_t v___x_4624_; lean_object* v___x_4625_; 
v_buckets_4622_ = lean_ctor_get(v_l_4621_, 1);
v_sz_4623_ = lean_array_size(v_buckets_4622_);
v___x_4624_ = ((size_t)0ULL);
v___x_4625_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(v_buckets_4622_, v_sz_4623_, v___x_4624_, v_m_4620_);
return v___x_4625_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1___boxed(lean_object* v_m_4626_, lean_object* v_l_4627_){
_start:
{
lean_object* v_res_4628_; 
v_res_4628_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(v_m_4626_, v_l_4627_);
lean_dec_ref(v_l_4627_);
return v_res_4628_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__0(lean_object* v_a_4629_, lean_object* v_a_4630_){
_start:
{
if (!lean_is_scalar(v_a_4629_))
{
lean_object* v_key_4632_; lean_object* v_value_4633_; lean_object* v_tail_4634_; lean_object* v_r_4635_; 
v_key_4632_ = lean_ctor_get(v_a_4629_, 0);
lean_inc(v_key_4632_);
v_value_4633_ = lean_ctor_get(v_a_4629_, 1);
lean_inc(v_value_4633_);
v_tail_4634_ = lean_ctor_get(v_a_4629_, 2);
lean_inc(v_tail_4634_);
lean_dec_ref_known(v_a_4629_, 3);
v_r_4635_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_a_4630_, v_key_4632_, v_value_4633_);
v_a_4629_ = v_tail_4634_;
v_a_4630_ = v_r_4635_;
goto _start;
}
else
{
lean_object* v___x_4631_; 
v___x_4631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4631_, 0, v_a_4630_);
return v___x_4631_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(lean_object* v_as_4637_, size_t v_sz_4638_, size_t v_i_4639_, lean_object* v_b_4640_){
_start:
{
uint8_t v___x_4641_; 
v___x_4641_ = lean_usize_dec_lt(v_i_4639_, v_sz_4638_);
if (v___x_4641_ == 0)
{
return v_b_4640_;
}
else
{
lean_object* v_a_4642_; lean_object* v___x_4643_; 
v_a_4642_ = lean_array_uget_borrowed(v_as_4637_, v_i_4639_);
lean_inc(v_a_4642_);
v___x_4643_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__0(v_a_4642_, v_b_4640_);
if (lean_ptr_tag(v___x_4643_) == 0)
{
lean_object* v_a_4644_; 
v_a_4644_ = lean_ctor_get(v___x_4643_, 0);
lean_inc(v_a_4644_);
lean_dec_ref_known(v___x_4643_, 1);
return v_a_4644_;
}
else
{
lean_object* v_a_4645_; size_t v___x_4646_; size_t v___x_4647_; 
v_a_4645_ = lean_ctor_get(v___x_4643_, 0);
lean_inc(v_a_4645_);
lean_dec_ref_known(v___x_4643_, 1);
v___x_4646_ = ((size_t)1ULL);
v___x_4647_ = lean_usize_add(v_i_4639_, v___x_4646_);
v_i_4639_ = v___x_4647_;
v_b_4640_ = v_a_4645_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2___boxed(lean_object* v_as_4649_, lean_object* v_sz_4650_, lean_object* v_i_4651_, lean_object* v_b_4652_){
_start:
{
size_t v_sz_boxed_4653_; size_t v_i_boxed_4654_; lean_object* v_res_4655_; 
v_sz_boxed_4653_ = lean_unbox_usize(v_sz_4650_);
lean_dec(v_sz_4650_);
v_i_boxed_4654_ = lean_unbox_usize(v_i_4651_);
lean_dec(v_i_4651_);
v_res_4655_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(v_as_4649_, v_sz_boxed_4653_, v_i_boxed_4654_, v_b_4652_);
lean_dec_ref(v_as_4649_);
return v_res_4655_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(lean_object* v_as_4656_, size_t v_i_4657_, size_t v_stop_4658_, lean_object* v_b_4659_){
_start:
{
lean_object* v___y_4661_; lean_object* v___y_4662_; uint8_t v___x_4667_; 
v___x_4667_ = lean_usize_dec_eq(v_i_4657_, v_stop_4658_);
if (v___x_4667_ == 0)
{
lean_object* v___x_4668_; lean_object* v_snd_4669_; lean_object* v_vars_4670_; lean_object* v_borrows_4671_; lean_object* v_vars_4672_; lean_object* v_borrows_4673_; lean_object* v___y_4675_; lean_object* v_size_4688_; lean_object* v_buckets_4689_; lean_object* v_size_4690_; uint8_t v___x_4691_; 
v___x_4668_ = lean_array_uget_borrowed(v_as_4656_, v_i_4657_);
v_snd_4669_ = lean_ctor_get(v___x_4668_, 1);
v_vars_4670_ = lean_ctor_get(v_b_4659_, 0);
lean_inc_ref(v_vars_4670_);
v_borrows_4671_ = lean_ctor_get(v_b_4659_, 1);
lean_inc_ref(v_borrows_4671_);
lean_dec_ref(v_b_4659_);
v_vars_4672_ = lean_ctor_get(v_snd_4669_, 0);
v_borrows_4673_ = lean_ctor_get(v_snd_4669_, 1);
v_size_4688_ = lean_ctor_get(v_vars_4670_, 0);
v_buckets_4689_ = lean_ctor_get(v_vars_4670_, 1);
v_size_4690_ = lean_ctor_get(v_vars_4672_, 0);
v___x_4691_ = lean_nat_dec_le(v_size_4688_, v_size_4690_);
if (v___x_4691_ == 0)
{
lean_object* v___x_4692_; uint8_t v___x_4693_; 
v___x_4692_ = lean_unsigned_to_nat(0u);
v___x_4693_ = lean_nat_dec_eq(v_size_4690_, v___x_4692_);
if (v___x_4693_ == 0)
{
lean_object* v___x_4694_; 
v___x_4694_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(v_vars_4670_, v_vars_4672_);
v___y_4675_ = v___x_4694_;
goto v___jp_4674_;
}
else
{
v___y_4675_ = v_vars_4670_;
goto v___jp_4674_;
}
}
else
{
lean_object* v___x_4695_; uint8_t v___x_4696_; 
lean_inc_ref(v_buckets_4689_);
lean_inc(v_size_4688_);
lean_dec_ref(v_vars_4670_);
v___x_4695_ = lean_unsigned_to_nat(0u);
v___x_4696_ = lean_nat_dec_eq(v_size_4688_, v___x_4695_);
lean_dec(v_size_4688_);
if (v___x_4696_ == 0)
{
size_t v_sz_4697_; size_t v___x_4698_; lean_object* v___x_4699_; 
v_sz_4697_ = lean_array_size(v_buckets_4689_);
v___x_4698_ = ((size_t)0ULL);
lean_inc_ref(v_vars_4672_);
v___x_4699_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(v_buckets_4689_, v_sz_4697_, v___x_4698_, v_vars_4672_);
lean_dec_ref(v_buckets_4689_);
v___y_4675_ = v___x_4699_;
goto v___jp_4674_;
}
else
{
lean_dec_ref(v_buckets_4689_);
lean_inc_ref(v_vars_4672_);
v___y_4675_ = v_vars_4672_;
goto v___jp_4674_;
}
}
v___jp_4674_:
{
lean_object* v_size_4676_; lean_object* v_buckets_4677_; lean_object* v_size_4678_; uint8_t v___x_4679_; 
v_size_4676_ = lean_ctor_get(v_borrows_4671_, 0);
v_buckets_4677_ = lean_ctor_get(v_borrows_4671_, 1);
v_size_4678_ = lean_ctor_get(v_borrows_4673_, 0);
v___x_4679_ = lean_nat_dec_le(v_size_4676_, v_size_4678_);
if (v___x_4679_ == 0)
{
lean_object* v___x_4680_; uint8_t v___x_4681_; 
v___x_4680_ = lean_unsigned_to_nat(0u);
v___x_4681_ = lean_nat_dec_eq(v_size_4678_, v___x_4680_);
if (v___x_4681_ == 0)
{
lean_object* v___x_4682_; 
v___x_4682_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(v_borrows_4671_, v_borrows_4673_);
v___y_4661_ = v___y_4675_;
v___y_4662_ = v___x_4682_;
goto v___jp_4660_;
}
else
{
v___y_4661_ = v___y_4675_;
v___y_4662_ = v_borrows_4671_;
goto v___jp_4660_;
}
}
else
{
lean_object* v___x_4683_; uint8_t v___x_4684_; 
lean_inc_ref(v_buckets_4677_);
lean_inc(v_size_4676_);
lean_dec_ref(v_borrows_4671_);
v___x_4683_ = lean_unsigned_to_nat(0u);
v___x_4684_ = lean_nat_dec_eq(v_size_4676_, v___x_4683_);
lean_dec(v_size_4676_);
if (v___x_4684_ == 0)
{
size_t v_sz_4685_; size_t v___x_4686_; lean_object* v___x_4687_; 
v_sz_4685_ = lean_array_size(v_buckets_4677_);
v___x_4686_ = ((size_t)0ULL);
lean_inc_ref(v_borrows_4673_);
v___x_4687_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(v_buckets_4677_, v_sz_4685_, v___x_4686_, v_borrows_4673_);
lean_dec_ref(v_buckets_4677_);
v___y_4661_ = v___y_4675_;
v___y_4662_ = v___x_4687_;
goto v___jp_4660_;
}
else
{
lean_dec_ref(v_buckets_4677_);
lean_inc_ref(v_borrows_4673_);
v___y_4661_ = v___y_4675_;
v___y_4662_ = v_borrows_4673_;
goto v___jp_4660_;
}
}
}
}
else
{
return v_b_4659_;
}
v___jp_4660_:
{
lean_object* v___x_4663_; size_t v___x_4664_; size_t v___x_4665_; 
v___x_4663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4663_, 0, v___y_4661_);
lean_ctor_set(v___x_4663_, 1, v___y_4662_);
v___x_4664_ = ((size_t)1ULL);
v___x_4665_ = lean_usize_add(v_i_4657_, v___x_4664_);
v_i_4657_ = v___x_4665_;
v_b_4659_ = v___x_4663_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8___boxed(lean_object* v_as_4700_, lean_object* v_i_4701_, lean_object* v_stop_4702_, lean_object* v_b_4703_){
_start:
{
size_t v_i_boxed_4704_; size_t v_stop_boxed_4705_; lean_object* v_res_4706_; 
v_i_boxed_4704_ = lean_unbox_usize(v_i_4701_);
lean_dec(v_i_4701_);
v_stop_boxed_4705_ = lean_unbox_usize(v_stop_4702_);
lean_dec(v_stop_4702_);
v_res_4706_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(v_as_4700_, v_i_boxed_4704_, v_stop_boxed_4705_, v_b_4703_);
lean_dec_ref(v_as_4700_);
return v_res_4706_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(lean_object* v_as_4707_, size_t v_i_4708_, size_t v_stop_4709_, lean_object* v_b_4710_){
_start:
{
lean_object* v___y_4712_; uint8_t v___x_4716_; 
v___x_4716_ = lean_usize_dec_eq(v_i_4708_, v_stop_4709_);
if (v___x_4716_ == 0)
{
lean_object* v_resetTargets_4717_; lean_object* v_unconditionalBorrows_4718_; lean_object* v_derivedValMap_4719_; lean_object* v_varMap_4720_; lean_object* v_jpLiveVarMap_4721_; lean_object* v_idx_4722_; lean_object* v___x_4724_; uint8_t v_isShared_4725_; uint8_t v_isSharedCheck_4743_; 
v_resetTargets_4717_ = lean_ctor_get(v_b_4710_, 0);
v_unconditionalBorrows_4718_ = lean_ctor_get(v_b_4710_, 1);
v_derivedValMap_4719_ = lean_ctor_get(v_b_4710_, 2);
v_varMap_4720_ = lean_ctor_get(v_b_4710_, 3);
v_jpLiveVarMap_4721_ = lean_ctor_get(v_b_4710_, 4);
v_idx_4722_ = lean_ctor_get(v_b_4710_, 5);
v_isSharedCheck_4743_ = !lean_is_exclusive(v_b_4710_);
if (v_isSharedCheck_4743_ == 0)
{
v___x_4724_ = v_b_4710_;
v_isShared_4725_ = v_isSharedCheck_4743_;
goto v_resetjp_4723_;
}
else
{
lean_inc(v_idx_4722_);
lean_inc(v_jpLiveVarMap_4721_);
lean_inc(v_varMap_4720_);
lean_inc(v_derivedValMap_4719_);
lean_inc(v_unconditionalBorrows_4718_);
lean_inc(v_resetTargets_4717_);
lean_dec(v_b_4710_);
v___x_4724_ = lean_box(0);
v_isShared_4725_ = v_isSharedCheck_4743_;
goto v_resetjp_4723_;
}
v_resetjp_4723_:
{
lean_object* v___x_4726_; lean_object* v_fvarId_4727_; lean_object* v_type_4728_; uint8_t v_borrow_4729_; uint8_t v___x_4730_; uint8_t v___x_4731_; lean_object* v___x_4732_; lean_object* v___x_4733_; lean_object* v_varMap_4734_; lean_object* v___x_4735_; lean_object* v___x_4736_; lean_object* v_ctx_4738_; 
v___x_4726_ = lean_array_uget_borrowed(v_as_4707_, v_i_4708_);
v_fvarId_4727_ = lean_ctor_get(v___x_4726_, 0);
v_type_4728_ = lean_ctor_get(v___x_4726_, 2);
v_borrow_4729_ = lean_ctor_get_uint8(v___x_4726_, sizeof(void*)*3);
v___x_4730_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_4728_);
v___x_4731_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_4728_);
v___x_4732_ = lean_box(0);
lean_inc(v_idx_4722_);
v___x_4733_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_4733_, 0, v_idx_4722_);
lean_ctor_set(v___x_4733_, 1, v___x_4732_);
lean_ctor_set_uint8(v___x_4733_, sizeof(void*)*2, v___x_4730_);
lean_ctor_set_uint8(v___x_4733_, sizeof(void*)*2 + 1, v___x_4731_);
lean_ctor_set_uint8(v___x_4733_, sizeof(void*)*2 + 2, v___x_4716_);
lean_inc(v_fvarId_4727_);
v_varMap_4734_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_4727_, v___x_4733_, v_varMap_4720_);
v___x_4735_ = lean_unsigned_to_nat(1u);
v___x_4736_ = lean_nat_add(v_idx_4722_, v___x_4735_);
lean_dec(v_idx_4722_);
if (v_isShared_4725_ == 0)
{
lean_ctor_set(v___x_4724_, 5, v___x_4736_);
lean_ctor_set(v___x_4724_, 3, v_varMap_4734_);
v_ctx_4738_ = v___x_4724_;
goto v_reusejp_4737_;
}
else
{
lean_object* v_reuseFailAlloc_4742_; 
v_reuseFailAlloc_4742_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_4742_, 0, v_resetTargets_4717_);
lean_ctor_set(v_reuseFailAlloc_4742_, 1, v_unconditionalBorrows_4718_);
lean_ctor_set(v_reuseFailAlloc_4742_, 2, v_derivedValMap_4719_);
lean_ctor_set(v_reuseFailAlloc_4742_, 3, v_varMap_4734_);
lean_ctor_set(v_reuseFailAlloc_4742_, 4, v_jpLiveVarMap_4721_);
lean_ctor_set(v_reuseFailAlloc_4742_, 5, v___x_4736_);
v_ctx_4738_ = v_reuseFailAlloc_4742_;
goto v_reusejp_4737_;
}
v_reusejp_4737_:
{
lean_object* v___x_4739_; lean_object* v_ctx_4740_; 
v___x_4739_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
lean_inc(v_fvarId_4727_);
v_ctx_4740_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_4738_, v___x_4739_, v_fvarId_4727_);
if (v_borrow_4729_ == 0)
{
v___y_4712_ = v_ctx_4740_;
goto v___jp_4711_;
}
else
{
if (v___x_4730_ == 0)
{
v___y_4712_ = v_ctx_4740_;
goto v___jp_4711_;
}
else
{
lean_object* v___x_4741_; 
lean_inc(v_fvarId_4727_);
v___x_4741_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(v_ctx_4740_, v_fvarId_4727_);
v___y_4712_ = v___x_4741_;
goto v___jp_4711_;
}
}
}
}
}
else
{
return v_b_4710_;
}
v___jp_4711_:
{
size_t v___x_4713_; size_t v___x_4714_; 
v___x_4713_ = ((size_t)1ULL);
v___x_4714_ = lean_usize_add(v_i_4708_, v___x_4713_);
v_i_4708_ = v___x_4714_;
v_b_4710_ = v___y_4712_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3___boxed(lean_object* v_as_4744_, lean_object* v_i_4745_, lean_object* v_stop_4746_, lean_object* v_b_4747_){
_start:
{
size_t v_i_boxed_4748_; size_t v_stop_boxed_4749_; lean_object* v_res_4750_; 
v_i_boxed_4748_ = lean_unbox_usize(v_i_4745_);
lean_dec(v_i_4745_);
v_stop_boxed_4749_ = lean_unbox_usize(v_stop_4746_);
lean_dec(v_stop_4746_);
v_res_4750_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_as_4744_, v_i_boxed_4748_, v_stop_boxed_4749_, v_b_4747_);
lean_dec_ref(v_as_4744_);
return v_res_4750_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4_spec__7(lean_object* v_msg_4751_){
_start:
{
lean_object* v___x_4752_; lean_object* v___x_4753_; 
v___x_4752_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
v___x_4753_ = lean_panic_fn_borrowed(v___x_4752_, v_msg_4751_);
return v___x_4753_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(lean_object* v_t_4754_, lean_object* v_k_4755_){
_start:
{
if (!lean_is_scalar(v_t_4754_))
{
lean_object* v_k_4756_; lean_object* v_v_4757_; lean_object* v_l_4758_; lean_object* v_r_4759_; uint8_t v___x_4760_; 
v_k_4756_ = lean_ctor_get(v_t_4754_, 1);
v_v_4757_ = lean_ctor_get(v_t_4754_, 2);
v_l_4758_ = lean_ctor_get(v_t_4754_, 3);
v_r_4759_ = lean_ctor_get(v_t_4754_, 4);
v___x_4760_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4755_, v_k_4756_);
switch(v___x_4760_)
{
case 0:
{
v_t_4754_ = v_l_4758_;
goto _start;
}
case 1:
{
lean_inc(v_v_4757_);
return v_v_4757_;
}
case 2:
{
v_t_4754_ = v_r_4759_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_4763_; lean_object* v___x_4764_; 
v___x_4763_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3);
v___x_4764_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4_spec__7(v___x_4763_);
return v___x_4764_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4___boxed(lean_object* v_t_4765_, lean_object* v_k_4766_){
_start:
{
lean_object* v_res_4767_; 
v_res_4767_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(v_t_4765_, v_k_4766_);
lean_dec(v_k_4766_);
lean_dec(v_t_4765_);
return v_res_4767_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(lean_object* v_discr_4768_, size_t v_sz_4769_, size_t v_i_4770_, lean_object* v_bs_4771_, lean_object* v___y_4772_, lean_object* v___y_4773_, lean_object* v___y_4774_, lean_object* v___y_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_){
_start:
{
uint8_t v___x_4779_; 
v___x_4779_ = lean_usize_dec_lt(v_i_4770_, v_sz_4769_);
if (v___x_4779_ == 0)
{
lean_object* v___x_4780_; 
lean_dec(v_discr_4768_);
v___x_4780_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4780_, 0, v_bs_4771_);
return v___x_4780_;
}
else
{
lean_object* v_v_4781_; lean_object* v_fst_4782_; lean_object* v_snd_4783_; lean_object* v___x_4784_; lean_object* v_bs_x27_4785_; lean_object* v_a_4787_; 
v_v_4781_ = lean_array_uget_borrowed(v_bs_4771_, v_i_4770_);
v_fst_4782_ = lean_ctor_get(v_v_4781_, 0);
lean_inc(v_fst_4782_);
v_snd_4783_ = lean_ctor_get(v_v_4781_, 1);
lean_inc(v_snd_4783_);
v___x_4784_ = lean_unsigned_to_nat(0u);
v_bs_x27_4785_ = lean_array_uset(v_bs_4771_, v_i_4770_, v___x_4784_);
if (lean_obj_tag(v_fst_4782_) == 1)
{
lean_object* v_info_4792_; lean_object* v_code_4793_; lean_object* v_resetTargets_4794_; lean_object* v_unconditionalBorrows_4795_; lean_object* v_derivedValMap_4796_; lean_object* v_varMap_4797_; lean_object* v_jpLiveVarMap_4798_; lean_object* v_idx_4799_; lean_object* v___y_4801_; lean_object* v___x_4816_; 
v_info_4792_ = lean_ctor_get(v_fst_4782_, 0);
v_code_4793_ = lean_ctor_get(v_fst_4782_, 1);
v_resetTargets_4794_ = lean_ctor_get(v___y_4772_, 0);
v_unconditionalBorrows_4795_ = lean_ctor_get(v___y_4772_, 1);
v_derivedValMap_4796_ = lean_ctor_get(v___y_4772_, 2);
v_varMap_4797_ = lean_ctor_get(v___y_4772_, 3);
v_jpLiveVarMap_4798_ = lean_ctor_get(v___y_4772_, 4);
v_idx_4799_ = lean_ctor_get(v___y_4772_, 5);
v___x_4816_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_varMap_4797_, v_discr_4768_);
if (!lean_is_scalar(v___x_4816_))
{
lean_object* v_val_4817_; lean_object* v___x_4819_; uint8_t v_isShared_4820_; uint8_t v_isSharedCheck_4838_; 
v_val_4817_ = lean_ctor_get(v___x_4816_, 0);
v_isSharedCheck_4838_ = !lean_is_exclusive(v___x_4816_);
if (v_isSharedCheck_4838_ == 0)
{
v___x_4819_ = v___x_4816_;
v_isShared_4820_ = v_isSharedCheck_4838_;
goto v_resetjp_4818_;
}
else
{
lean_inc(v_val_4817_);
lean_dec(v___x_4816_);
v___x_4819_ = lean_box(0);
v_isShared_4820_ = v_isSharedCheck_4838_;
goto v_resetjp_4818_;
}
v_resetjp_4818_:
{
uint8_t v_persistent_4821_; lean_object* v___x_4823_; uint8_t v_isShared_4824_; uint8_t v_isSharedCheck_4835_; 
v_persistent_4821_ = lean_ctor_get_uint8(v_val_4817_, sizeof(void*)*2 + 2);
v_isSharedCheck_4835_ = !lean_is_exclusive(v_val_4817_);
if (v_isSharedCheck_4835_ == 0)
{
lean_object* v_unused_4836_; lean_object* v_unused_4837_; 
v_unused_4836_ = lean_ctor_get(v_val_4817_, 1);
lean_dec(v_unused_4836_);
v_unused_4837_ = lean_ctor_get(v_val_4817_, 0);
lean_dec(v_unused_4837_);
v___x_4823_ = v_val_4817_;
v_isShared_4824_ = v_isSharedCheck_4835_;
goto v_resetjp_4822_;
}
else
{
lean_dec(v_val_4817_);
v___x_4823_ = lean_box(0);
v_isShared_4824_ = v_isSharedCheck_4835_;
goto v_resetjp_4822_;
}
v_resetjp_4822_:
{
uint8_t v___x_4825_; lean_object* v___x_4826_; lean_object* v___x_4827_; lean_object* v___x_4829_; 
v___x_4825_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_info_4792_);
v___x_4826_ = lean_unsigned_to_nat(1u);
v___x_4827_ = lean_nat_add(v_idx_4799_, v___x_4826_);
lean_inc_ref(v_info_4792_);
if (v_isShared_4820_ == 0)
{
lean_ctor_set(v___x_4819_, 0, v_info_4792_);
v___x_4829_ = v___x_4819_;
goto v_reusejp_4828_;
}
else
{
lean_object* v_reuseFailAlloc_4834_; 
v_reuseFailAlloc_4834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4834_, 0, v_info_4792_);
v___x_4829_ = v_reuseFailAlloc_4834_;
goto v_reusejp_4828_;
}
v_reusejp_4828_:
{
lean_object* v___x_4831_; 
if (v_isShared_4824_ == 0)
{
lean_ctor_set(v___x_4823_, 1, v___x_4829_);
lean_ctor_set(v___x_4823_, 0, v___x_4827_);
v___x_4831_ = v___x_4823_;
goto v_reusejp_4830_;
}
else
{
lean_object* v_reuseFailAlloc_4833_; 
v_reuseFailAlloc_4833_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_4833_, 0, v___x_4827_);
lean_ctor_set(v_reuseFailAlloc_4833_, 1, v___x_4829_);
lean_ctor_set_uint8(v_reuseFailAlloc_4833_, sizeof(void*)*2 + 2, v_persistent_4821_);
v___x_4831_ = v_reuseFailAlloc_4833_;
goto v_reusejp_4830_;
}
v_reusejp_4830_:
{
lean_object* v___x_4832_; 
lean_ctor_set_uint8(v___x_4831_, sizeof(void*)*2, v___x_4825_);
lean_ctor_set_uint8(v___x_4831_, sizeof(void*)*2 + 1, v___x_4825_);
lean_inc(v_varMap_4797_);
lean_inc(v_discr_4768_);
v___x_4832_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_4768_, v___x_4831_, v_varMap_4797_);
v___y_4801_ = v___x_4832_;
goto v___jp_4800_;
}
}
}
}
}
else
{
lean_inc(v_varMap_4797_);
v___y_4801_ = v_varMap_4797_;
goto v___jp_4800_;
}
v___jp_4800_:
{
lean_object* v___x_4802_; lean_object* v___x_4803_; lean_object* v___x_4804_; lean_object* v___x_4805_; 
v___x_4802_ = lean_unsigned_to_nat(1u);
v___x_4803_ = lean_nat_add(v_idx_4799_, v___x_4802_);
lean_inc(v_jpLiveVarMap_4798_);
lean_inc(v_derivedValMap_4796_);
lean_inc(v_unconditionalBorrows_4795_);
lean_inc_ref(v_resetTargets_4794_);
v___x_4804_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4804_, 0, v_resetTargets_4794_);
lean_ctor_set(v___x_4804_, 1, v_unconditionalBorrows_4795_);
lean_ctor_set(v___x_4804_, 2, v_derivedValMap_4796_);
lean_ctor_set(v___x_4804_, 3, v___y_4801_);
lean_ctor_set(v___x_4804_, 4, v_jpLiveVarMap_4798_);
lean_ctor_set(v___x_4804_, 5, v___x_4803_);
lean_inc_ref(v_code_4793_);
v___x_4805_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(v_snd_4783_, v_code_4793_, v___x_4804_, v___y_4773_, v___y_4774_, v___y_4775_, v___y_4776_, v___y_4777_);
lean_dec_ref_known(v___x_4804_, 6);
lean_dec(v_snd_4783_);
if (lean_ptr_tag(v___x_4805_) == 0)
{
lean_object* v_a_4806_; lean_object* v___x_4807_; 
v_a_4806_ = lean_ctor_get(v___x_4805_, 0);
lean_inc(v_a_4806_);
lean_dec_ref_known(v___x_4805_, 1);
v___x_4807_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_fst_4782_, v_a_4806_);
v_a_4787_ = v___x_4807_;
goto v___jp_4786_;
}
else
{
lean_object* v_a_4808_; lean_object* v___x_4810_; uint8_t v_isShared_4811_; uint8_t v_isSharedCheck_4815_; 
lean_dec_ref_known(v_fst_4782_, 2);
lean_dec_ref(v_bs_x27_4785_);
lean_dec(v_discr_4768_);
v_a_4808_ = lean_ctor_get(v___x_4805_, 0);
v_isSharedCheck_4815_ = !lean_is_exclusive(v___x_4805_);
if (v_isSharedCheck_4815_ == 0)
{
v___x_4810_ = v___x_4805_;
v_isShared_4811_ = v_isSharedCheck_4815_;
goto v_resetjp_4809_;
}
else
{
lean_inc(v_a_4808_);
lean_dec(v___x_4805_);
v___x_4810_ = lean_box(0);
v_isShared_4811_ = v_isSharedCheck_4815_;
goto v_resetjp_4809_;
}
v_resetjp_4809_:
{
lean_object* v___x_4813_; 
if (v_isShared_4811_ == 0)
{
v___x_4813_ = v___x_4810_;
goto v_reusejp_4812_;
}
else
{
lean_object* v_reuseFailAlloc_4814_; 
v_reuseFailAlloc_4814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4814_, 0, v_a_4808_);
v___x_4813_ = v_reuseFailAlloc_4814_;
goto v_reusejp_4812_;
}
v_reusejp_4812_:
{
return v___x_4813_;
}
}
}
}
}
else
{
lean_object* v_code_4839_; lean_object* v___x_4840_; 
v_code_4839_ = lean_ctor_get(v_fst_4782_, 0);
lean_inc_ref(v_code_4839_);
v___x_4840_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(v_snd_4783_, v_code_4839_, v___y_4772_, v___y_4773_, v___y_4774_, v___y_4775_, v___y_4776_, v___y_4777_);
lean_dec(v_snd_4783_);
if (lean_ptr_tag(v___x_4840_) == 0)
{
lean_object* v_a_4841_; lean_object* v___x_4842_; 
v_a_4841_ = lean_ctor_get(v___x_4840_, 0);
lean_inc(v_a_4841_);
lean_dec_ref_known(v___x_4840_, 1);
v___x_4842_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_fst_4782_, v_a_4841_);
v_a_4787_ = v___x_4842_;
goto v___jp_4786_;
}
else
{
lean_object* v_a_4843_; lean_object* v___x_4845_; uint8_t v_isShared_4846_; uint8_t v_isSharedCheck_4850_; 
lean_dec_ref_known(v_fst_4782_, 1);
lean_dec_ref(v_bs_x27_4785_);
lean_dec(v_discr_4768_);
v_a_4843_ = lean_ctor_get(v___x_4840_, 0);
v_isSharedCheck_4850_ = !lean_is_exclusive(v___x_4840_);
if (v_isSharedCheck_4850_ == 0)
{
v___x_4845_ = v___x_4840_;
v_isShared_4846_ = v_isSharedCheck_4850_;
goto v_resetjp_4844_;
}
else
{
lean_inc(v_a_4843_);
lean_dec(v___x_4840_);
v___x_4845_ = lean_box(0);
v_isShared_4846_ = v_isSharedCheck_4850_;
goto v_resetjp_4844_;
}
v_resetjp_4844_:
{
lean_object* v___x_4848_; 
if (v_isShared_4846_ == 0)
{
v___x_4848_ = v___x_4845_;
goto v_reusejp_4847_;
}
else
{
lean_object* v_reuseFailAlloc_4849_; 
v_reuseFailAlloc_4849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4849_, 0, v_a_4843_);
v___x_4848_ = v_reuseFailAlloc_4849_;
goto v_reusejp_4847_;
}
v_reusejp_4847_:
{
return v___x_4848_;
}
}
}
}
v___jp_4786_:
{
size_t v___x_4788_; size_t v___x_4789_; lean_object* v___x_4790_; 
v___x_4788_ = ((size_t)1ULL);
v___x_4789_ = lean_usize_add(v_i_4770_, v___x_4788_);
v___x_4790_ = lean_array_uset(v_bs_x27_4785_, v_i_4770_, v_a_4787_);
v_i_4770_ = v___x_4789_;
v_bs_4771_ = v___x_4790_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7___boxed(lean_object* v_discr_4851_, lean_object* v_sz_4852_, lean_object* v_i_4853_, lean_object* v_bs_4854_, lean_object* v___y_4855_, lean_object* v___y_4856_, lean_object* v___y_4857_, lean_object* v___y_4858_, lean_object* v___y_4859_, lean_object* v___y_4860_, lean_object* v___y_4861_){
_start:
{
size_t v_sz_boxed_4862_; size_t v_i_boxed_4863_; lean_object* v_res_4864_; 
v_sz_boxed_4862_ = lean_unbox_usize(v_sz_4852_);
lean_dec(v_sz_4852_);
v_i_boxed_4863_ = lean_unbox_usize(v_i_4853_);
lean_dec(v_i_4853_);
v_res_4864_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(v_discr_4851_, v_sz_boxed_4862_, v_i_boxed_4863_, v_bs_4854_, v___y_4855_, v___y_4856_, v___y_4857_, v___y_4858_, v___y_4859_, v___y_4860_);
lean_dec(v___y_4860_);
lean_dec_ref(v___y_4859_);
lean_dec(v___y_4858_);
lean_dec_ref(v___y_4857_);
lean_dec(v___y_4856_);
lean_dec_ref(v___y_4855_);
return v_res_4864_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1(void){
_start:
{
lean_object* v___x_4866_; lean_object* v___x_4867_; lean_object* v___x_4868_; lean_object* v___x_4869_; lean_object* v___x_4870_; lean_object* v___x_4871_; 
v___x_4866_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_4867_ = lean_unsigned_to_nat(59u);
v___x_4868_ = lean_unsigned_to_nat(655u);
v___x_4869_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__0));
v___x_4870_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_4871_ = l_mkPanicMessageWithDecl(v___x_4870_, v___x_4869_, v___x_4868_, v___x_4867_, v___x_4866_);
return v___x_4871_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(lean_object* v_code_4872_, lean_object* v_a_4873_, lean_object* v_a_4874_, lean_object* v_a_4875_, lean_object* v_a_4876_, lean_object* v_a_4877_, lean_object* v_a_4878_){
_start:
{
switch(lean_ptr_tag(v_code_4872_))
{
case 0:
{
lean_object* v_decl_4880_; lean_object* v_k_4881_; lean_object* v_fvarId_4882_; lean_object* v_type_4883_; lean_object* v_value_4884_; lean_object* v___y_4886_; 
v_decl_4880_ = lean_ctor_get(v_code_4872_, 0);
lean_inc_ref(v_decl_4880_);
v_k_4881_ = lean_ctor_get(v_code_4872_, 1);
v_fvarId_4882_ = lean_ctor_get(v_decl_4880_, 0);
v_type_4883_ = lean_ctor_get(v_decl_4880_, 2);
v_value_4884_ = lean_ctor_get(v_decl_4880_, 3);
if (lean_obj_tag(v_value_4884_) == 5)
{
lean_object* v_i_4905_; lean_object* v___x_4906_; 
v_i_4905_ = lean_ctor_get(v_value_4884_, 0);
lean_inc_ref(v_i_4905_);
v___x_4906_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4906_, 0, v_i_4905_);
v___y_4886_ = v___x_4906_;
goto v___jp_4885_;
}
else
{
lean_object* v___x_4907_; 
v___x_4907_ = lean_box(0);
v___y_4886_ = v___x_4907_;
goto v___jp_4885_;
}
v___jp_4885_:
{
lean_object* v_resetTargets_4887_; lean_object* v_unconditionalBorrows_4888_; lean_object* v_derivedValMap_4889_; lean_object* v_varMap_4890_; lean_object* v_jpLiveVarMap_4891_; lean_object* v_idx_4892_; uint8_t v___x_4893_; uint8_t v___x_4894_; uint8_t v___x_4895_; lean_object* v_varInfo_4896_; lean_object* v___x_4897_; lean_object* v___x_4898_; lean_object* v___x_4899_; lean_object* v_ctx_4900_; lean_object* v___x_4901_; lean_object* v___x_4902_; 
v_resetTargets_4887_ = lean_ctor_get(v_a_4873_, 0);
v_unconditionalBorrows_4888_ = lean_ctor_get(v_a_4873_, 1);
v_derivedValMap_4889_ = lean_ctor_get(v_a_4873_, 2);
v_varMap_4890_ = lean_ctor_get(v_a_4873_, 3);
v_jpLiveVarMap_4891_ = lean_ctor_get(v_a_4873_, 4);
v_idx_4892_ = lean_ctor_get(v_a_4873_, 5);
v___x_4893_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_4883_);
v___x_4894_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_4883_);
v___x_4895_ = l_Lean_Compiler_LCNF_LetValue_isPersistent(v_value_4884_);
lean_inc(v_idx_4892_);
v_varInfo_4896_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_varInfo_4896_, 0, v_idx_4892_);
lean_ctor_set(v_varInfo_4896_, 1, v___y_4886_);
lean_ctor_set_uint8(v_varInfo_4896_, sizeof(void*)*2, v___x_4893_);
lean_ctor_set_uint8(v_varInfo_4896_, sizeof(void*)*2 + 1, v___x_4894_);
lean_ctor_set_uint8(v_varInfo_4896_, sizeof(void*)*2 + 2, v___x_4895_);
lean_inc(v_varMap_4890_);
lean_inc(v_fvarId_4882_);
v___x_4897_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_4882_, v_varInfo_4896_, v_varMap_4890_);
v___x_4898_ = lean_unsigned_to_nat(1u);
v___x_4899_ = lean_nat_add(v_idx_4892_, v___x_4898_);
lean_inc(v_jpLiveVarMap_4891_);
lean_inc(v_derivedValMap_4889_);
lean_inc(v_unconditionalBorrows_4888_);
lean_inc_ref(v_resetTargets_4887_);
v_ctx_4900_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_ctx_4900_, 0, v_resetTargets_4887_);
lean_ctor_set(v_ctx_4900_, 1, v_unconditionalBorrows_4888_);
lean_ctor_set(v_ctx_4900_, 2, v_derivedValMap_4889_);
lean_ctor_set(v_ctx_4900_, 3, v___x_4897_);
lean_ctor_set(v_ctx_4900_, 4, v_jpLiveVarMap_4891_);
lean_ctor_set(v_ctx_4900_, 5, v___x_4899_);
lean_inc_ref(v_decl_4880_);
v___x_4901_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(v_ctx_4900_, v_decl_4880_);
lean_inc_ref(v_k_4881_);
v___x_4902_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_4881_, v___x_4901_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_);
if (lean_ptr_tag(v___x_4902_) == 0)
{
lean_object* v_a_4903_; lean_object* v___x_4904_; 
v_a_4903_ = lean_ctor_get(v___x_4902_, 0);
lean_inc(v_a_4903_);
lean_dec_ref_known(v___x_4902_, 1);
v___x_4904_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(v_code_4872_, v_decl_4880_, v_a_4903_, v___x_4901_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_);
lean_dec_ref(v___x_4901_);
return v___x_4904_;
}
else
{
lean_dec_ref(v___x_4901_);
lean_dec_ref(v_decl_4880_);
lean_dec_ref_known(v_code_4872_, 2);
return v___x_4902_;
}
}
}
case 2:
{
lean_object* v_decl_4908_; lean_object* v_k_4909_; lean_object* v_fst_4911_; lean_object* v_snd_4912_; lean_object* v_params_4961_; lean_object* v_type_4962_; lean_object* v_value_4963_; uint8_t v___x_4964_; lean_object* v___x_4965_; lean_object* v___x_4966_; uint8_t v___x_4967_; 
v_decl_4908_ = lean_ctor_get(v_code_4872_, 0);
v_k_4909_ = lean_ctor_get(v_code_4872_, 1);
v_params_4961_ = lean_ctor_get(v_decl_4908_, 2);
v_type_4962_ = lean_ctor_get(v_decl_4908_, 3);
v_value_4963_ = lean_ctor_get(v_decl_4908_, 4);
v___x_4964_ = 1;
v___x_4965_ = lean_unsigned_to_nat(0u);
v___x_4966_ = lean_array_get_size(v_params_4961_);
v___x_4967_ = lean_nat_dec_lt(v___x_4965_, v___x_4966_);
if (v___x_4967_ == 0)
{
lean_object* v___x_4968_; lean_object* v___x_4969_; lean_object* v___x_4970_; lean_object* v___x_4971_; lean_object* v___x_4972_; 
v___x_4968_ = lean_st_ref_get(v_a_4874_);
v___x_4969_ = lean_st_ref_take(v_a_4874_);
lean_dec(v___x_4969_);
v___x_4970_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_4971_ = lean_st_ref_put(v_a_4874_, v___x_4970_);
lean_inc_ref(v_value_4963_);
v___x_4972_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_value_4963_, v_a_4873_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_);
if (lean_ptr_tag(v___x_4972_) == 0)
{
lean_object* v_a_4973_; lean_object* v___x_4974_; 
v_a_4973_ = lean_ctor_get(v___x_4972_, 0);
lean_inc(v_a_4973_);
lean_dec_ref_known(v___x_4972_, 1);
v___x_4974_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_4961_, v_a_4973_, v_a_4873_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_);
if (lean_ptr_tag(v___x_4974_) == 0)
{
lean_object* v_a_4975_; lean_object* v___x_4976_; 
v_a_4975_ = lean_ctor_get(v___x_4974_, 0);
lean_inc(v_a_4975_);
lean_dec_ref_known(v___x_4974_, 1);
lean_inc_ref(v_params_4961_);
lean_inc_ref(v_type_4962_);
lean_inc_ref(v_decl_4908_);
v___x_4976_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_4964_, v_decl_4908_, v_type_4962_, v_params_4961_, v_a_4975_, v_a_4876_);
if (lean_ptr_tag(v___x_4976_) == 0)
{
lean_object* v_a_4977_; lean_object* v___x_4978_; lean_object* v___x_4979_; lean_object* v___x_4980_; 
v_a_4977_ = lean_ctor_get(v___x_4976_, 0);
lean_inc(v_a_4977_);
lean_dec_ref_known(v___x_4976_, 1);
v___x_4978_ = lean_st_ref_get(v_a_4874_);
v___x_4979_ = lean_st_ref_take(v_a_4874_);
lean_dec(v___x_4979_);
v___x_4980_ = lean_st_ref_put(v_a_4874_, v___x_4968_);
v_fst_4911_ = v_a_4977_;
v_snd_4912_ = v___x_4978_;
goto v___jp_4910_;
}
else
{
lean_object* v_a_4981_; lean_object* v___x_4983_; uint8_t v_isShared_4984_; uint8_t v_isSharedCheck_4988_; 
lean_dec(v___x_4968_);
lean_dec_ref_known(v_code_4872_, 2);
v_a_4981_ = lean_ctor_get(v___x_4976_, 0);
v_isSharedCheck_4988_ = !lean_is_exclusive(v___x_4976_);
if (v_isSharedCheck_4988_ == 0)
{
v___x_4983_ = v___x_4976_;
v_isShared_4984_ = v_isSharedCheck_4988_;
goto v_resetjp_4982_;
}
else
{
lean_inc(v_a_4981_);
lean_dec(v___x_4976_);
v___x_4983_ = lean_box(0);
v_isShared_4984_ = v_isSharedCheck_4988_;
goto v_resetjp_4982_;
}
v_resetjp_4982_:
{
lean_object* v___x_4986_; 
if (v_isShared_4984_ == 0)
{
v___x_4986_ = v___x_4983_;
goto v_reusejp_4985_;
}
else
{
lean_object* v_reuseFailAlloc_4987_; 
v_reuseFailAlloc_4987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4987_, 0, v_a_4981_);
v___x_4986_ = v_reuseFailAlloc_4987_;
goto v_reusejp_4985_;
}
v_reusejp_4985_:
{
return v___x_4986_;
}
}
}
}
else
{
lean_dec(v___x_4968_);
lean_dec_ref_known(v_code_4872_, 2);
return v___x_4974_;
}
}
else
{
lean_dec(v___x_4968_);
lean_dec_ref_known(v_code_4872_, 2);
return v___x_4972_;
}
}
else
{
size_t v___x_4989_; size_t v___x_4990_; lean_object* v___x_4991_; lean_object* v___x_4992_; lean_object* v___x_4993_; lean_object* v___x_4994_; lean_object* v___x_4995_; lean_object* v___x_4996_; 
v___x_4989_ = ((size_t)0ULL);
v___x_4990_ = lean_usize_of_nat(v___x_4966_);
lean_inc_ref(v_a_4873_);
v___x_4991_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_params_4961_, v___x_4989_, v___x_4990_, v_a_4873_);
v___x_4992_ = lean_st_ref_get(v_a_4874_);
v___x_4993_ = lean_st_ref_take(v_a_4874_);
lean_dec(v___x_4993_);
v___x_4994_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_4995_ = lean_st_ref_put(v_a_4874_, v___x_4994_);
lean_inc_ref(v_value_4963_);
v___x_4996_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_value_4963_, v___x_4991_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_);
if (lean_ptr_tag(v___x_4996_) == 0)
{
lean_object* v_a_4997_; lean_object* v___x_4998_; 
v_a_4997_ = lean_ctor_get(v___x_4996_, 0);
lean_inc(v_a_4997_);
lean_dec_ref_known(v___x_4996_, 1);
v___x_4998_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_4961_, v_a_4997_, v___x_4991_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_);
lean_dec_ref(v___x_4991_);
if (lean_ptr_tag(v___x_4998_) == 0)
{
lean_object* v_a_4999_; lean_object* v___x_5000_; 
v_a_4999_ = lean_ctor_get(v___x_4998_, 0);
lean_inc(v_a_4999_);
lean_dec_ref_known(v___x_4998_, 1);
lean_inc_ref(v_params_4961_);
lean_inc_ref(v_type_4962_);
lean_inc_ref(v_decl_4908_);
v___x_5000_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_4964_, v_decl_4908_, v_type_4962_, v_params_4961_, v_a_4999_, v_a_4876_);
if (lean_ptr_tag(v___x_5000_) == 0)
{
lean_object* v_a_5001_; lean_object* v___x_5002_; lean_object* v___x_5003_; lean_object* v___x_5004_; 
v_a_5001_ = lean_ctor_get(v___x_5000_, 0);
lean_inc(v_a_5001_);
lean_dec_ref_known(v___x_5000_, 1);
v___x_5002_ = lean_st_ref_get(v_a_4874_);
v___x_5003_ = lean_st_ref_take(v_a_4874_);
lean_dec(v___x_5003_);
v___x_5004_ = lean_st_ref_put(v_a_4874_, v___x_4992_);
v_fst_4911_ = v_a_5001_;
v_snd_4912_ = v___x_5002_;
goto v___jp_4910_;
}
else
{
lean_object* v_a_5005_; lean_object* v___x_5007_; uint8_t v_isShared_5008_; uint8_t v_isSharedCheck_5012_; 
lean_dec(v___x_4992_);
lean_dec_ref_known(v_code_4872_, 2);
v_a_5005_ = lean_ctor_get(v___x_5000_, 0);
v_isSharedCheck_5012_ = !lean_is_exclusive(v___x_5000_);
if (v_isSharedCheck_5012_ == 0)
{
v___x_5007_ = v___x_5000_;
v_isShared_5008_ = v_isSharedCheck_5012_;
goto v_resetjp_5006_;
}
else
{
lean_inc(v_a_5005_);
lean_dec(v___x_5000_);
v___x_5007_ = lean_box(0);
v_isShared_5008_ = v_isSharedCheck_5012_;
goto v_resetjp_5006_;
}
v_resetjp_5006_:
{
lean_object* v___x_5010_; 
if (v_isShared_5008_ == 0)
{
v___x_5010_ = v___x_5007_;
goto v_reusejp_5009_;
}
else
{
lean_object* v_reuseFailAlloc_5011_; 
v_reuseFailAlloc_5011_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5011_, 0, v_a_5005_);
v___x_5010_ = v_reuseFailAlloc_5011_;
goto v_reusejp_5009_;
}
v_reusejp_5009_:
{
return v___x_5010_;
}
}
}
}
else
{
lean_dec(v___x_4992_);
lean_dec_ref_known(v_code_4872_, 2);
return v___x_4998_;
}
}
else
{
lean_dec(v___x_4992_);
lean_dec_ref(v___x_4991_);
lean_dec_ref_known(v_code_4872_, 2);
return v___x_4996_;
}
}
v___jp_4910_:
{
lean_object* v_fvarId_4913_; lean_object* v_resetTargets_4914_; lean_object* v_unconditionalBorrows_4915_; lean_object* v_derivedValMap_4916_; lean_object* v_varMap_4917_; lean_object* v_jpLiveVarMap_4918_; lean_object* v_idx_4919_; lean_object* v___x_4920_; lean_object* v___x_4921_; lean_object* v___x_4922_; 
v_fvarId_4913_ = lean_ctor_get(v_fst_4911_, 0);
v_resetTargets_4914_ = lean_ctor_get(v_a_4873_, 0);
v_unconditionalBorrows_4915_ = lean_ctor_get(v_a_4873_, 1);
v_derivedValMap_4916_ = lean_ctor_get(v_a_4873_, 2);
v_varMap_4917_ = lean_ctor_get(v_a_4873_, 3);
v_jpLiveVarMap_4918_ = lean_ctor_get(v_a_4873_, 4);
v_idx_4919_ = lean_ctor_get(v_a_4873_, 5);
lean_inc(v_jpLiveVarMap_4918_);
lean_inc(v_fvarId_4913_);
v___x_4920_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_4913_, v_snd_4912_, v_jpLiveVarMap_4918_);
lean_inc(v_idx_4919_);
lean_inc(v_varMap_4917_);
lean_inc(v_derivedValMap_4916_);
lean_inc(v_unconditionalBorrows_4915_);
lean_inc_ref(v_resetTargets_4914_);
v___x_4921_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4921_, 0, v_resetTargets_4914_);
lean_ctor_set(v___x_4921_, 1, v_unconditionalBorrows_4915_);
lean_ctor_set(v___x_4921_, 2, v_derivedValMap_4916_);
lean_ctor_set(v___x_4921_, 3, v_varMap_4917_);
lean_ctor_set(v___x_4921_, 4, v___x_4920_);
lean_ctor_set(v___x_4921_, 5, v_idx_4919_);
lean_inc_ref(v_k_4909_);
v___x_4922_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_4909_, v___x_4921_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_);
lean_dec_ref_known(v___x_4921_, 6);
if (lean_ptr_tag(v___x_4922_) == 0)
{
lean_object* v_a_4923_; lean_object* v___x_4925_; uint8_t v_isShared_4926_; uint8_t v_isSharedCheck_4960_; 
v_a_4923_ = lean_ctor_get(v___x_4922_, 0);
v_isSharedCheck_4960_ = !lean_is_exclusive(v___x_4922_);
if (v_isSharedCheck_4960_ == 0)
{
v___x_4925_ = v___x_4922_;
v_isShared_4926_ = v_isSharedCheck_4960_;
goto v_resetjp_4924_;
}
else
{
lean_inc(v_a_4923_);
lean_dec(v___x_4922_);
v___x_4925_ = lean_box(0);
v_isShared_4926_ = v_isSharedCheck_4960_;
goto v_resetjp_4924_;
}
v_resetjp_4924_:
{
size_t v___x_4927_; size_t v___x_4928_; uint8_t v___x_4929_; 
v___x_4927_ = lean_ptr_addr(v_k_4909_);
v___x_4928_ = lean_ptr_addr(v_a_4923_);
v___x_4929_ = lean_usize_dec_eq(v___x_4927_, v___x_4928_);
if (v___x_4929_ == 0)
{
lean_object* v___x_4931_; uint8_t v_isShared_4932_; uint8_t v_isSharedCheck_4939_; 
v_isSharedCheck_4939_ = !lean_is_exclusive(v_code_4872_);
if (v_isSharedCheck_4939_ == 0)
{
lean_object* v_unused_4940_; lean_object* v_unused_4941_; 
v_unused_4940_ = lean_ctor_get(v_code_4872_, 1);
lean_dec(v_unused_4940_);
v_unused_4941_ = lean_ctor_get(v_code_4872_, 0);
lean_dec(v_unused_4941_);
v___x_4931_ = v_code_4872_;
v_isShared_4932_ = v_isSharedCheck_4939_;
goto v_resetjp_4930_;
}
else
{
lean_dec(v_code_4872_);
v___x_4931_ = lean_box(0);
v_isShared_4932_ = v_isSharedCheck_4939_;
goto v_resetjp_4930_;
}
v_resetjp_4930_:
{
lean_object* v___x_4934_; 
if (v_isShared_4932_ == 0)
{
lean_ctor_set(v___x_4931_, 1, v_a_4923_);
lean_ctor_set(v___x_4931_, 0, v_fst_4911_);
v___x_4934_ = v___x_4931_;
goto v_reusejp_4933_;
}
else
{
lean_object* v_reuseFailAlloc_4938_; 
v_reuseFailAlloc_4938_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4938_, 0, v_fst_4911_);
lean_ctor_set(v_reuseFailAlloc_4938_, 1, v_a_4923_);
v___x_4934_ = v_reuseFailAlloc_4938_;
goto v_reusejp_4933_;
}
v_reusejp_4933_:
{
lean_object* v___x_4936_; 
if (v_isShared_4926_ == 0)
{
lean_ctor_set(v___x_4925_, 0, v___x_4934_);
v___x_4936_ = v___x_4925_;
goto v_reusejp_4935_;
}
else
{
lean_object* v_reuseFailAlloc_4937_; 
v_reuseFailAlloc_4937_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4937_, 0, v___x_4934_);
v___x_4936_ = v_reuseFailAlloc_4937_;
goto v_reusejp_4935_;
}
v_reusejp_4935_:
{
return v___x_4936_;
}
}
}
}
else
{
size_t v___x_4942_; size_t v___x_4943_; uint8_t v___x_4944_; 
v___x_4942_ = lean_ptr_addr(v_decl_4908_);
v___x_4943_ = lean_ptr_addr(v_fst_4911_);
v___x_4944_ = lean_usize_dec_eq(v___x_4942_, v___x_4943_);
if (v___x_4944_ == 0)
{
lean_object* v___x_4946_; uint8_t v_isShared_4947_; uint8_t v_isSharedCheck_4954_; 
v_isSharedCheck_4954_ = !lean_is_exclusive(v_code_4872_);
if (v_isSharedCheck_4954_ == 0)
{
lean_object* v_unused_4955_; lean_object* v_unused_4956_; 
v_unused_4955_ = lean_ctor_get(v_code_4872_, 1);
lean_dec(v_unused_4955_);
v_unused_4956_ = lean_ctor_get(v_code_4872_, 0);
lean_dec(v_unused_4956_);
v___x_4946_ = v_code_4872_;
v_isShared_4947_ = v_isSharedCheck_4954_;
goto v_resetjp_4945_;
}
else
{
lean_dec(v_code_4872_);
v___x_4946_ = lean_box(0);
v_isShared_4947_ = v_isSharedCheck_4954_;
goto v_resetjp_4945_;
}
v_resetjp_4945_:
{
lean_object* v___x_4949_; 
if (v_isShared_4947_ == 0)
{
lean_ctor_set(v___x_4946_, 1, v_a_4923_);
lean_ctor_set(v___x_4946_, 0, v_fst_4911_);
v___x_4949_ = v___x_4946_;
goto v_reusejp_4948_;
}
else
{
lean_object* v_reuseFailAlloc_4953_; 
v_reuseFailAlloc_4953_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4953_, 0, v_fst_4911_);
lean_ctor_set(v_reuseFailAlloc_4953_, 1, v_a_4923_);
v___x_4949_ = v_reuseFailAlloc_4953_;
goto v_reusejp_4948_;
}
v_reusejp_4948_:
{
lean_object* v___x_4951_; 
if (v_isShared_4926_ == 0)
{
lean_ctor_set(v___x_4925_, 0, v___x_4949_);
v___x_4951_ = v___x_4925_;
goto v_reusejp_4950_;
}
else
{
lean_object* v_reuseFailAlloc_4952_; 
v_reuseFailAlloc_4952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4952_, 0, v___x_4949_);
v___x_4951_ = v_reuseFailAlloc_4952_;
goto v_reusejp_4950_;
}
v_reusejp_4950_:
{
return v___x_4951_;
}
}
}
}
else
{
lean_object* v___x_4958_; 
lean_dec(v_a_4923_);
lean_dec_ref(v_fst_4911_);
if (v_isShared_4926_ == 0)
{
lean_ctor_set(v___x_4925_, 0, v_code_4872_);
v___x_4958_ = v___x_4925_;
goto v_reusejp_4957_;
}
else
{
lean_object* v_reuseFailAlloc_4959_; 
v_reuseFailAlloc_4959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4959_, 0, v_code_4872_);
v___x_4958_ = v_reuseFailAlloc_4959_;
goto v_reusejp_4957_;
}
v_reusejp_4957_:
{
return v___x_4958_;
}
}
}
}
}
else
{
lean_dec_ref(v_fst_4911_);
lean_dec_ref_known(v_code_4872_, 2);
return v___x_4922_;
}
}
}
case 3:
{
lean_object* v_fvarId_5013_; lean_object* v_args_5014_; lean_object* v_jpLiveVarMap_5015_; lean_object* v___x_5016_; lean_object* v___x_5017_; 
v_fvarId_5013_ = lean_ctor_get(v_code_4872_, 0);
v_args_5014_ = lean_ctor_get(v_code_4872_, 1);
lean_inc_ref(v_args_5014_);
v_jpLiveVarMap_5015_ = lean_ctor_get(v_a_4873_, 4);
v___x_5016_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(v_jpLiveVarMap_5015_, v_fvarId_5013_);
v___x_5017_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_5016_, v_a_4873_);
if (lean_ptr_tag(v___x_5017_) == 0)
{
lean_object* v_a_5018_; lean_object* v___x_5019_; lean_object* v___x_5020_; uint8_t v___x_5021_; lean_object* v___x_5022_; 
v_a_5018_ = lean_ctor_get(v___x_5017_, 0);
lean_inc(v_a_5018_);
lean_dec_ref_known(v___x_5017_, 1);
v___x_5019_ = lean_st_ref_take(v_a_4874_);
lean_dec(v___x_5019_);
v___x_5020_ = lean_st_ref_put(v_a_4874_, v_a_5018_);
v___x_5021_ = 1;
v___x_5022_ = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_5021_, v_fvarId_5013_, v_a_4876_);
if (lean_ptr_tag(v___x_5022_) == 0)
{
lean_object* v_a_5023_; lean_object* v___y_5025_; 
v_a_5023_ = lean_ctor_get(v___x_5022_, 0);
lean_inc(v_a_5023_);
lean_dec_ref_known(v___x_5022_, 1);
if (!lean_is_scalar(v_a_5023_))
{
lean_object* v_val_5048_; 
v_val_5048_ = lean_ctor_get(v_a_5023_, 0);
lean_inc(v_val_5048_);
lean_dec_ref_known(v_a_5023_, 1);
v___y_5025_ = v_val_5048_;
goto v___jp_5024_;
}
else
{
lean_object* v___x_5046_; lean_object* v___x_5047_; 
v___x_5046_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11);
v___x_5047_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5(v___x_5046_);
v___y_5025_ = v___x_5047_;
goto v___jp_5024_;
}
v___jp_5024_:
{
lean_object* v_params_5026_; lean_object* v___x_5027_; 
v_params_5026_ = lean_ctor_get(v___y_5025_, 2);
lean_inc_ref(v_params_5026_);
lean_dec_ref(v___y_5025_);
v___x_5027_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_5014_, v_params_5026_, v_code_4872_, v_a_4873_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_);
if (lean_ptr_tag(v___x_5027_) == 0)
{
lean_object* v_a_5028_; lean_object* v___x_5029_; 
v_a_5028_ = lean_ctor_get(v___x_5027_, 0);
lean_inc(v_a_5028_);
lean_dec_ref_known(v___x_5027_, 1);
v___x_5029_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_5014_, v_a_4873_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_);
lean_dec_ref(v_args_5014_);
if (lean_ptr_tag(v___x_5029_) == 0)
{
lean_object* v___x_5031_; uint8_t v_isShared_5032_; uint8_t v_isSharedCheck_5036_; 
v_isSharedCheck_5036_ = !lean_is_exclusive(v___x_5029_);
if (v_isSharedCheck_5036_ == 0)
{
lean_object* v_unused_5037_; 
v_unused_5037_ = lean_ctor_get(v___x_5029_, 0);
lean_dec(v_unused_5037_);
v___x_5031_ = v___x_5029_;
v_isShared_5032_ = v_isSharedCheck_5036_;
goto v_resetjp_5030_;
}
else
{
lean_dec(v___x_5029_);
v___x_5031_ = lean_box(0);
v_isShared_5032_ = v_isSharedCheck_5036_;
goto v_resetjp_5030_;
}
v_resetjp_5030_:
{
lean_object* v___x_5034_; 
if (v_isShared_5032_ == 0)
{
lean_ctor_set(v___x_5031_, 0, v_a_5028_);
v___x_5034_ = v___x_5031_;
goto v_reusejp_5033_;
}
else
{
lean_object* v_reuseFailAlloc_5035_; 
v_reuseFailAlloc_5035_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5035_, 0, v_a_5028_);
v___x_5034_ = v_reuseFailAlloc_5035_;
goto v_reusejp_5033_;
}
v_reusejp_5033_:
{
return v___x_5034_;
}
}
}
else
{
lean_object* v_a_5038_; lean_object* v___x_5040_; uint8_t v_isShared_5041_; uint8_t v_isSharedCheck_5045_; 
lean_dec(v_a_5028_);
v_a_5038_ = lean_ctor_get(v___x_5029_, 0);
v_isSharedCheck_5045_ = !lean_is_exclusive(v___x_5029_);
if (v_isSharedCheck_5045_ == 0)
{
v___x_5040_ = v___x_5029_;
v_isShared_5041_ = v_isSharedCheck_5045_;
goto v_resetjp_5039_;
}
else
{
lean_inc(v_a_5038_);
lean_dec(v___x_5029_);
v___x_5040_ = lean_box(0);
v_isShared_5041_ = v_isSharedCheck_5045_;
goto v_resetjp_5039_;
}
v_resetjp_5039_:
{
lean_object* v___x_5043_; 
if (v_isShared_5041_ == 0)
{
v___x_5043_ = v___x_5040_;
goto v_reusejp_5042_;
}
else
{
lean_object* v_reuseFailAlloc_5044_; 
v_reuseFailAlloc_5044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5044_, 0, v_a_5038_);
v___x_5043_ = v_reuseFailAlloc_5044_;
goto v_reusejp_5042_;
}
v_reusejp_5042_:
{
return v___x_5043_;
}
}
}
}
else
{
lean_dec_ref(v_args_5014_);
return v___x_5027_;
}
}
}
else
{
lean_object* v_a_5049_; lean_object* v___x_5051_; uint8_t v_isShared_5052_; uint8_t v_isSharedCheck_5056_; 
lean_dec_ref(v_args_5014_);
lean_dec_ref_known(v_code_4872_, 2);
v_a_5049_ = lean_ctor_get(v___x_5022_, 0);
v_isSharedCheck_5056_ = !lean_is_exclusive(v___x_5022_);
if (v_isSharedCheck_5056_ == 0)
{
v___x_5051_ = v___x_5022_;
v_isShared_5052_ = v_isSharedCheck_5056_;
goto v_resetjp_5050_;
}
else
{
lean_inc(v_a_5049_);
lean_dec(v___x_5022_);
v___x_5051_ = lean_box(0);
v_isShared_5052_ = v_isSharedCheck_5056_;
goto v_resetjp_5050_;
}
v_resetjp_5050_:
{
lean_object* v___x_5054_; 
if (v_isShared_5052_ == 0)
{
v___x_5054_ = v___x_5051_;
goto v_reusejp_5053_;
}
else
{
lean_object* v_reuseFailAlloc_5055_; 
v_reuseFailAlloc_5055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5055_, 0, v_a_5049_);
v___x_5054_ = v_reuseFailAlloc_5055_;
goto v_reusejp_5053_;
}
v_reusejp_5053_:
{
return v___x_5054_;
}
}
}
}
else
{
lean_object* v_a_5057_; lean_object* v___x_5059_; uint8_t v_isShared_5060_; uint8_t v_isSharedCheck_5064_; 
lean_dec_ref(v_args_5014_);
lean_dec_ref_known(v_code_4872_, 2);
v_a_5057_ = lean_ctor_get(v___x_5017_, 0);
v_isSharedCheck_5064_ = !lean_is_exclusive(v___x_5017_);
if (v_isSharedCheck_5064_ == 0)
{
v___x_5059_ = v___x_5017_;
v_isShared_5060_ = v_isSharedCheck_5064_;
goto v_resetjp_5058_;
}
else
{
lean_inc(v_a_5057_);
lean_dec(v___x_5017_);
v___x_5059_ = lean_box(0);
v_isShared_5060_ = v_isSharedCheck_5064_;
goto v_resetjp_5058_;
}
v_resetjp_5058_:
{
lean_object* v___x_5062_; 
if (v_isShared_5060_ == 0)
{
v___x_5062_ = v___x_5059_;
goto v_reusejp_5061_;
}
else
{
lean_object* v_reuseFailAlloc_5063_; 
v_reuseFailAlloc_5063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5063_, 0, v_a_5057_);
v___x_5062_ = v_reuseFailAlloc_5063_;
goto v_reusejp_5061_;
}
v_reusejp_5061_:
{
return v___x_5062_;
}
}
}
}
case 4:
{
lean_object* v_cases_5065_; lean_object* v_typeName_5066_; lean_object* v_resultType_5067_; lean_object* v_discr_5068_; lean_object* v_alts_5069_; size_t v_sz_5070_; size_t v___x_5071_; lean_object* v___x_5072_; 
v_cases_5065_ = lean_ctor_get(v_code_4872_, 0);
v_typeName_5066_ = lean_ctor_get(v_cases_5065_, 0);
v_resultType_5067_ = lean_ctor_get(v_cases_5065_, 1);
v_discr_5068_ = lean_ctor_get(v_cases_5065_, 2);
v_alts_5069_ = lean_ctor_get(v_cases_5065_, 3);
v_sz_5070_ = lean_array_size(v_alts_5069_);
v___x_5071_ = ((size_t)0ULL);
lean_inc_ref(v_alts_5069_);
lean_inc_ref(v_cases_5065_);
v___x_5072_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(v_cases_5065_, v_sz_5070_, v___x_5071_, v_alts_5069_, v_a_4873_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_);
if (lean_ptr_tag(v___x_5072_) == 0)
{
lean_object* v_a_5073_; lean_object* v___y_5075_; lean_object* v___x_5120_; lean_object* v___x_5121_; lean_object* v___x_5122_; uint8_t v___x_5123_; 
v_a_5073_ = lean_ctor_get(v___x_5072_, 0);
lean_inc(v_a_5073_);
lean_dec_ref_known(v___x_5072_, 1);
v___x_5120_ = lean_unsigned_to_nat(0u);
v___x_5121_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5122_ = lean_array_get_size(v_a_5073_);
v___x_5123_ = lean_nat_dec_lt(v___x_5120_, v___x_5122_);
if (v___x_5123_ == 0)
{
v___y_5075_ = v___x_5121_;
goto v___jp_5074_;
}
else
{
size_t v___x_5124_; lean_object* v___x_5125_; 
v___x_5124_ = lean_usize_of_nat(v___x_5122_);
v___x_5125_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(v_a_5073_, v___x_5071_, v___x_5124_, v___x_5121_);
v___y_5075_ = v___x_5125_;
goto v___jp_5074_;
}
v___jp_5074_:
{
lean_object* v___x_5076_; lean_object* v___x_5077_; lean_object* v___x_5078_; 
v___x_5076_ = lean_st_ref_take(v_a_4874_);
lean_dec(v___x_5076_);
v___x_5077_ = lean_st_ref_put(v_a_4874_, v___y_5075_);
lean_inc(v_discr_5068_);
v___x_5078_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_discr_5068_, v_a_4873_, v_a_4874_);
if (lean_ptr_tag(v___x_5078_) == 0)
{
size_t v_sz_5079_; lean_object* v___x_5080_; 
lean_dec_ref_known(v___x_5078_, 1);
v_sz_5079_ = lean_array_size(v_a_5073_);
lean_inc(v_discr_5068_);
v___x_5080_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(v_discr_5068_, v_sz_5079_, v___x_5071_, v_a_5073_, v_a_4873_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_);
if (lean_ptr_tag(v___x_5080_) == 0)
{
lean_object* v_a_5081_; lean_object* v___x_5083_; uint8_t v_isShared_5084_; uint8_t v_isSharedCheck_5103_; 
v_a_5081_ = lean_ctor_get(v___x_5080_, 0);
v_isSharedCheck_5103_ = !lean_is_exclusive(v___x_5080_);
if (v_isSharedCheck_5103_ == 0)
{
v___x_5083_ = v___x_5080_;
v_isShared_5084_ = v_isSharedCheck_5103_;
goto v_resetjp_5082_;
}
else
{
lean_inc(v_a_5081_);
lean_dec(v___x_5080_);
v___x_5083_ = lean_box(0);
v_isShared_5084_ = v_isSharedCheck_5103_;
goto v_resetjp_5082_;
}
v_resetjp_5082_:
{
size_t v___x_5085_; size_t v___x_5086_; uint8_t v___x_5087_; 
v___x_5085_ = lean_ptr_addr(v_alts_5069_);
v___x_5086_ = lean_ptr_addr(v_a_5081_);
v___x_5087_ = lean_usize_dec_eq(v___x_5085_, v___x_5086_);
if (v___x_5087_ == 0)
{
lean_object* v___x_5089_; uint8_t v_isShared_5090_; uint8_t v_isSharedCheck_5098_; 
lean_inc(v_discr_5068_);
lean_inc_ref(v_resultType_5067_);
lean_inc(v_typeName_5066_);
v_isSharedCheck_5098_ = !lean_is_exclusive(v_code_4872_);
if (v_isSharedCheck_5098_ == 0)
{
lean_object* v_unused_5099_; 
v_unused_5099_ = lean_ctor_get(v_code_4872_, 0);
lean_dec(v_unused_5099_);
v___x_5089_ = v_code_4872_;
v_isShared_5090_ = v_isSharedCheck_5098_;
goto v_resetjp_5088_;
}
else
{
lean_dec(v_code_4872_);
v___x_5089_ = lean_box(0);
v_isShared_5090_ = v_isSharedCheck_5098_;
goto v_resetjp_5088_;
}
v_resetjp_5088_:
{
lean_object* v___x_5091_; lean_object* v___x_5093_; 
v___x_5091_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5091_, 0, v_typeName_5066_);
lean_ctor_set(v___x_5091_, 1, v_resultType_5067_);
lean_ctor_set(v___x_5091_, 2, v_discr_5068_);
lean_ctor_set(v___x_5091_, 3, v_a_5081_);
if (v_isShared_5090_ == 0)
{
lean_ctor_set(v___x_5089_, 0, v___x_5091_);
v___x_5093_ = v___x_5089_;
goto v_reusejp_5092_;
}
else
{
lean_object* v_reuseFailAlloc_5097_; 
v_reuseFailAlloc_5097_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5097_, 0, v___x_5091_);
v___x_5093_ = v_reuseFailAlloc_5097_;
goto v_reusejp_5092_;
}
v_reusejp_5092_:
{
lean_object* v___x_5095_; 
if (v_isShared_5084_ == 0)
{
lean_ctor_set(v___x_5083_, 0, v___x_5093_);
v___x_5095_ = v___x_5083_;
goto v_reusejp_5094_;
}
else
{
lean_object* v_reuseFailAlloc_5096_; 
v_reuseFailAlloc_5096_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5096_, 0, v___x_5093_);
v___x_5095_ = v_reuseFailAlloc_5096_;
goto v_reusejp_5094_;
}
v_reusejp_5094_:
{
return v___x_5095_;
}
}
}
}
else
{
lean_object* v___x_5101_; 
lean_dec(v_a_5081_);
if (v_isShared_5084_ == 0)
{
lean_ctor_set(v___x_5083_, 0, v_code_4872_);
v___x_5101_ = v___x_5083_;
goto v_reusejp_5100_;
}
else
{
lean_object* v_reuseFailAlloc_5102_; 
v_reuseFailAlloc_5102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5102_, 0, v_code_4872_);
v___x_5101_ = v_reuseFailAlloc_5102_;
goto v_reusejp_5100_;
}
v_reusejp_5100_:
{
return v___x_5101_;
}
}
}
}
else
{
lean_object* v_a_5104_; lean_object* v___x_5106_; uint8_t v_isShared_5107_; uint8_t v_isSharedCheck_5111_; 
lean_dec_ref_known(v_code_4872_, 1);
v_a_5104_ = lean_ctor_get(v___x_5080_, 0);
v_isSharedCheck_5111_ = !lean_is_exclusive(v___x_5080_);
if (v_isSharedCheck_5111_ == 0)
{
v___x_5106_ = v___x_5080_;
v_isShared_5107_ = v_isSharedCheck_5111_;
goto v_resetjp_5105_;
}
else
{
lean_inc(v_a_5104_);
lean_dec(v___x_5080_);
v___x_5106_ = lean_box(0);
v_isShared_5107_ = v_isSharedCheck_5111_;
goto v_resetjp_5105_;
}
v_resetjp_5105_:
{
lean_object* v___x_5109_; 
if (v_isShared_5107_ == 0)
{
v___x_5109_ = v___x_5106_;
goto v_reusejp_5108_;
}
else
{
lean_object* v_reuseFailAlloc_5110_; 
v_reuseFailAlloc_5110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5110_, 0, v_a_5104_);
v___x_5109_ = v_reuseFailAlloc_5110_;
goto v_reusejp_5108_;
}
v_reusejp_5108_:
{
return v___x_5109_;
}
}
}
}
else
{
lean_object* v_a_5112_; lean_object* v___x_5114_; uint8_t v_isShared_5115_; uint8_t v_isSharedCheck_5119_; 
lean_dec(v_a_5073_);
lean_dec_ref_known(v_code_4872_, 1);
v_a_5112_ = lean_ctor_get(v___x_5078_, 0);
v_isSharedCheck_5119_ = !lean_is_exclusive(v___x_5078_);
if (v_isSharedCheck_5119_ == 0)
{
v___x_5114_ = v___x_5078_;
v_isShared_5115_ = v_isSharedCheck_5119_;
goto v_resetjp_5113_;
}
else
{
lean_inc(v_a_5112_);
lean_dec(v___x_5078_);
v___x_5114_ = lean_box(0);
v_isShared_5115_ = v_isSharedCheck_5119_;
goto v_resetjp_5113_;
}
v_resetjp_5113_:
{
lean_object* v___x_5117_; 
if (v_isShared_5115_ == 0)
{
v___x_5117_ = v___x_5114_;
goto v_reusejp_5116_;
}
else
{
lean_object* v_reuseFailAlloc_5118_; 
v_reuseFailAlloc_5118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5118_, 0, v_a_5112_);
v___x_5117_ = v_reuseFailAlloc_5118_;
goto v_reusejp_5116_;
}
v_reusejp_5116_:
{
return v___x_5117_;
}
}
}
}
}
else
{
lean_object* v_a_5126_; lean_object* v___x_5128_; uint8_t v_isShared_5129_; uint8_t v_isSharedCheck_5133_; 
lean_dec_ref_known(v_code_4872_, 1);
v_a_5126_ = lean_ctor_get(v___x_5072_, 0);
v_isSharedCheck_5133_ = !lean_is_exclusive(v___x_5072_);
if (v_isSharedCheck_5133_ == 0)
{
v___x_5128_ = v___x_5072_;
v_isShared_5129_ = v_isSharedCheck_5133_;
goto v_resetjp_5127_;
}
else
{
lean_inc(v_a_5126_);
lean_dec(v___x_5072_);
v___x_5128_ = lean_box(0);
v_isShared_5129_ = v_isSharedCheck_5133_;
goto v_resetjp_5127_;
}
v_resetjp_5127_:
{
lean_object* v___x_5131_; 
if (v_isShared_5129_ == 0)
{
v___x_5131_ = v___x_5128_;
goto v_reusejp_5130_;
}
else
{
lean_object* v_reuseFailAlloc_5132_; 
v_reuseFailAlloc_5132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5132_, 0, v_a_5126_);
v___x_5131_ = v_reuseFailAlloc_5132_;
goto v_reusejp_5130_;
}
v_reusejp_5130_:
{
return v___x_5131_;
}
}
}
}
case 5:
{
lean_object* v_fvarId_5134_; lean_object* v___x_5135_; lean_object* v___x_5136_; 
v_fvarId_5134_ = lean_ctor_get(v_code_4872_, 0);
v___x_5135_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5136_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_5135_, v_a_4873_);
if (lean_ptr_tag(v___x_5136_) == 0)
{
lean_object* v_a_5137_; lean_object* v___x_5138_; lean_object* v___x_5139_; lean_object* v_varMap_5140_; lean_object* v___x_5141_; lean_object* v___x_5142_; 
v_a_5137_ = lean_ctor_get(v___x_5136_, 0);
lean_inc(v_a_5137_);
lean_dec_ref_known(v___x_5136_, 1);
v___x_5138_ = lean_st_ref_take(v_a_4874_);
lean_dec(v___x_5138_);
v___x_5139_ = lean_st_ref_put(v_a_4874_, v_a_5137_);
v_varMap_5140_ = lean_ctor_get(v_a_4873_, 3);
v___x_5141_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_5140_, v_fvarId_5134_);
lean_inc(v_fvarId_5134_);
v___x_5142_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_5134_, v_a_4873_, v_a_4874_);
if (lean_ptr_tag(v___x_5142_) == 0)
{
lean_object* v___x_5144_; uint8_t v_isShared_5145_; uint8_t v_isSharedCheck_5166_; 
v_isSharedCheck_5166_ = !lean_is_exclusive(v___x_5142_);
if (v_isSharedCheck_5166_ == 0)
{
lean_object* v_unused_5167_; 
v_unused_5167_ = lean_ctor_get(v___x_5142_, 0);
lean_dec(v_unused_5167_);
v___x_5144_ = v___x_5142_;
v_isShared_5145_ = v_isSharedCheck_5166_;
goto v_resetjp_5143_;
}
else
{
lean_dec(v___x_5142_);
v___x_5144_ = lean_box(0);
v_isShared_5145_ = v_isSharedCheck_5166_;
goto v_resetjp_5143_;
}
v_resetjp_5143_:
{
lean_object* v___x_5146_; uint8_t v_isPossibleRef_5147_; 
v___x_5146_ = lean_st_ref_get(v_a_4874_);
v_isPossibleRef_5147_ = lean_ctor_get_uint8(v___x_5141_, sizeof(void*)*2);
if (v_isPossibleRef_5147_ == 0)
{
lean_object* v___x_5149_; 
lean_dec(v___x_5146_);
lean_dec_ref(v___x_5141_);
if (v_isShared_5145_ == 0)
{
lean_ctor_set(v___x_5144_, 0, v_code_4872_);
v___x_5149_ = v___x_5144_;
goto v_reusejp_5148_;
}
else
{
lean_object* v_reuseFailAlloc_5150_; 
v_reuseFailAlloc_5150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5150_, 0, v_code_4872_);
v___x_5149_ = v_reuseFailAlloc_5150_;
goto v_reusejp_5148_;
}
v_reusejp_5148_:
{
return v___x_5149_;
}
}
else
{
uint8_t v_isDefiniteRef_5151_; uint8_t v_persistent_5152_; lean_object* v_borrows_5153_; uint8_t v___x_5154_; 
v_isDefiniteRef_5151_ = lean_ctor_get_uint8(v___x_5141_, sizeof(void*)*2 + 1);
v_persistent_5152_ = lean_ctor_get_uint8(v___x_5141_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_5141_);
v_borrows_5153_ = lean_ctor_get(v___x_5146_, 1);
lean_inc_ref(v_borrows_5153_);
lean_dec(v___x_5146_);
v___x_5154_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_5153_, v_fvarId_5134_);
lean_dec_ref(v_borrows_5153_);
if (v___x_5154_ == 0)
{
lean_object* v___x_5156_; 
if (v_isShared_5145_ == 0)
{
lean_ctor_set(v___x_5144_, 0, v_code_4872_);
v___x_5156_ = v___x_5144_;
goto v_reusejp_5155_;
}
else
{
lean_object* v_reuseFailAlloc_5157_; 
v_reuseFailAlloc_5157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5157_, 0, v_code_4872_);
v___x_5156_ = v_reuseFailAlloc_5157_;
goto v_reusejp_5155_;
}
v_reusejp_5155_:
{
return v___x_5156_;
}
}
else
{
lean_object* v___x_5158_; uint8_t v___y_5160_; 
lean_inc(v_fvarId_5134_);
v___x_5158_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_5151_ == 0)
{
v___y_5160_ = v___x_5154_;
goto v___jp_5159_;
}
else
{
uint8_t v___x_5165_; 
v___x_5165_ = 0;
v___y_5160_ = v___x_5165_;
goto v___jp_5159_;
}
v___jp_5159_:
{
lean_object* v___x_5161_; lean_object* v___x_5163_; 
v___x_5161_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_5161_, 0, v_fvarId_5134_);
lean_ctor_set(v___x_5161_, 1, v___x_5158_);
lean_ctor_set(v___x_5161_, 2, v_code_4872_);
lean_ctor_set_uint8(v___x_5161_, sizeof(void*)*3, v___y_5160_);
lean_ctor_set_uint8(v___x_5161_, sizeof(void*)*3 + 1, v_persistent_5152_);
if (v_isShared_5145_ == 0)
{
lean_ctor_set(v___x_5144_, 0, v___x_5161_);
v___x_5163_ = v___x_5144_;
goto v_reusejp_5162_;
}
else
{
lean_object* v_reuseFailAlloc_5164_; 
v_reuseFailAlloc_5164_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5164_, 0, v___x_5161_);
v___x_5163_ = v_reuseFailAlloc_5164_;
goto v_reusejp_5162_;
}
v_reusejp_5162_:
{
return v___x_5163_;
}
}
}
}
}
}
else
{
lean_object* v_a_5168_; lean_object* v___x_5170_; uint8_t v_isShared_5171_; uint8_t v_isSharedCheck_5175_; 
lean_dec_ref(v___x_5141_);
lean_dec_ref_known(v_code_4872_, 1);
v_a_5168_ = lean_ctor_get(v___x_5142_, 0);
v_isSharedCheck_5175_ = !lean_is_exclusive(v___x_5142_);
if (v_isSharedCheck_5175_ == 0)
{
v___x_5170_ = v___x_5142_;
v_isShared_5171_ = v_isSharedCheck_5175_;
goto v_resetjp_5169_;
}
else
{
lean_inc(v_a_5168_);
lean_dec(v___x_5142_);
v___x_5170_ = lean_box(0);
v_isShared_5171_ = v_isSharedCheck_5175_;
goto v_resetjp_5169_;
}
v_resetjp_5169_:
{
lean_object* v___x_5173_; 
if (v_isShared_5171_ == 0)
{
v___x_5173_ = v___x_5170_;
goto v_reusejp_5172_;
}
else
{
lean_object* v_reuseFailAlloc_5174_; 
v_reuseFailAlloc_5174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5174_, 0, v_a_5168_);
v___x_5173_ = v_reuseFailAlloc_5174_;
goto v_reusejp_5172_;
}
v_reusejp_5172_:
{
return v___x_5173_;
}
}
}
}
else
{
lean_object* v_a_5176_; lean_object* v___x_5178_; uint8_t v_isShared_5179_; uint8_t v_isSharedCheck_5183_; 
lean_dec_ref_known(v_code_4872_, 1);
v_a_5176_ = lean_ctor_get(v___x_5136_, 0);
v_isSharedCheck_5183_ = !lean_is_exclusive(v___x_5136_);
if (v_isSharedCheck_5183_ == 0)
{
v___x_5178_ = v___x_5136_;
v_isShared_5179_ = v_isSharedCheck_5183_;
goto v_resetjp_5177_;
}
else
{
lean_inc(v_a_5176_);
lean_dec(v___x_5136_);
v___x_5178_ = lean_box(0);
v_isShared_5179_ = v_isSharedCheck_5183_;
goto v_resetjp_5177_;
}
v_resetjp_5177_:
{
lean_object* v___x_5181_; 
if (v_isShared_5179_ == 0)
{
v___x_5181_ = v___x_5178_;
goto v_reusejp_5180_;
}
else
{
lean_object* v_reuseFailAlloc_5182_; 
v_reuseFailAlloc_5182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5182_, 0, v_a_5176_);
v___x_5181_ = v_reuseFailAlloc_5182_;
goto v_reusejp_5180_;
}
v_reusejp_5180_:
{
return v___x_5181_;
}
}
}
}
case 6:
{
lean_object* v___x_5184_; lean_object* v___x_5185_; 
v___x_5184_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5185_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_5184_, v_a_4873_);
if (lean_ptr_tag(v___x_5185_) == 0)
{
lean_object* v_a_5186_; lean_object* v___x_5188_; uint8_t v_isShared_5189_; uint8_t v_isSharedCheck_5195_; 
v_a_5186_ = lean_ctor_get(v___x_5185_, 0);
v_isSharedCheck_5195_ = !lean_is_exclusive(v___x_5185_);
if (v_isSharedCheck_5195_ == 0)
{
v___x_5188_ = v___x_5185_;
v_isShared_5189_ = v_isSharedCheck_5195_;
goto v_resetjp_5187_;
}
else
{
lean_inc(v_a_5186_);
lean_dec(v___x_5185_);
v___x_5188_ = lean_box(0);
v_isShared_5189_ = v_isSharedCheck_5195_;
goto v_resetjp_5187_;
}
v_resetjp_5187_:
{
lean_object* v___x_5190_; lean_object* v___x_5191_; lean_object* v___x_5193_; 
v___x_5190_ = lean_st_ref_take(v_a_4874_);
lean_dec(v___x_5190_);
v___x_5191_ = lean_st_ref_put(v_a_4874_, v_a_5186_);
if (v_isShared_5189_ == 0)
{
lean_ctor_set(v___x_5188_, 0, v_code_4872_);
v___x_5193_ = v___x_5188_;
goto v_reusejp_5192_;
}
else
{
lean_object* v_reuseFailAlloc_5194_; 
v_reuseFailAlloc_5194_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5194_, 0, v_code_4872_);
v___x_5193_ = v_reuseFailAlloc_5194_;
goto v_reusejp_5192_;
}
v_reusejp_5192_:
{
return v___x_5193_;
}
}
}
else
{
lean_object* v_a_5196_; lean_object* v___x_5198_; uint8_t v_isShared_5199_; uint8_t v_isSharedCheck_5203_; 
lean_dec_ref_known(v_code_4872_, 1);
v_a_5196_ = lean_ctor_get(v___x_5185_, 0);
v_isSharedCheck_5203_ = !lean_is_exclusive(v___x_5185_);
if (v_isSharedCheck_5203_ == 0)
{
v___x_5198_ = v___x_5185_;
v_isShared_5199_ = v_isSharedCheck_5203_;
goto v_resetjp_5197_;
}
else
{
lean_inc(v_a_5196_);
lean_dec(v___x_5185_);
v___x_5198_ = lean_box(0);
v_isShared_5199_ = v_isSharedCheck_5203_;
goto v_resetjp_5197_;
}
v_resetjp_5197_:
{
lean_object* v___x_5201_; 
if (v_isShared_5199_ == 0)
{
v___x_5201_ = v___x_5198_;
goto v_reusejp_5200_;
}
else
{
lean_object* v_reuseFailAlloc_5202_; 
v_reuseFailAlloc_5202_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5202_, 0, v_a_5196_);
v___x_5201_ = v_reuseFailAlloc_5202_;
goto v_reusejp_5200_;
}
v_reusejp_5200_:
{
return v___x_5201_;
}
}
}
}
case 8:
{
lean_object* v_fvarId_5204_; lean_object* v_i_5205_; lean_object* v_y_5206_; lean_object* v_k_5207_; lean_object* v___x_5208_; 
v_fvarId_5204_ = lean_ctor_get(v_code_4872_, 0);
v_i_5205_ = lean_ctor_get(v_code_4872_, 1);
v_y_5206_ = lean_ctor_get(v_code_4872_, 2);
v_k_5207_ = lean_ctor_get(v_code_4872_, 3);
lean_inc_ref(v_k_5207_);
v___x_5208_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_5207_, v_a_4873_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_);
if (lean_ptr_tag(v___x_5208_) == 0)
{
lean_object* v_a_5209_; lean_object* v___x_5210_; 
v_a_5209_ = lean_ctor_get(v___x_5208_, 0);
lean_inc(v_a_5209_);
lean_dec_ref_known(v___x_5208_, 1);
lean_inc(v_fvarId_5204_);
v___x_5210_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_5204_, v_a_4873_, v_a_4874_);
if (lean_ptr_tag(v___x_5210_) == 0)
{
lean_object* v___x_5212_; uint8_t v_isShared_5213_; uint8_t v_isSharedCheck_5234_; 
v_isSharedCheck_5234_ = !lean_is_exclusive(v___x_5210_);
if (v_isSharedCheck_5234_ == 0)
{
lean_object* v_unused_5235_; 
v_unused_5235_ = lean_ctor_get(v___x_5210_, 0);
lean_dec(v_unused_5235_);
v___x_5212_ = v___x_5210_;
v_isShared_5213_ = v_isSharedCheck_5234_;
goto v_resetjp_5211_;
}
else
{
lean_dec(v___x_5210_);
v___x_5212_ = lean_box(0);
v_isShared_5213_ = v_isSharedCheck_5234_;
goto v_resetjp_5211_;
}
v_resetjp_5211_:
{
size_t v___x_5214_; size_t v___x_5215_; uint8_t v___x_5216_; 
v___x_5214_ = lean_ptr_addr(v_k_5207_);
v___x_5215_ = lean_ptr_addr(v_a_5209_);
v___x_5216_ = lean_usize_dec_eq(v___x_5214_, v___x_5215_);
if (v___x_5216_ == 0)
{
lean_object* v___x_5218_; uint8_t v_isShared_5219_; uint8_t v_isSharedCheck_5226_; 
lean_inc(v_y_5206_);
lean_inc(v_i_5205_);
lean_inc(v_fvarId_5204_);
v_isSharedCheck_5226_ = !lean_is_exclusive(v_code_4872_);
if (v_isSharedCheck_5226_ == 0)
{
lean_object* v_unused_5227_; lean_object* v_unused_5228_; lean_object* v_unused_5229_; lean_object* v_unused_5230_; 
v_unused_5227_ = lean_ctor_get(v_code_4872_, 3);
lean_dec(v_unused_5227_);
v_unused_5228_ = lean_ctor_get(v_code_4872_, 2);
lean_dec(v_unused_5228_);
v_unused_5229_ = lean_ctor_get(v_code_4872_, 1);
lean_dec(v_unused_5229_);
v_unused_5230_ = lean_ctor_get(v_code_4872_, 0);
lean_dec(v_unused_5230_);
v___x_5218_ = v_code_4872_;
v_isShared_5219_ = v_isSharedCheck_5226_;
goto v_resetjp_5217_;
}
else
{
lean_dec(v_code_4872_);
v___x_5218_ = lean_box(0);
v_isShared_5219_ = v_isSharedCheck_5226_;
goto v_resetjp_5217_;
}
v_resetjp_5217_:
{
lean_object* v___x_5221_; 
if (v_isShared_5219_ == 0)
{
lean_ctor_set(v___x_5218_, 3, v_a_5209_);
v___x_5221_ = v___x_5218_;
goto v_reusejp_5220_;
}
else
{
lean_object* v_reuseFailAlloc_5225_; 
v_reuseFailAlloc_5225_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5225_, 0, v_fvarId_5204_);
lean_ctor_set(v_reuseFailAlloc_5225_, 1, v_i_5205_);
lean_ctor_set(v_reuseFailAlloc_5225_, 2, v_y_5206_);
lean_ctor_set(v_reuseFailAlloc_5225_, 3, v_a_5209_);
v___x_5221_ = v_reuseFailAlloc_5225_;
goto v_reusejp_5220_;
}
v_reusejp_5220_:
{
lean_object* v___x_5223_; 
if (v_isShared_5213_ == 0)
{
lean_ctor_set(v___x_5212_, 0, v___x_5221_);
v___x_5223_ = v___x_5212_;
goto v_reusejp_5222_;
}
else
{
lean_object* v_reuseFailAlloc_5224_; 
v_reuseFailAlloc_5224_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5224_, 0, v___x_5221_);
v___x_5223_ = v_reuseFailAlloc_5224_;
goto v_reusejp_5222_;
}
v_reusejp_5222_:
{
return v___x_5223_;
}
}
}
}
else
{
lean_object* v___x_5232_; 
lean_dec(v_a_5209_);
if (v_isShared_5213_ == 0)
{
lean_ctor_set(v___x_5212_, 0, v_code_4872_);
v___x_5232_ = v___x_5212_;
goto v_reusejp_5231_;
}
else
{
lean_object* v_reuseFailAlloc_5233_; 
v_reuseFailAlloc_5233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5233_, 0, v_code_4872_);
v___x_5232_ = v_reuseFailAlloc_5233_;
goto v_reusejp_5231_;
}
v_reusejp_5231_:
{
return v___x_5232_;
}
}
}
}
else
{
lean_object* v_a_5236_; lean_object* v___x_5238_; uint8_t v_isShared_5239_; uint8_t v_isSharedCheck_5243_; 
lean_dec(v_a_5209_);
lean_dec_ref_known(v_code_4872_, 4);
v_a_5236_ = lean_ctor_get(v___x_5210_, 0);
v_isSharedCheck_5243_ = !lean_is_exclusive(v___x_5210_);
if (v_isSharedCheck_5243_ == 0)
{
v___x_5238_ = v___x_5210_;
v_isShared_5239_ = v_isSharedCheck_5243_;
goto v_resetjp_5237_;
}
else
{
lean_inc(v_a_5236_);
lean_dec(v___x_5210_);
v___x_5238_ = lean_box(0);
v_isShared_5239_ = v_isSharedCheck_5243_;
goto v_resetjp_5237_;
}
v_resetjp_5237_:
{
lean_object* v___x_5241_; 
if (v_isShared_5239_ == 0)
{
v___x_5241_ = v___x_5238_;
goto v_reusejp_5240_;
}
else
{
lean_object* v_reuseFailAlloc_5242_; 
v_reuseFailAlloc_5242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5242_, 0, v_a_5236_);
v___x_5241_ = v_reuseFailAlloc_5242_;
goto v_reusejp_5240_;
}
v_reusejp_5240_:
{
return v___x_5241_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_4872_, 4);
return v___x_5208_;
}
}
case 9:
{
lean_object* v_fvarId_5244_; lean_object* v_i_5245_; lean_object* v_offset_5246_; lean_object* v_y_5247_; lean_object* v_ty_5248_; lean_object* v_k_5249_; lean_object* v___x_5250_; 
v_fvarId_5244_ = lean_ctor_get(v_code_4872_, 0);
v_i_5245_ = lean_ctor_get(v_code_4872_, 1);
v_offset_5246_ = lean_ctor_get(v_code_4872_, 2);
v_y_5247_ = lean_ctor_get(v_code_4872_, 3);
v_ty_5248_ = lean_ctor_get(v_code_4872_, 4);
v_k_5249_ = lean_ctor_get(v_code_4872_, 5);
lean_inc_ref(v_k_5249_);
v___x_5250_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_5249_, v_a_4873_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_);
if (lean_ptr_tag(v___x_5250_) == 0)
{
lean_object* v_a_5251_; lean_object* v___x_5252_; 
v_a_5251_ = lean_ctor_get(v___x_5250_, 0);
lean_inc(v_a_5251_);
lean_dec_ref_known(v___x_5250_, 1);
lean_inc(v_fvarId_5244_);
v___x_5252_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_5244_, v_a_4873_, v_a_4874_);
if (lean_ptr_tag(v___x_5252_) == 0)
{
lean_object* v___x_5254_; uint8_t v_isShared_5255_; uint8_t v_isSharedCheck_5278_; 
v_isSharedCheck_5278_ = !lean_is_exclusive(v___x_5252_);
if (v_isSharedCheck_5278_ == 0)
{
lean_object* v_unused_5279_; 
v_unused_5279_ = lean_ctor_get(v___x_5252_, 0);
lean_dec(v_unused_5279_);
v___x_5254_ = v___x_5252_;
v_isShared_5255_ = v_isSharedCheck_5278_;
goto v_resetjp_5253_;
}
else
{
lean_dec(v___x_5252_);
v___x_5254_ = lean_box(0);
v_isShared_5255_ = v_isSharedCheck_5278_;
goto v_resetjp_5253_;
}
v_resetjp_5253_:
{
size_t v___x_5256_; size_t v___x_5257_; uint8_t v___x_5258_; 
v___x_5256_ = lean_ptr_addr(v_k_5249_);
v___x_5257_ = lean_ptr_addr(v_a_5251_);
v___x_5258_ = lean_usize_dec_eq(v___x_5256_, v___x_5257_);
if (v___x_5258_ == 0)
{
lean_object* v___x_5260_; uint8_t v_isShared_5261_; uint8_t v_isSharedCheck_5268_; 
lean_inc_ref(v_ty_5248_);
lean_inc(v_y_5247_);
lean_inc(v_offset_5246_);
lean_inc(v_i_5245_);
lean_inc(v_fvarId_5244_);
v_isSharedCheck_5268_ = !lean_is_exclusive(v_code_4872_);
if (v_isSharedCheck_5268_ == 0)
{
lean_object* v_unused_5269_; lean_object* v_unused_5270_; lean_object* v_unused_5271_; lean_object* v_unused_5272_; lean_object* v_unused_5273_; lean_object* v_unused_5274_; 
v_unused_5269_ = lean_ctor_get(v_code_4872_, 5);
lean_dec(v_unused_5269_);
v_unused_5270_ = lean_ctor_get(v_code_4872_, 4);
lean_dec(v_unused_5270_);
v_unused_5271_ = lean_ctor_get(v_code_4872_, 3);
lean_dec(v_unused_5271_);
v_unused_5272_ = lean_ctor_get(v_code_4872_, 2);
lean_dec(v_unused_5272_);
v_unused_5273_ = lean_ctor_get(v_code_4872_, 1);
lean_dec(v_unused_5273_);
v_unused_5274_ = lean_ctor_get(v_code_4872_, 0);
lean_dec(v_unused_5274_);
v___x_5260_ = v_code_4872_;
v_isShared_5261_ = v_isSharedCheck_5268_;
goto v_resetjp_5259_;
}
else
{
lean_dec(v_code_4872_);
v___x_5260_ = lean_box(0);
v_isShared_5261_ = v_isSharedCheck_5268_;
goto v_resetjp_5259_;
}
v_resetjp_5259_:
{
lean_object* v___x_5263_; 
if (v_isShared_5261_ == 0)
{
lean_ctor_set(v___x_5260_, 5, v_a_5251_);
v___x_5263_ = v___x_5260_;
goto v_reusejp_5262_;
}
else
{
lean_object* v_reuseFailAlloc_5267_; 
v_reuseFailAlloc_5267_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5267_, 0, v_fvarId_5244_);
lean_ctor_set(v_reuseFailAlloc_5267_, 1, v_i_5245_);
lean_ctor_set(v_reuseFailAlloc_5267_, 2, v_offset_5246_);
lean_ctor_set(v_reuseFailAlloc_5267_, 3, v_y_5247_);
lean_ctor_set(v_reuseFailAlloc_5267_, 4, v_ty_5248_);
lean_ctor_set(v_reuseFailAlloc_5267_, 5, v_a_5251_);
v___x_5263_ = v_reuseFailAlloc_5267_;
goto v_reusejp_5262_;
}
v_reusejp_5262_:
{
lean_object* v___x_5265_; 
if (v_isShared_5255_ == 0)
{
lean_ctor_set(v___x_5254_, 0, v___x_5263_);
v___x_5265_ = v___x_5254_;
goto v_reusejp_5264_;
}
else
{
lean_object* v_reuseFailAlloc_5266_; 
v_reuseFailAlloc_5266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5266_, 0, v___x_5263_);
v___x_5265_ = v_reuseFailAlloc_5266_;
goto v_reusejp_5264_;
}
v_reusejp_5264_:
{
return v___x_5265_;
}
}
}
}
else
{
lean_object* v___x_5276_; 
lean_dec(v_a_5251_);
if (v_isShared_5255_ == 0)
{
lean_ctor_set(v___x_5254_, 0, v_code_4872_);
v___x_5276_ = v___x_5254_;
goto v_reusejp_5275_;
}
else
{
lean_object* v_reuseFailAlloc_5277_; 
v_reuseFailAlloc_5277_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5277_, 0, v_code_4872_);
v___x_5276_ = v_reuseFailAlloc_5277_;
goto v_reusejp_5275_;
}
v_reusejp_5275_:
{
return v___x_5276_;
}
}
}
}
else
{
lean_object* v_a_5280_; lean_object* v___x_5282_; uint8_t v_isShared_5283_; uint8_t v_isSharedCheck_5287_; 
lean_dec(v_a_5251_);
lean_dec_ref_known(v_code_4872_, 6);
v_a_5280_ = lean_ctor_get(v___x_5252_, 0);
v_isSharedCheck_5287_ = !lean_is_exclusive(v___x_5252_);
if (v_isSharedCheck_5287_ == 0)
{
v___x_5282_ = v___x_5252_;
v_isShared_5283_ = v_isSharedCheck_5287_;
goto v_resetjp_5281_;
}
else
{
lean_inc(v_a_5280_);
lean_dec(v___x_5252_);
v___x_5282_ = lean_box(0);
v_isShared_5283_ = v_isSharedCheck_5287_;
goto v_resetjp_5281_;
}
v_resetjp_5281_:
{
lean_object* v___x_5285_; 
if (v_isShared_5283_ == 0)
{
v___x_5285_ = v___x_5282_;
goto v_reusejp_5284_;
}
else
{
lean_object* v_reuseFailAlloc_5286_; 
v_reuseFailAlloc_5286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5286_, 0, v_a_5280_);
v___x_5285_ = v_reuseFailAlloc_5286_;
goto v_reusejp_5284_;
}
v_reusejp_5284_:
{
return v___x_5285_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_4872_, 6);
return v___x_5250_;
}
}
default: 
{
lean_object* v___x_5288_; lean_object* v___x_5289_; 
lean_dec_ref(v_code_4872_);
v___x_5288_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1);
v___x_5289_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(v___x_5288_, v_a_4873_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_);
return v___x_5289_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(lean_object* v_cases_5290_, size_t v_sz_5291_, size_t v_i_5292_, lean_object* v_bs_5293_, lean_object* v___y_5294_, lean_object* v___y_5295_, lean_object* v___y_5296_, lean_object* v___y_5297_, lean_object* v___y_5298_, lean_object* v___y_5299_){
_start:
{
uint8_t v___x_5301_; 
v___x_5301_ = lean_usize_dec_lt(v_i_5292_, v_sz_5291_);
if (v___x_5301_ == 0)
{
lean_object* v___x_5302_; 
lean_dec_ref(v_cases_5290_);
v___x_5302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5302_, 0, v_bs_5293_);
return v___x_5302_;
}
else
{
lean_object* v_v_5303_; lean_object* v___x_5304_; lean_object* v_bs_x27_5305_; lean_object* v___x_5306_; lean_object* v_a_5308_; lean_object* v___x_5317_; lean_object* v___x_5318_; lean_object* v___x_5319_; 
v_v_5303_ = lean_array_uget(v_bs_5293_, v_i_5292_);
v___x_5304_ = lean_unsigned_to_nat(0u);
v_bs_x27_5305_ = lean_array_uset(v_bs_5293_, v_i_5292_, v___x_5304_);
v___x_5306_ = lean_st_ref_get(v___y_5295_);
v___x_5317_ = lean_st_ref_take(v___y_5295_);
lean_dec(v___x_5317_);
v___x_5318_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5319_ = lean_st_ref_put(v___y_5295_, v___x_5318_);
if (lean_obj_tag(v_v_5303_) == 1)
{
lean_object* v_info_5320_; lean_object* v_code_5321_; lean_object* v_discr_5322_; lean_object* v_resetTargets_5323_; lean_object* v_unconditionalBorrows_5324_; lean_object* v_derivedValMap_5325_; lean_object* v_varMap_5326_; lean_object* v_jpLiveVarMap_5327_; lean_object* v_idx_5328_; lean_object* v___y_5330_; lean_object* v___x_5345_; 
v_info_5320_ = lean_ctor_get(v_v_5303_, 0);
v_code_5321_ = lean_ctor_get(v_v_5303_, 1);
v_discr_5322_ = lean_ctor_get(v_cases_5290_, 2);
v_resetTargets_5323_ = lean_ctor_get(v___y_5294_, 0);
v_unconditionalBorrows_5324_ = lean_ctor_get(v___y_5294_, 1);
v_derivedValMap_5325_ = lean_ctor_get(v___y_5294_, 2);
v_varMap_5326_ = lean_ctor_get(v___y_5294_, 3);
v_jpLiveVarMap_5327_ = lean_ctor_get(v___y_5294_, 4);
v_idx_5328_ = lean_ctor_get(v___y_5294_, 5);
v___x_5345_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_varMap_5326_, v_discr_5322_);
if (!lean_is_scalar(v___x_5345_))
{
lean_object* v_val_5346_; lean_object* v___x_5348_; uint8_t v_isShared_5349_; uint8_t v_isSharedCheck_5367_; 
v_val_5346_ = lean_ctor_get(v___x_5345_, 0);
v_isSharedCheck_5367_ = !lean_is_exclusive(v___x_5345_);
if (v_isSharedCheck_5367_ == 0)
{
v___x_5348_ = v___x_5345_;
v_isShared_5349_ = v_isSharedCheck_5367_;
goto v_resetjp_5347_;
}
else
{
lean_inc(v_val_5346_);
lean_dec(v___x_5345_);
v___x_5348_ = lean_box(0);
v_isShared_5349_ = v_isSharedCheck_5367_;
goto v_resetjp_5347_;
}
v_resetjp_5347_:
{
uint8_t v_persistent_5350_; lean_object* v___x_5352_; uint8_t v_isShared_5353_; uint8_t v_isSharedCheck_5364_; 
v_persistent_5350_ = lean_ctor_get_uint8(v_val_5346_, sizeof(void*)*2 + 2);
v_isSharedCheck_5364_ = !lean_is_exclusive(v_val_5346_);
if (v_isSharedCheck_5364_ == 0)
{
lean_object* v_unused_5365_; lean_object* v_unused_5366_; 
v_unused_5365_ = lean_ctor_get(v_val_5346_, 1);
lean_dec(v_unused_5365_);
v_unused_5366_ = lean_ctor_get(v_val_5346_, 0);
lean_dec(v_unused_5366_);
v___x_5352_ = v_val_5346_;
v_isShared_5353_ = v_isSharedCheck_5364_;
goto v_resetjp_5351_;
}
else
{
lean_dec(v_val_5346_);
v___x_5352_ = lean_box(0);
v_isShared_5353_ = v_isSharedCheck_5364_;
goto v_resetjp_5351_;
}
v_resetjp_5351_:
{
uint8_t v___x_5354_; lean_object* v___x_5355_; lean_object* v___x_5356_; lean_object* v___x_5358_; 
v___x_5354_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_info_5320_);
v___x_5355_ = lean_unsigned_to_nat(1u);
v___x_5356_ = lean_nat_add(v_idx_5328_, v___x_5355_);
lean_inc_ref(v_info_5320_);
if (v_isShared_5349_ == 0)
{
lean_ctor_set(v___x_5348_, 0, v_info_5320_);
v___x_5358_ = v___x_5348_;
goto v_reusejp_5357_;
}
else
{
lean_object* v_reuseFailAlloc_5363_; 
v_reuseFailAlloc_5363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5363_, 0, v_info_5320_);
v___x_5358_ = v_reuseFailAlloc_5363_;
goto v_reusejp_5357_;
}
v_reusejp_5357_:
{
lean_object* v___x_5360_; 
if (v_isShared_5353_ == 0)
{
lean_ctor_set(v___x_5352_, 1, v___x_5358_);
lean_ctor_set(v___x_5352_, 0, v___x_5356_);
v___x_5360_ = v___x_5352_;
goto v_reusejp_5359_;
}
else
{
lean_object* v_reuseFailAlloc_5362_; 
v_reuseFailAlloc_5362_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_5362_, 0, v___x_5356_);
lean_ctor_set(v_reuseFailAlloc_5362_, 1, v___x_5358_);
lean_ctor_set_uint8(v_reuseFailAlloc_5362_, sizeof(void*)*2 + 2, v_persistent_5350_);
v___x_5360_ = v_reuseFailAlloc_5362_;
goto v_reusejp_5359_;
}
v_reusejp_5359_:
{
lean_object* v___x_5361_; 
lean_ctor_set_uint8(v___x_5360_, sizeof(void*)*2, v___x_5354_);
lean_ctor_set_uint8(v___x_5360_, sizeof(void*)*2 + 1, v___x_5354_);
lean_inc(v_varMap_5326_);
lean_inc(v_discr_5322_);
v___x_5361_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_5322_, v___x_5360_, v_varMap_5326_);
v___y_5330_ = v___x_5361_;
goto v___jp_5329_;
}
}
}
}
}
else
{
lean_inc(v_varMap_5326_);
v___y_5330_ = v_varMap_5326_;
goto v___jp_5329_;
}
v___jp_5329_:
{
lean_object* v___x_5331_; lean_object* v___x_5332_; lean_object* v___x_5333_; lean_object* v___x_5334_; 
v___x_5331_ = lean_unsigned_to_nat(1u);
v___x_5332_ = lean_nat_add(v_idx_5328_, v___x_5331_);
lean_inc(v_jpLiveVarMap_5327_);
lean_inc(v_derivedValMap_5325_);
lean_inc(v_unconditionalBorrows_5324_);
lean_inc_ref(v_resetTargets_5323_);
v___x_5333_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5333_, 0, v_resetTargets_5323_);
lean_ctor_set(v___x_5333_, 1, v_unconditionalBorrows_5324_);
lean_ctor_set(v___x_5333_, 2, v_derivedValMap_5325_);
lean_ctor_set(v___x_5333_, 3, v___y_5330_);
lean_ctor_set(v___x_5333_, 4, v_jpLiveVarMap_5327_);
lean_ctor_set(v___x_5333_, 5, v___x_5332_);
lean_inc_ref(v_code_5321_);
v___x_5334_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5321_, v___x_5333_, v___y_5295_, v___y_5296_, v___y_5297_, v___y_5298_, v___y_5299_);
lean_dec_ref_known(v___x_5333_, 6);
if (lean_ptr_tag(v___x_5334_) == 0)
{
lean_object* v_a_5335_; lean_object* v___x_5336_; 
v_a_5335_ = lean_ctor_get(v___x_5334_, 0);
lean_inc(v_a_5335_);
lean_dec_ref_known(v___x_5334_, 1);
v___x_5336_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_5303_, v_a_5335_);
v_a_5308_ = v___x_5336_;
goto v___jp_5307_;
}
else
{
lean_object* v_a_5337_; lean_object* v___x_5339_; uint8_t v_isShared_5340_; uint8_t v_isSharedCheck_5344_; 
lean_dec_ref_known(v_v_5303_, 2);
lean_dec(v___x_5306_);
lean_dec_ref(v_bs_x27_5305_);
lean_dec_ref(v_cases_5290_);
v_a_5337_ = lean_ctor_get(v___x_5334_, 0);
v_isSharedCheck_5344_ = !lean_is_exclusive(v___x_5334_);
if (v_isSharedCheck_5344_ == 0)
{
v___x_5339_ = v___x_5334_;
v_isShared_5340_ = v_isSharedCheck_5344_;
goto v_resetjp_5338_;
}
else
{
lean_inc(v_a_5337_);
lean_dec(v___x_5334_);
v___x_5339_ = lean_box(0);
v_isShared_5340_ = v_isSharedCheck_5344_;
goto v_resetjp_5338_;
}
v_resetjp_5338_:
{
lean_object* v___x_5342_; 
if (v_isShared_5340_ == 0)
{
v___x_5342_ = v___x_5339_;
goto v_reusejp_5341_;
}
else
{
lean_object* v_reuseFailAlloc_5343_; 
v_reuseFailAlloc_5343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5343_, 0, v_a_5337_);
v___x_5342_ = v_reuseFailAlloc_5343_;
goto v_reusejp_5341_;
}
v_reusejp_5341_:
{
return v___x_5342_;
}
}
}
}
}
else
{
lean_object* v_code_5368_; lean_object* v___x_5369_; 
v_code_5368_ = lean_ctor_get(v_v_5303_, 0);
lean_inc_ref(v_code_5368_);
v___x_5369_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5368_, v___y_5294_, v___y_5295_, v___y_5296_, v___y_5297_, v___y_5298_, v___y_5299_);
if (lean_ptr_tag(v___x_5369_) == 0)
{
lean_object* v_a_5370_; lean_object* v___x_5371_; 
v_a_5370_ = lean_ctor_get(v___x_5369_, 0);
lean_inc(v_a_5370_);
lean_dec_ref_known(v___x_5369_, 1);
v___x_5371_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_5303_, v_a_5370_);
v_a_5308_ = v___x_5371_;
goto v___jp_5307_;
}
else
{
lean_object* v_a_5372_; lean_object* v___x_5374_; uint8_t v_isShared_5375_; uint8_t v_isSharedCheck_5379_; 
lean_dec_ref_known(v_v_5303_, 1);
lean_dec(v___x_5306_);
lean_dec_ref(v_bs_x27_5305_);
lean_dec_ref(v_cases_5290_);
v_a_5372_ = lean_ctor_get(v___x_5369_, 0);
v_isSharedCheck_5379_ = !lean_is_exclusive(v___x_5369_);
if (v_isSharedCheck_5379_ == 0)
{
v___x_5374_ = v___x_5369_;
v_isShared_5375_ = v_isSharedCheck_5379_;
goto v_resetjp_5373_;
}
else
{
lean_inc(v_a_5372_);
lean_dec(v___x_5369_);
v___x_5374_ = lean_box(0);
v_isShared_5375_ = v_isSharedCheck_5379_;
goto v_resetjp_5373_;
}
v_resetjp_5373_:
{
lean_object* v___x_5377_; 
if (v_isShared_5375_ == 0)
{
v___x_5377_ = v___x_5374_;
goto v_reusejp_5376_;
}
else
{
lean_object* v_reuseFailAlloc_5378_; 
v_reuseFailAlloc_5378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5378_, 0, v_a_5372_);
v___x_5377_ = v_reuseFailAlloc_5378_;
goto v_reusejp_5376_;
}
v_reusejp_5376_:
{
return v___x_5377_;
}
}
}
}
v___jp_5307_:
{
lean_object* v___x_5309_; lean_object* v___x_5310_; lean_object* v___x_5311_; lean_object* v___x_5312_; size_t v___x_5313_; size_t v___x_5314_; lean_object* v___x_5315_; 
v___x_5309_ = lean_st_ref_get(v___y_5295_);
v___x_5310_ = lean_st_ref_take(v___y_5295_);
lean_dec(v___x_5310_);
v___x_5311_ = lean_st_ref_put(v___y_5295_, v___x_5306_);
v___x_5312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5312_, 0, v_a_5308_);
lean_ctor_set(v___x_5312_, 1, v___x_5309_);
v___x_5313_ = ((size_t)1ULL);
v___x_5314_ = lean_usize_add(v_i_5292_, v___x_5313_);
v___x_5315_ = lean_array_uset(v_bs_x27_5305_, v_i_5292_, v___x_5312_);
v_i_5292_ = v___x_5314_;
v_bs_5293_ = v___x_5315_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6___boxed(lean_object* v_cases_5380_, lean_object* v_sz_5381_, lean_object* v_i_5382_, lean_object* v_bs_5383_, lean_object* v___y_5384_, lean_object* v___y_5385_, lean_object* v___y_5386_, lean_object* v___y_5387_, lean_object* v___y_5388_, lean_object* v___y_5389_, lean_object* v___y_5390_){
_start:
{
size_t v_sz_boxed_5391_; size_t v_i_boxed_5392_; lean_object* v_res_5393_; 
v_sz_boxed_5391_ = lean_unbox_usize(v_sz_5381_);
lean_dec(v_sz_5381_);
v_i_boxed_5392_ = lean_unbox_usize(v_i_5382_);
lean_dec(v_i_5382_);
v_res_5393_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(v_cases_5380_, v_sz_boxed_5391_, v_i_boxed_5392_, v_bs_5383_, v___y_5384_, v___y_5385_, v___y_5386_, v___y_5387_, v___y_5388_, v___y_5389_);
lean_dec(v___y_5389_);
lean_dec_ref(v___y_5388_);
lean_dec(v___y_5387_);
lean_dec_ref(v___y_5386_);
lean_dec(v___y_5385_);
lean_dec_ref(v___y_5384_);
return v_res_5393_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___boxed(lean_object* v_code_5394_, lean_object* v_a_5395_, lean_object* v_a_5396_, lean_object* v_a_5397_, lean_object* v_a_5398_, lean_object* v_a_5399_, lean_object* v_a_5400_, lean_object* v_a_5401_){
_start:
{
lean_object* v_res_5402_; 
v_res_5402_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5394_, v_a_5395_, v_a_5396_, v_a_5397_, v_a_5398_, v_a_5399_, v_a_5400_);
lean_dec(v_a_5400_);
lean_dec_ref(v_a_5399_);
lean_dec(v_a_5398_);
lean_dec_ref(v_a_5397_);
lean_dec(v_a_5396_);
lean_dec_ref(v_a_5395_);
return v_res_5402_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1(lean_object* v_00_u03b2_5403_, lean_object* v_m_5404_, lean_object* v_a_5405_, lean_object* v_b_5406_){
_start:
{
lean_object* v___x_5407_; 
v___x_5407_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(v_m_5404_, v_a_5405_, v_b_5406_);
return v___x_5407_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_5408_, lean_object* v_a_5409_, lean_object* v_b_5410_, lean_object* v_x_5411_){
_start:
{
lean_object* v___x_5412_; 
v___x_5412_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(v_a_5409_, v_b_5410_, v_x_5411_);
return v___x_5412_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(lean_object* v_decl_5413_, lean_object* v_code_5414_, lean_object* v_a_5415_, lean_object* v_a_5416_, lean_object* v_a_5417_, lean_object* v_a_5418_, lean_object* v_a_5419_, lean_object* v_a_5420_){
_start:
{
lean_object* v_toSignature_5422_; lean_object* v_params_5423_; lean_object* v___x_5424_; lean_object* v___x_5425_; uint8_t v___x_5426_; 
v_toSignature_5422_ = lean_ctor_get(v_decl_5413_, 0);
v_params_5423_ = lean_ctor_get(v_toSignature_5422_, 3);
v___x_5424_ = lean_unsigned_to_nat(0u);
v___x_5425_ = lean_array_get_size(v_params_5423_);
v___x_5426_ = lean_nat_dec_lt(v___x_5424_, v___x_5425_);
if (v___x_5426_ == 0)
{
lean_object* v___x_5427_; 
v___x_5427_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5414_, v_a_5415_, v_a_5416_, v_a_5417_, v_a_5418_, v_a_5419_, v_a_5420_);
if (lean_ptr_tag(v___x_5427_) == 0)
{
lean_object* v_a_5428_; lean_object* v___x_5429_; 
v_a_5428_ = lean_ctor_get(v___x_5427_, 0);
lean_inc(v_a_5428_);
lean_dec_ref_known(v___x_5427_, 1);
v___x_5429_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_5423_, v_a_5428_, v_a_5415_, v_a_5416_, v_a_5417_, v_a_5418_, v_a_5419_, v_a_5420_);
return v___x_5429_;
}
else
{
return v___x_5427_;
}
}
else
{
size_t v___x_5430_; size_t v___x_5431_; lean_object* v___x_5432_; lean_object* v___x_5433_; 
v___x_5430_ = ((size_t)0ULL);
v___x_5431_ = lean_usize_of_nat(v___x_5425_);
lean_inc_ref(v_a_5415_);
v___x_5432_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_params_5423_, v___x_5430_, v___x_5431_, v_a_5415_);
v___x_5433_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5414_, v___x_5432_, v_a_5416_, v_a_5417_, v_a_5418_, v_a_5419_, v_a_5420_);
if (lean_ptr_tag(v___x_5433_) == 0)
{
lean_object* v_a_5434_; lean_object* v___x_5435_; 
v_a_5434_ = lean_ctor_get(v___x_5433_, 0);
lean_inc(v_a_5434_);
lean_dec_ref_known(v___x_5433_, 1);
v___x_5435_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_5423_, v_a_5434_, v___x_5432_, v_a_5416_, v_a_5417_, v_a_5418_, v_a_5419_, v_a_5420_);
lean_dec_ref(v___x_5432_);
return v___x_5435_;
}
else
{
lean_dec_ref(v___x_5432_);
return v___x_5433_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go___boxed(lean_object* v_decl_5436_, lean_object* v_code_5437_, lean_object* v_a_5438_, lean_object* v_a_5439_, lean_object* v_a_5440_, lean_object* v_a_5441_, lean_object* v_a_5442_, lean_object* v_a_5443_, lean_object* v_a_5444_){
_start:
{
lean_object* v_res_5445_; 
v_res_5445_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(v_decl_5436_, v_code_5437_, v_a_5438_, v_a_5439_, v_a_5440_, v_a_5441_, v_a_5442_, v_a_5443_);
lean_dec(v_a_5443_);
lean_dec_ref(v_a_5442_);
lean_dec(v_a_5441_);
lean_dec_ref(v_a_5440_);
lean_dec(v_a_5439_);
lean_dec_ref(v_a_5438_);
lean_dec_ref(v_decl_5436_);
return v_res_5445_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(lean_object* v_f_5446_, lean_object* v_v_5447_, lean_object* v___y_5448_, lean_object* v___y_5449_, lean_object* v___y_5450_, lean_object* v___y_5451_){
_start:
{
if (lean_ptr_tag(v_v_5447_) == 0)
{
lean_object* v_code_5453_; lean_object* v___x_5455_; uint8_t v_isShared_5456_; uint8_t v_isSharedCheck_5477_; 
v_code_5453_ = lean_ctor_get(v_v_5447_, 0);
v_isSharedCheck_5477_ = !lean_is_exclusive(v_v_5447_);
if (v_isSharedCheck_5477_ == 0)
{
v___x_5455_ = v_v_5447_;
v_isShared_5456_ = v_isSharedCheck_5477_;
goto v_resetjp_5454_;
}
else
{
lean_inc(v_code_5453_);
lean_dec(v_v_5447_);
v___x_5455_ = lean_box(0);
v_isShared_5456_ = v_isSharedCheck_5477_;
goto v_resetjp_5454_;
}
v_resetjp_5454_:
{
lean_object* v___x_5457_; 
lean_inc(v___y_5451_);
lean_inc_ref(v___y_5450_);
lean_inc(v___y_5449_);
lean_inc_ref(v___y_5448_);
v___x_5457_ = lean_apply_6(v_f_5446_, v_code_5453_, v___y_5448_, v___y_5449_, v___y_5450_, v___y_5451_, lean_box(0));
if (lean_ptr_tag(v___x_5457_) == 0)
{
lean_object* v_a_5458_; lean_object* v___x_5460_; uint8_t v_isShared_5461_; uint8_t v_isSharedCheck_5468_; 
v_a_5458_ = lean_ctor_get(v___x_5457_, 0);
v_isSharedCheck_5468_ = !lean_is_exclusive(v___x_5457_);
if (v_isSharedCheck_5468_ == 0)
{
v___x_5460_ = v___x_5457_;
v_isShared_5461_ = v_isSharedCheck_5468_;
goto v_resetjp_5459_;
}
else
{
lean_inc(v_a_5458_);
lean_dec(v___x_5457_);
v___x_5460_ = lean_box(0);
v_isShared_5461_ = v_isSharedCheck_5468_;
goto v_resetjp_5459_;
}
v_resetjp_5459_:
{
lean_object* v___x_5463_; 
if (v_isShared_5456_ == 0)
{
lean_ctor_set(v___x_5455_, 0, v_a_5458_);
v___x_5463_ = v___x_5455_;
goto v_reusejp_5462_;
}
else
{
lean_object* v_reuseFailAlloc_5467_; 
v_reuseFailAlloc_5467_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5467_, 0, v_a_5458_);
v___x_5463_ = v_reuseFailAlloc_5467_;
goto v_reusejp_5462_;
}
v_reusejp_5462_:
{
lean_object* v___x_5465_; 
if (v_isShared_5461_ == 0)
{
lean_ctor_set(v___x_5460_, 0, v___x_5463_);
v___x_5465_ = v___x_5460_;
goto v_reusejp_5464_;
}
else
{
lean_object* v_reuseFailAlloc_5466_; 
v_reuseFailAlloc_5466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5466_, 0, v___x_5463_);
v___x_5465_ = v_reuseFailAlloc_5466_;
goto v_reusejp_5464_;
}
v_reusejp_5464_:
{
return v___x_5465_;
}
}
}
}
else
{
lean_object* v_a_5469_; lean_object* v___x_5471_; uint8_t v_isShared_5472_; uint8_t v_isSharedCheck_5476_; 
lean_del_object(v___x_5455_);
v_a_5469_ = lean_ctor_get(v___x_5457_, 0);
v_isSharedCheck_5476_ = !lean_is_exclusive(v___x_5457_);
if (v_isSharedCheck_5476_ == 0)
{
v___x_5471_ = v___x_5457_;
v_isShared_5472_ = v_isSharedCheck_5476_;
goto v_resetjp_5470_;
}
else
{
lean_inc(v_a_5469_);
lean_dec(v___x_5457_);
v___x_5471_ = lean_box(0);
v_isShared_5472_ = v_isSharedCheck_5476_;
goto v_resetjp_5470_;
}
v_resetjp_5470_:
{
lean_object* v___x_5474_; 
if (v_isShared_5472_ == 0)
{
v___x_5474_ = v___x_5471_;
goto v_reusejp_5473_;
}
else
{
lean_object* v_reuseFailAlloc_5475_; 
v_reuseFailAlloc_5475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5475_, 0, v_a_5469_);
v___x_5474_ = v_reuseFailAlloc_5475_;
goto v_reusejp_5473_;
}
v_reusejp_5473_:
{
return v___x_5474_;
}
}
}
}
}
else
{
lean_object* v___x_5478_; 
lean_dec_ref(v_f_5446_);
v___x_5478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5478_, 0, v_v_5447_);
return v___x_5478_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg___boxed(lean_object* v_f_5479_, lean_object* v_v_5480_, lean_object* v___y_5481_, lean_object* v___y_5482_, lean_object* v___y_5483_, lean_object* v___y_5484_, lean_object* v___y_5485_){
_start:
{
lean_object* v_res_5486_; 
v_res_5486_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(v_f_5479_, v_v_5480_, v___y_5481_, v___y_5482_, v___y_5483_, v___y_5484_);
lean_dec(v___y_5484_);
lean_dec_ref(v___y_5483_);
lean_dec(v___y_5482_);
lean_dec_ref(v___y_5481_);
return v_res_5486_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0(uint8_t v_pu_5487_, lean_object* v_f_5488_, lean_object* v_v_5489_, lean_object* v___y_5490_, lean_object* v___y_5491_, lean_object* v___y_5492_, lean_object* v___y_5493_){
_start:
{
lean_object* v___x_5495_; 
v___x_5495_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(v_f_5488_, v_v_5489_, v___y_5490_, v___y_5491_, v___y_5492_, v___y_5493_);
return v___x_5495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___boxed(lean_object* v_pu_5496_, lean_object* v_f_5497_, lean_object* v_v_5498_, lean_object* v___y_5499_, lean_object* v___y_5500_, lean_object* v___y_5501_, lean_object* v___y_5502_, lean_object* v___y_5503_){
_start:
{
uint8_t v_pu_boxed_5504_; lean_object* v_res_5505_; 
v_pu_boxed_5504_ = lean_unbox(v_pu_5496_);
v_res_5505_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0(v_pu_boxed_5504_, v_f_5497_, v_v_5498_, v___y_5499_, v___y_5500_, v___y_5501_, v___y_5502_);
lean_dec(v___y_5502_);
lean_dec_ref(v___y_5501_);
lean_dec(v___y_5500_);
lean_dec_ref(v___y_5499_);
return v_res_5505_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0(lean_object* v_decl_5506_, lean_object* v_code_5507_, lean_object* v___y_5508_, lean_object* v___y_5509_, lean_object* v___y_5510_, lean_object* v___y_5511_){
_start:
{
lean_object* v___x_5513_; lean_object* v___x_5514_; lean_object* v___x_5515_; lean_object* v___x_5516_; lean_object* v___x_5517_; lean_object* v___x_5518_; lean_object* v___x_5519_; lean_object* v___x_5520_; 
lean_inc_ref(v_code_5507_);
v___x_5513_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets(v_code_5507_);
v___x_5514_ = lean_box(0);
v___x_5515_ = lean_box(1);
v___x_5516_ = lean_unsigned_to_nat(0u);
v___x_5517_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5517_, 0, v___x_5513_);
lean_ctor_set(v___x_5517_, 1, v___x_5514_);
lean_ctor_set(v___x_5517_, 2, v___x_5515_);
lean_ctor_set(v___x_5517_, 3, v___x_5515_);
lean_ctor_set(v___x_5517_, 4, v___x_5515_);
lean_ctor_set(v___x_5517_, 5, v___x_5516_);
v___x_5518_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5519_ = lean_st_mk_ref(v___x_5518_);
v___x_5520_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(v_decl_5506_, v_code_5507_, v___x_5517_, v___x_5519_, v___y_5508_, v___y_5509_, v___y_5510_, v___y_5511_);
lean_dec_ref_known(v___x_5517_, 6);
if (lean_ptr_tag(v___x_5520_) == 0)
{
lean_object* v_a_5521_; lean_object* v___x_5523_; uint8_t v_isShared_5524_; uint8_t v_isSharedCheck_5529_; 
v_a_5521_ = lean_ctor_get(v___x_5520_, 0);
v_isSharedCheck_5529_ = !lean_is_exclusive(v___x_5520_);
if (v_isSharedCheck_5529_ == 0)
{
v___x_5523_ = v___x_5520_;
v_isShared_5524_ = v_isSharedCheck_5529_;
goto v_resetjp_5522_;
}
else
{
lean_inc(v_a_5521_);
lean_dec(v___x_5520_);
v___x_5523_ = lean_box(0);
v_isShared_5524_ = v_isSharedCheck_5529_;
goto v_resetjp_5522_;
}
v_resetjp_5522_:
{
lean_object* v___x_5525_; lean_object* v___x_5527_; 
v___x_5525_ = lean_st_ref_get(v___x_5519_);
lean_dec(v___x_5519_);
lean_dec(v___x_5525_);
if (v_isShared_5524_ == 0)
{
v___x_5527_ = v___x_5523_;
goto v_reusejp_5526_;
}
else
{
lean_object* v_reuseFailAlloc_5528_; 
v_reuseFailAlloc_5528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5528_, 0, v_a_5521_);
v___x_5527_ = v_reuseFailAlloc_5528_;
goto v_reusejp_5526_;
}
v_reusejp_5526_:
{
return v___x_5527_;
}
}
}
else
{
lean_dec(v___x_5519_);
return v___x_5520_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0___boxed(lean_object* v_decl_5530_, lean_object* v_code_5531_, lean_object* v___y_5532_, lean_object* v___y_5533_, lean_object* v___y_5534_, lean_object* v___y_5535_, lean_object* v___y_5536_){
_start:
{
lean_object* v_res_5537_; 
v_res_5537_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0(v_decl_5530_, v_code_5531_, v___y_5532_, v___y_5533_, v___y_5534_, v___y_5535_);
lean_dec(v___y_5535_);
lean_dec_ref(v___y_5534_);
lean_dec(v___y_5533_);
lean_dec_ref(v___y_5532_);
lean_dec_ref(v_decl_5530_);
return v_res_5537_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(lean_object* v_decl_5538_, lean_object* v_a_5539_, lean_object* v_a_5540_, lean_object* v_a_5541_, lean_object* v_a_5542_){
_start:
{
lean_object* v_toSignature_5544_; lean_object* v_value_5545_; uint8_t v_recursive_5546_; lean_object* v_inlineAttr_x3f_5547_; lean_object* v___f_5548_; lean_object* v___x_5549_; 
v_toSignature_5544_ = lean_ctor_get(v_decl_5538_, 0);
lean_inc_ref(v_toSignature_5544_);
v_value_5545_ = lean_ctor_get(v_decl_5538_, 1);
lean_inc_ref(v_value_5545_);
v_recursive_5546_ = lean_ctor_get_uint8(v_decl_5538_, sizeof(void*)*3);
v_inlineAttr_x3f_5547_ = lean_ctor_get(v_decl_5538_, 2);
lean_inc(v_inlineAttr_x3f_5547_);
v___f_5548_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0___boxed), 7, 1);
lean_closure_set(v___f_5548_, 0, v_decl_5538_);
v___x_5549_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(v___f_5548_, v_value_5545_, v_a_5539_, v_a_5540_, v_a_5541_, v_a_5542_);
if (lean_ptr_tag(v___x_5549_) == 0)
{
lean_object* v_a_5550_; lean_object* v___x_5552_; uint8_t v_isShared_5553_; uint8_t v_isSharedCheck_5558_; 
v_a_5550_ = lean_ctor_get(v___x_5549_, 0);
v_isSharedCheck_5558_ = !lean_is_exclusive(v___x_5549_);
if (v_isSharedCheck_5558_ == 0)
{
v___x_5552_ = v___x_5549_;
v_isShared_5553_ = v_isSharedCheck_5558_;
goto v_resetjp_5551_;
}
else
{
lean_inc(v_a_5550_);
lean_dec(v___x_5549_);
v___x_5552_ = lean_box(0);
v_isShared_5553_ = v_isSharedCheck_5558_;
goto v_resetjp_5551_;
}
v_resetjp_5551_:
{
lean_object* v___x_5554_; lean_object* v___x_5556_; 
v___x_5554_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_5554_, 0, v_toSignature_5544_);
lean_ctor_set(v___x_5554_, 1, v_a_5550_);
lean_ctor_set(v___x_5554_, 2, v_inlineAttr_x3f_5547_);
lean_ctor_set_uint8(v___x_5554_, sizeof(void*)*3, v_recursive_5546_);
if (v_isShared_5553_ == 0)
{
lean_ctor_set(v___x_5552_, 0, v___x_5554_);
v___x_5556_ = v___x_5552_;
goto v_reusejp_5555_;
}
else
{
lean_object* v_reuseFailAlloc_5557_; 
v_reuseFailAlloc_5557_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5557_, 0, v___x_5554_);
v___x_5556_ = v_reuseFailAlloc_5557_;
goto v_reusejp_5555_;
}
v_reusejp_5555_:
{
return v___x_5556_;
}
}
}
else
{
lean_object* v_a_5559_; lean_object* v___x_5561_; uint8_t v_isShared_5562_; uint8_t v_isSharedCheck_5566_; 
lean_dec(v_inlineAttr_x3f_5547_);
lean_dec_ref(v_toSignature_5544_);
v_a_5559_ = lean_ctor_get(v___x_5549_, 0);
v_isSharedCheck_5566_ = !lean_is_exclusive(v___x_5549_);
if (v_isSharedCheck_5566_ == 0)
{
v___x_5561_ = v___x_5549_;
v_isShared_5562_ = v_isSharedCheck_5566_;
goto v_resetjp_5560_;
}
else
{
lean_inc(v_a_5559_);
lean_dec(v___x_5549_);
v___x_5561_ = lean_box(0);
v_isShared_5562_ = v_isSharedCheck_5566_;
goto v_resetjp_5560_;
}
v_resetjp_5560_:
{
lean_object* v___x_5564_; 
if (v_isShared_5562_ == 0)
{
v___x_5564_ = v___x_5561_;
goto v_reusejp_5563_;
}
else
{
lean_object* v_reuseFailAlloc_5565_; 
v_reuseFailAlloc_5565_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5565_, 0, v_a_5559_);
v___x_5564_ = v_reuseFailAlloc_5565_;
goto v_reusejp_5563_;
}
v_reusejp_5563_:
{
return v___x_5564_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___boxed(lean_object* v_decl_5567_, lean_object* v_a_5568_, lean_object* v_a_5569_, lean_object* v_a_5570_, lean_object* v_a_5571_, lean_object* v_a_5572_){
_start:
{
lean_object* v_res_5573_; 
v_res_5573_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(v_decl_5567_, v_a_5568_, v_a_5569_, v_a_5570_, v_a_5571_);
lean_dec(v_a_5571_);
lean_dec_ref(v_a_5570_);
lean_dec(v_a_5569_);
lean_dec_ref(v_a_5568_);
return v_res_5573_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(size_t v_sz_5574_, size_t v_i_5575_, lean_object* v_bs_5576_, lean_object* v___y_5577_, lean_object* v___y_5578_, lean_object* v___y_5579_, lean_object* v___y_5580_){
_start:
{
uint8_t v___x_5582_; 
v___x_5582_ = lean_usize_dec_lt(v_i_5575_, v_sz_5574_);
if (v___x_5582_ == 0)
{
lean_object* v___x_5583_; 
v___x_5583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5583_, 0, v_bs_5576_);
return v___x_5583_;
}
else
{
lean_object* v_v_5584_; lean_object* v___x_5585_; lean_object* v_bs_x27_5586_; lean_object* v___x_5587_; 
v_v_5584_ = lean_array_uget(v_bs_5576_, v_i_5575_);
v___x_5585_ = lean_unsigned_to_nat(0u);
v_bs_x27_5586_ = lean_array_uset(v_bs_5576_, v_i_5575_, v___x_5585_);
v___x_5587_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(v_v_5584_, v___y_5577_, v___y_5578_, v___y_5579_, v___y_5580_);
if (lean_ptr_tag(v___x_5587_) == 0)
{
lean_object* v_a_5588_; size_t v___x_5589_; size_t v___x_5590_; lean_object* v___x_5591_; 
v_a_5588_ = lean_ctor_get(v___x_5587_, 0);
lean_inc(v_a_5588_);
lean_dec_ref_known(v___x_5587_, 1);
v___x_5589_ = ((size_t)1ULL);
v___x_5590_ = lean_usize_add(v_i_5575_, v___x_5589_);
v___x_5591_ = lean_array_uset(v_bs_x27_5586_, v_i_5575_, v_a_5588_);
v_i_5575_ = v___x_5590_;
v_bs_5576_ = v___x_5591_;
goto _start;
}
else
{
lean_object* v_a_5593_; lean_object* v___x_5595_; uint8_t v_isShared_5596_; uint8_t v_isSharedCheck_5600_; 
lean_dec_ref(v_bs_x27_5586_);
v_a_5593_ = lean_ctor_get(v___x_5587_, 0);
v_isSharedCheck_5600_ = !lean_is_exclusive(v___x_5587_);
if (v_isSharedCheck_5600_ == 0)
{
v___x_5595_ = v___x_5587_;
v_isShared_5596_ = v_isSharedCheck_5600_;
goto v_resetjp_5594_;
}
else
{
lean_inc(v_a_5593_);
lean_dec(v___x_5587_);
v___x_5595_ = lean_box(0);
v_isShared_5596_ = v_isSharedCheck_5600_;
goto v_resetjp_5594_;
}
v_resetjp_5594_:
{
lean_object* v___x_5598_; 
if (v_isShared_5596_ == 0)
{
v___x_5598_ = v___x_5595_;
goto v_reusejp_5597_;
}
else
{
lean_object* v_reuseFailAlloc_5599_; 
v_reuseFailAlloc_5599_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5599_, 0, v_a_5593_);
v___x_5598_ = v_reuseFailAlloc_5599_;
goto v_reusejp_5597_;
}
v_reusejp_5597_:
{
return v___x_5598_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0___boxed(lean_object* v_sz_5601_, lean_object* v_i_5602_, lean_object* v_bs_5603_, lean_object* v___y_5604_, lean_object* v___y_5605_, lean_object* v___y_5606_, lean_object* v___y_5607_, lean_object* v___y_5608_){
_start:
{
size_t v_sz_boxed_5609_; size_t v_i_boxed_5610_; lean_object* v_res_5611_; 
v_sz_boxed_5609_ = lean_unbox_usize(v_sz_5601_);
lean_dec(v_sz_5601_);
v_i_boxed_5610_ = lean_unbox_usize(v_i_5602_);
lean_dec(v_i_5602_);
v_res_5611_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(v_sz_boxed_5609_, v_i_boxed_5610_, v_bs_5603_, v___y_5604_, v___y_5605_, v___y_5606_, v___y_5607_);
lean_dec(v___y_5607_);
lean_dec_ref(v___y_5606_);
lean_dec(v___y_5605_);
lean_dec_ref(v___y_5604_);
return v_res_5611_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runExplicitRc(lean_object* v_decls_5612_, lean_object* v_a_5613_, lean_object* v_a_5614_, lean_object* v_a_5615_, lean_object* v_a_5616_){
_start:
{
size_t v_sz_5618_; size_t v___x_5619_; lean_object* v___x_5620_; 
v_sz_5618_ = lean_array_size(v_decls_5612_);
v___x_5619_ = ((size_t)0ULL);
v___x_5620_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(v_sz_5618_, v___x_5619_, v_decls_5612_, v_a_5613_, v_a_5614_, v_a_5615_, v_a_5616_);
return v___x_5620_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runExplicitRc___boxed(lean_object* v_decls_5621_, lean_object* v_a_5622_, lean_object* v_a_5623_, lean_object* v_a_5624_, lean_object* v_a_5625_, lean_object* v_a_5626_){
_start:
{
lean_object* v_res_5627_; 
v_res_5627_ = l_Lean_Compiler_LCNF_runExplicitRc(v_decls_5621_, v_a_5622_, v_a_5623_, v_a_5624_, v_a_5625_);
lean_dec(v_a_5625_);
lean_dec_ref(v_a_5624_);
lean_dec(v_a_5623_);
lean_dec_ref(v_a_5622_);
return v_res_5627_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_explicitRc___closed__3(void){
_start:
{
lean_object* v___x_5632_; lean_object* v___x_5633_; uint8_t v___x_5634_; lean_object* v___x_5635_; lean_object* v___x_5636_; 
v___x_5632_ = lean_unsigned_to_nat(0u);
v___x_5633_ = ((lean_object*)(l_Lean_Compiler_LCNF_explicitRc___closed__2));
v___x_5634_ = 2;
v___x_5635_ = ((lean_object*)(l_Lean_Compiler_LCNF_explicitRc___closed__1));
v___x_5636_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_5635_, v___x_5634_, v___x_5633_, v___x_5632_);
return v___x_5636_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_explicitRc(void){
_start:
{
lean_object* v___x_5637_; 
v___x_5637_ = lean_obj_once(&l_Lean_Compiler_LCNF_explicitRc___closed__3, &l_Lean_Compiler_LCNF_explicitRc___closed__3_once, _init_l_Lean_Compiler_LCNF_explicitRc___closed__3);
return v___x_5637_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5693_; lean_object* v___x_5694_; lean_object* v___x_5695_; 
v___x_5693_ = lean_unsigned_to_nat(3791338971u);
v___x_5694_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5695_ = l_Lean_Name_num___override(v___x_5694_, v___x_5693_);
return v___x_5695_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5697_; lean_object* v___x_5698_; lean_object* v___x_5699_; 
v___x_5697_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5698_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5699_ = l_Lean_Name_str___override(v___x_5698_, v___x_5697_);
return v___x_5699_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5701_; lean_object* v___x_5702_; lean_object* v___x_5703_; 
v___x_5701_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5702_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5703_ = l_Lean_Name_str___override(v___x_5702_, v___x_5701_);
return v___x_5703_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5704_; lean_object* v___x_5705_; lean_object* v___x_5706_; 
v___x_5704_ = lean_unsigned_to_nat(2u);
v___x_5705_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5706_ = l_Lean_Name_num___override(v___x_5705_, v___x_5704_);
return v___x_5706_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5708_; uint8_t v___x_5709_; lean_object* v___x_5710_; lean_object* v___x_5711_; 
v___x_5708_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5709_ = 1;
v___x_5710_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5711_ = l_Lean_registerTraceClass(v___x_5708_, v___x_5709_, v___x_5710_);
return v___x_5711_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2____boxed(lean_object* v_a_5712_){
_start:
{
lean_object* v_res_5713_; 
v_res_5713_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_();
return v_res_5713_;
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
res = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_();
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
