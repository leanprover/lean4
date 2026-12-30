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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg(lean_object* v_fvarId_366_, lean_object* v_a_367_){
_start:
{
lean_object* v_varMap_369_; lean_object* v___f_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; 
v_varMap_369_ = lean_ctor_get(v_a_367_, 3);
v___f_370_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_371_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_varMap_369_);
v___x_372_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_370_, v___x_371_, v_varMap_369_, v_fvarId_366_);
v___x_373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_373_, 0, v___x_372_);
return v___x_373_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___boxed(lean_object* v_fvarId_374_, lean_object* v_a_375_, lean_object* v_a_376_){
_start:
{
lean_object* v_res_377_; 
v_res_377_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg(v_fvarId_374_, v_a_375_);
lean_dec_ref(v_a_375_);
return v_res_377_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo(lean_object* v_fvarId_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_){
_start:
{
lean_object* v_varMap_386_; lean_object* v___f_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; 
v_varMap_386_ = lean_ctor_get(v_a_379_, 3);
v___f_387_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_388_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_varMap_386_);
v___x_389_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_387_, v___x_388_, v_varMap_386_, v_fvarId_378_);
v___x_390_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_390_, 0, v___x_389_);
return v___x_390_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___boxed(lean_object* v_fvarId_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_){
_start:
{
lean_object* v_res_399_; 
v_res_399_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo(v_fvarId_391_, v_a_392_, v_a_393_, v_a_394_, v_a_395_, v_a_396_, v_a_397_);
lean_dec(v_a_397_);
lean_dec_ref(v_a_396_);
lean_dec(v_a_395_);
lean_dec_ref(v_a_394_);
lean_dec(v_a_393_);
lean_dec_ref(v_a_392_);
return v_res_399_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg(lean_object* v_fvarId_400_, lean_object* v_a_401_){
_start:
{
lean_object* v_jpLiveVarMap_403_; lean_object* v___f_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v_jpLiveVarMap_403_ = lean_ctor_get(v_a_401_, 4);
v___f_404_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_405_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
lean_inc(v_jpLiveVarMap_403_);
v___x_406_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_404_, v___x_405_, v_jpLiveVarMap_403_, v_fvarId_400_);
v___x_407_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_407_, 0, v___x_406_);
return v___x_407_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg___boxed(lean_object* v_fvarId_408_, lean_object* v_a_409_, lean_object* v_a_410_){
_start:
{
lean_object* v_res_411_; 
v_res_411_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg(v_fvarId_408_, v_a_409_);
lean_dec_ref(v_a_409_);
return v_res_411_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars(lean_object* v_fvarId_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_){
_start:
{
lean_object* v_jpLiveVarMap_420_; lean_object* v___f_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; 
v_jpLiveVarMap_420_ = lean_ctor_get(v_a_413_, 4);
v___f_421_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_422_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
lean_inc(v_jpLiveVarMap_420_);
v___x_423_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_421_, v___x_422_, v_jpLiveVarMap_420_, v_fvarId_412_);
v___x_424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_424_, 0, v___x_423_);
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___boxed(lean_object* v_fvarId_425_, lean_object* v_a_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_){
_start:
{
lean_object* v_res_433_; 
v_res_433_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars(v_fvarId_425_, v_a_426_, v_a_427_, v_a_428_, v_a_429_, v_a_430_, v_a_431_);
lean_dec(v_a_431_);
lean_dec_ref(v_a_430_);
lean_dec(v_a_429_);
lean_dec_ref(v_a_428_);
lean_dec(v_a_427_);
lean_dec_ref(v_a_426_);
return v_res_433_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg(lean_object* v_fvarId_434_, lean_object* v_a_435_){
_start:
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v_vars_440_; uint8_t v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; 
v___x_437_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_438_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_439_ = lean_st_ref_get(v_a_435_);
v_vars_440_ = lean_ctor_get(v___x_439_, 0);
lean_inc_ref(v_vars_440_);
lean_dec(v___x_439_);
v___x_441_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_437_, v___x_438_, v_vars_440_, v_fvarId_434_);
lean_dec_ref(v_vars_440_);
v___x_442_ = lean_box(v___x_441_);
v___x_443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_443_, 0, v___x_442_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg___boxed(lean_object* v_fvarId_444_, lean_object* v_a_445_, lean_object* v_a_446_){
_start:
{
lean_object* v_res_447_; 
v_res_447_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg(v_fvarId_444_, v_a_445_);
lean_dec(v_a_445_);
return v_res_447_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive(lean_object* v_fvarId_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_){
_start:
{
lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v_vars_459_; uint8_t v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_456_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_457_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_458_ = lean_st_ref_get(v_a_450_);
v_vars_459_ = lean_ctor_get(v___x_458_, 0);
lean_inc_ref(v_vars_459_);
lean_dec(v___x_458_);
v___x_460_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_456_, v___x_457_, v_vars_459_, v_fvarId_448_);
lean_dec_ref(v_vars_459_);
v___x_461_ = lean_box(v___x_460_);
v___x_462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_462_, 0, v___x_461_);
return v___x_462_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___boxed(lean_object* v_fvarId_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_){
_start:
{
lean_object* v_res_471_; 
v_res_471_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive(v_fvarId_463_, v_a_464_, v_a_465_, v_a_466_, v_a_467_, v_a_468_, v_a_469_);
lean_dec(v_a_469_);
lean_dec_ref(v_a_468_);
lean_dec(v_a_467_);
lean_dec_ref(v_a_466_);
lean_dec(v_a_465_);
lean_dec_ref(v_a_464_);
return v_res_471_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg(lean_object* v_fvarId_472_, lean_object* v_a_473_){
_start:
{
lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v_borrows_478_; uint8_t v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; 
v___x_475_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_476_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_477_ = lean_st_ref_get(v_a_473_);
v_borrows_478_ = lean_ctor_get(v___x_477_, 1);
lean_inc_ref(v_borrows_478_);
lean_dec(v___x_477_);
v___x_479_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_475_, v___x_476_, v_borrows_478_, v_fvarId_472_);
lean_dec_ref(v_borrows_478_);
v___x_480_ = lean_box(v___x_479_);
v___x_481_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_481_, 0, v___x_480_);
return v___x_481_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg___boxed(lean_object* v_fvarId_482_, lean_object* v_a_483_, lean_object* v_a_484_){
_start:
{
lean_object* v_res_485_; 
v_res_485_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg(v_fvarId_482_, v_a_483_);
lean_dec(v_a_483_);
return v_res_485_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed(lean_object* v_fvarId_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_){
_start:
{
lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v_borrows_497_; uint8_t v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; 
v___x_494_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_495_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_496_ = lean_st_ref_get(v_a_488_);
v_borrows_497_ = lean_ctor_get(v___x_496_, 1);
lean_inc_ref(v_borrows_497_);
lean_dec(v___x_496_);
v___x_498_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_494_, v___x_495_, v_borrows_497_, v_fvarId_486_);
lean_dec_ref(v_borrows_497_);
v___x_499_ = lean_box(v___x_498_);
v___x_500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_500_, 0, v___x_499_);
return v___x_500_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___boxed(lean_object* v_fvarId_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_){
_start:
{
lean_object* v_res_509_; 
v_res_509_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed(v_fvarId_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_);
lean_dec(v_a_507_);
lean_dec_ref(v_a_506_);
lean_dec(v_a_505_);
lean_dec_ref(v_a_504_);
lean_dec(v_a_503_);
lean_dec_ref(v_a_502_);
return v_res_509_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg(lean_object* v_f_510_, lean_object* v_a_511_){
_start:
{
lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_513_ = lean_st_ref_take(v_a_511_);
v___x_514_ = lean_box(0);
v___x_515_ = lean_apply_1(v_f_510_, v___x_513_);
v___x_516_ = lean_st_ref_put(v_a_511_, v___x_515_);
v___x_517_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_517_, 0, v___x_514_);
return v___x_517_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg___boxed(lean_object* v_f_518_, lean_object* v_a_519_, lean_object* v_a_520_){
_start:
{
lean_object* v_res_521_; 
v_res_521_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg(v_f_518_, v_a_519_);
lean_dec(v_a_519_);
return v_res_521_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive(lean_object* v_f_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_){
_start:
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; 
v___x_530_ = lean_st_ref_take(v_a_524_);
v___x_531_ = lean_box(0);
v___x_532_ = lean_apply_1(v_f_522_, v___x_530_);
v___x_533_ = lean_st_ref_put(v_a_524_, v___x_532_);
v___x_534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_534_, 0, v___x_531_);
return v___x_534_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___boxed(lean_object* v_f_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_){
_start:
{
lean_object* v_res_543_; 
v_res_543_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive(v_f_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_);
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
lean_object* v_size_600_; lean_object* v_k_601_; lean_object* v_v_602_; lean_object* v_l_603_; lean_object* v_r_604_; lean_object* v___x_606_; uint8_t v_isShared_607_; uint8_t v_isSharedCheck_884_; 
v_size_600_ = lean_ctor_get(v_t_599_, 0);
v_k_601_ = lean_ctor_get(v_t_599_, 1);
v_v_602_ = lean_ctor_get(v_t_599_, 2);
v_l_603_ = lean_ctor_get(v_t_599_, 3);
v_r_604_ = lean_ctor_get(v_t_599_, 4);
v_isSharedCheck_884_ = !lean_is_exclusive(v_t_599_);
if (v_isSharedCheck_884_ == 0)
{
v___x_606_ = v_t_599_;
v_isShared_607_ = v_isSharedCheck_884_;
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
v_isShared_607_ = v_isSharedCheck_884_;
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
lean_object* v___x_626_; uint8_t v_isShared_627_; uint8_t v_isSharedCheck_690_; 
lean_inc(v_l_615_);
lean_inc(v_v_614_);
lean_inc(v_k_613_);
lean_inc(v_size_612_);
v_isSharedCheck_690_ = !lean_is_exclusive(v_impl_609_);
if (v_isSharedCheck_690_ == 0)
{
lean_object* v_unused_691_; lean_object* v_unused_692_; lean_object* v_unused_693_; lean_object* v_unused_694_; lean_object* v_unused_695_; 
v_unused_691_ = lean_ctor_get(v_impl_609_, 4);
lean_dec(v_unused_691_);
v_unused_692_ = lean_ctor_get(v_impl_609_, 3);
lean_dec(v_unused_692_);
v_unused_693_ = lean_ctor_get(v_impl_609_, 2);
lean_dec(v_unused_693_);
v_unused_694_ = lean_ctor_get(v_impl_609_, 1);
lean_dec(v_unused_694_);
v_unused_695_ = lean_ctor_get(v_impl_609_, 0);
lean_dec(v_unused_695_);
v___x_626_ = v_impl_609_;
v_isShared_627_ = v_isSharedCheck_690_;
goto v_resetjp_625_;
}
else
{
lean_dec(v_impl_609_);
v___x_626_ = lean_box(0);
v_isShared_627_ = v_isSharedCheck_690_;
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
lean_del_object(v___x_606_);
v___x_671_ = lean_nat_add(v___x_610_, v_size_612_);
lean_dec(v_size_612_);
v___x_672_ = lean_nat_add(v___x_671_, v_size_611_);
lean_dec(v___x_671_);
v___x_673_ = lean_nat_add(v___x_610_, v_size_611_);
v___x_674_ = lean_nat_add(v___x_673_, v_size_629_);
lean_dec(v___x_673_);
lean_inc_ref(v_r_604_);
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
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v___x_674_);
lean_ctor_set(v_reuseFailAlloc_689_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_689_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_689_, 3, v_r_616_);
lean_ctor_set(v_reuseFailAlloc_689_, 4, v_r_604_);
v___x_676_ = v_reuseFailAlloc_689_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
lean_object* v___x_678_; uint8_t v_isShared_679_; uint8_t v_isSharedCheck_683_; 
v_isSharedCheck_683_ = !lean_is_exclusive(v_r_604_);
if (v_isSharedCheck_683_ == 0)
{
lean_object* v_unused_684_; lean_object* v_unused_685_; lean_object* v_unused_686_; lean_object* v_unused_687_; lean_object* v_unused_688_; 
v_unused_684_ = lean_ctor_get(v_r_604_, 4);
lean_dec(v_unused_684_);
v_unused_685_ = lean_ctor_get(v_r_604_, 3);
lean_dec(v_unused_685_);
v_unused_686_ = lean_ctor_get(v_r_604_, 2);
lean_dec(v_unused_686_);
v_unused_687_ = lean_ctor_get(v_r_604_, 1);
lean_dec(v_unused_687_);
v_unused_688_ = lean_ctor_get(v_r_604_, 0);
lean_dec(v_unused_688_);
v___x_678_ = v_r_604_;
v_isShared_679_ = v_isSharedCheck_683_;
goto v_resetjp_677_;
}
else
{
lean_dec(v_r_604_);
v___x_678_ = lean_box(0);
v_isShared_679_ = v_isSharedCheck_683_;
goto v_resetjp_677_;
}
v_resetjp_677_:
{
lean_object* v___x_681_; 
if (v_isShared_679_ == 0)
{
lean_ctor_set(v___x_678_, 4, v___x_676_);
lean_ctor_set(v___x_678_, 3, v_l_615_);
lean_ctor_set(v___x_678_, 2, v_v_614_);
lean_ctor_set(v___x_678_, 1, v_k_613_);
lean_ctor_set(v___x_678_, 0, v___x_672_);
v___x_681_ = v___x_678_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_682_; 
v_reuseFailAlloc_682_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_682_, 0, v___x_672_);
lean_ctor_set(v_reuseFailAlloc_682_, 1, v_k_613_);
lean_ctor_set(v_reuseFailAlloc_682_, 2, v_v_614_);
lean_ctor_set(v_reuseFailAlloc_682_, 3, v_l_615_);
lean_ctor_set(v_reuseFailAlloc_682_, 4, v___x_676_);
v___x_681_ = v_reuseFailAlloc_682_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
return v___x_681_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_696_; 
v_l_696_ = lean_ctor_get(v_impl_609_, 3);
if (!lean_is_scalar(v_l_696_))
{
lean_object* v_r_697_; lean_object* v_k_698_; lean_object* v_v_699_; lean_object* v___x_701_; uint8_t v_isShared_702_; uint8_t v_isSharedCheck_710_; 
lean_inc_ref(v_l_696_);
v_r_697_ = lean_ctor_get(v_impl_609_, 4);
v_k_698_ = lean_ctor_get(v_impl_609_, 1);
v_v_699_ = lean_ctor_get(v_impl_609_, 2);
v_isSharedCheck_710_ = !lean_is_exclusive(v_impl_609_);
if (v_isSharedCheck_710_ == 0)
{
lean_object* v_unused_711_; lean_object* v_unused_712_; 
v_unused_711_ = lean_ctor_get(v_impl_609_, 3);
lean_dec(v_unused_711_);
v_unused_712_ = lean_ctor_get(v_impl_609_, 0);
lean_dec(v_unused_712_);
v___x_701_ = v_impl_609_;
v_isShared_702_ = v_isSharedCheck_710_;
goto v_resetjp_700_;
}
else
{
lean_inc(v_r_697_);
lean_inc(v_v_699_);
lean_inc(v_k_698_);
lean_dec(v_impl_609_);
v___x_701_ = lean_box(0);
v_isShared_702_ = v_isSharedCheck_710_;
goto v_resetjp_700_;
}
v_resetjp_700_:
{
lean_object* v___x_703_; lean_object* v___x_705_; 
v___x_703_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_697_);
if (v_isShared_702_ == 0)
{
lean_ctor_set(v___x_701_, 3, v_r_697_);
lean_ctor_set(v___x_701_, 2, v_v_602_);
lean_ctor_set(v___x_701_, 1, v_k_601_);
lean_ctor_set(v___x_701_, 0, v___x_610_);
v___x_705_ = v___x_701_;
goto v_reusejp_704_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v___x_610_);
lean_ctor_set(v_reuseFailAlloc_709_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_709_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_709_, 3, v_r_697_);
lean_ctor_set(v_reuseFailAlloc_709_, 4, v_r_697_);
v___x_705_ = v_reuseFailAlloc_709_;
goto v_reusejp_704_;
}
v_reusejp_704_:
{
lean_object* v___x_707_; 
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v___x_705_);
lean_ctor_set(v___x_606_, 3, v_l_696_);
lean_ctor_set(v___x_606_, 2, v_v_699_);
lean_ctor_set(v___x_606_, 1, v_k_698_);
lean_ctor_set(v___x_606_, 0, v___x_703_);
v___x_707_ = v___x_606_;
goto v_reusejp_706_;
}
else
{
lean_object* v_reuseFailAlloc_708_; 
v_reuseFailAlloc_708_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_708_, 0, v___x_703_);
lean_ctor_set(v_reuseFailAlloc_708_, 1, v_k_698_);
lean_ctor_set(v_reuseFailAlloc_708_, 2, v_v_699_);
lean_ctor_set(v_reuseFailAlloc_708_, 3, v_l_696_);
lean_ctor_set(v_reuseFailAlloc_708_, 4, v___x_705_);
v___x_707_ = v_reuseFailAlloc_708_;
goto v_reusejp_706_;
}
v_reusejp_706_:
{
return v___x_707_;
}
}
}
}
else
{
lean_object* v_r_713_; 
v_r_713_ = lean_ctor_get(v_impl_609_, 4);
lean_inc(v_r_713_);
if (!lean_is_scalar(v_r_713_))
{
lean_object* v_k_714_; lean_object* v_v_715_; lean_object* v___x_717_; uint8_t v_isShared_718_; uint8_t v_isSharedCheck_738_; 
lean_inc(v_l_696_);
v_k_714_ = lean_ctor_get(v_impl_609_, 1);
v_v_715_ = lean_ctor_get(v_impl_609_, 2);
v_isSharedCheck_738_ = !lean_is_exclusive(v_impl_609_);
if (v_isSharedCheck_738_ == 0)
{
lean_object* v_unused_739_; lean_object* v_unused_740_; lean_object* v_unused_741_; 
v_unused_739_ = lean_ctor_get(v_impl_609_, 4);
lean_dec(v_unused_739_);
v_unused_740_ = lean_ctor_get(v_impl_609_, 3);
lean_dec(v_unused_740_);
v_unused_741_ = lean_ctor_get(v_impl_609_, 0);
lean_dec(v_unused_741_);
v___x_717_ = v_impl_609_;
v_isShared_718_ = v_isSharedCheck_738_;
goto v_resetjp_716_;
}
else
{
lean_inc(v_v_715_);
lean_inc(v_k_714_);
lean_dec(v_impl_609_);
v___x_717_ = lean_box(0);
v_isShared_718_ = v_isSharedCheck_738_;
goto v_resetjp_716_;
}
v_resetjp_716_:
{
lean_object* v_k_719_; lean_object* v_v_720_; lean_object* v___x_722_; uint8_t v_isShared_723_; uint8_t v_isSharedCheck_734_; 
v_k_719_ = lean_ctor_get(v_r_713_, 1);
v_v_720_ = lean_ctor_get(v_r_713_, 2);
v_isSharedCheck_734_ = !lean_is_exclusive(v_r_713_);
if (v_isSharedCheck_734_ == 0)
{
lean_object* v_unused_735_; lean_object* v_unused_736_; lean_object* v_unused_737_; 
v_unused_735_ = lean_ctor_get(v_r_713_, 4);
lean_dec(v_unused_735_);
v_unused_736_ = lean_ctor_get(v_r_713_, 3);
lean_dec(v_unused_736_);
v_unused_737_ = lean_ctor_get(v_r_713_, 0);
lean_dec(v_unused_737_);
v___x_722_ = v_r_713_;
v_isShared_723_ = v_isSharedCheck_734_;
goto v_resetjp_721_;
}
else
{
lean_inc(v_v_720_);
lean_inc(v_k_719_);
lean_dec(v_r_713_);
v___x_722_ = lean_box(0);
v_isShared_723_ = v_isSharedCheck_734_;
goto v_resetjp_721_;
}
v_resetjp_721_:
{
lean_object* v___x_724_; lean_object* v___x_726_; 
v___x_724_ = lean_unsigned_to_nat(3u);
if (v_isShared_723_ == 0)
{
lean_ctor_set(v___x_722_, 4, v_l_696_);
lean_ctor_set(v___x_722_, 3, v_l_696_);
lean_ctor_set(v___x_722_, 2, v_v_715_);
lean_ctor_set(v___x_722_, 1, v_k_714_);
lean_ctor_set(v___x_722_, 0, v___x_610_);
v___x_726_ = v___x_722_;
goto v_reusejp_725_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v___x_610_);
lean_ctor_set(v_reuseFailAlloc_733_, 1, v_k_714_);
lean_ctor_set(v_reuseFailAlloc_733_, 2, v_v_715_);
lean_ctor_set(v_reuseFailAlloc_733_, 3, v_l_696_);
lean_ctor_set(v_reuseFailAlloc_733_, 4, v_l_696_);
v___x_726_ = v_reuseFailAlloc_733_;
goto v_reusejp_725_;
}
v_reusejp_725_:
{
lean_object* v___x_728_; 
if (v_isShared_718_ == 0)
{
lean_ctor_set(v___x_717_, 4, v_l_696_);
lean_ctor_set(v___x_717_, 2, v_v_602_);
lean_ctor_set(v___x_717_, 1, v_k_601_);
lean_ctor_set(v___x_717_, 0, v___x_610_);
v___x_728_ = v___x_717_;
goto v_reusejp_727_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v___x_610_);
lean_ctor_set(v_reuseFailAlloc_732_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_732_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_732_, 3, v_l_696_);
lean_ctor_set(v_reuseFailAlloc_732_, 4, v_l_696_);
v___x_728_ = v_reuseFailAlloc_732_;
goto v_reusejp_727_;
}
v_reusejp_727_:
{
lean_object* v___x_730_; 
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v___x_728_);
lean_ctor_set(v___x_606_, 3, v___x_726_);
lean_ctor_set(v___x_606_, 2, v_v_720_);
lean_ctor_set(v___x_606_, 1, v_k_719_);
lean_ctor_set(v___x_606_, 0, v___x_724_);
v___x_730_ = v___x_606_;
goto v_reusejp_729_;
}
else
{
lean_object* v_reuseFailAlloc_731_; 
v_reuseFailAlloc_731_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_731_, 0, v___x_724_);
lean_ctor_set(v_reuseFailAlloc_731_, 1, v_k_719_);
lean_ctor_set(v_reuseFailAlloc_731_, 2, v_v_720_);
lean_ctor_set(v_reuseFailAlloc_731_, 3, v___x_726_);
lean_ctor_set(v_reuseFailAlloc_731_, 4, v___x_728_);
v___x_730_ = v_reuseFailAlloc_731_;
goto v_reusejp_729_;
}
v_reusejp_729_:
{
return v___x_730_;
}
}
}
}
}
}
else
{
lean_object* v___x_742_; lean_object* v___x_744_; 
v___x_742_ = lean_unsigned_to_nat(2u);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v_r_713_);
lean_ctor_set(v___x_606_, 3, v_impl_609_);
lean_ctor_set(v___x_606_, 0, v___x_742_);
v___x_744_ = v___x_606_;
goto v_reusejp_743_;
}
else
{
lean_object* v_reuseFailAlloc_745_; 
v_reuseFailAlloc_745_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_745_, 0, v___x_742_);
lean_ctor_set(v_reuseFailAlloc_745_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_745_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_745_, 3, v_impl_609_);
lean_ctor_set(v_reuseFailAlloc_745_, 4, v_r_713_);
v___x_744_ = v_reuseFailAlloc_745_;
goto v_reusejp_743_;
}
v_reusejp_743_:
{
return v___x_744_;
}
}
}
}
}
case 1:
{
lean_object* v___x_747_; 
lean_dec(v_v_602_);
lean_dec(v_k_601_);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 2, v_v_598_);
lean_ctor_set(v___x_606_, 1, v_k_597_);
v___x_747_ = v___x_606_;
goto v_reusejp_746_;
}
else
{
lean_object* v_reuseFailAlloc_748_; 
v_reuseFailAlloc_748_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_748_, 0, v_size_600_);
lean_ctor_set(v_reuseFailAlloc_748_, 1, v_k_597_);
lean_ctor_set(v_reuseFailAlloc_748_, 2, v_v_598_);
lean_ctor_set(v_reuseFailAlloc_748_, 3, v_l_603_);
lean_ctor_set(v_reuseFailAlloc_748_, 4, v_r_604_);
v___x_747_ = v_reuseFailAlloc_748_;
goto v_reusejp_746_;
}
v_reusejp_746_:
{
return v___x_747_;
}
}
case 2:
{
lean_object* v_impl_749_; lean_object* v___x_750_; 
lean_dec(v_size_600_);
v_impl_749_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_k_597_, v_v_598_, v_r_604_);
v___x_750_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_603_))
{
lean_object* v_size_751_; lean_object* v_size_752_; lean_object* v_k_753_; lean_object* v_v_754_; lean_object* v_l_755_; lean_object* v_r_756_; lean_object* v___x_757_; lean_object* v___x_758_; uint8_t v___x_759_; 
v_size_751_ = lean_ctor_get(v_l_603_, 0);
v_size_752_ = lean_ctor_get(v_impl_749_, 0);
v_k_753_ = lean_ctor_get(v_impl_749_, 1);
v_v_754_ = lean_ctor_get(v_impl_749_, 2);
v_l_755_ = lean_ctor_get(v_impl_749_, 3);
lean_inc(v_l_755_);
v_r_756_ = lean_ctor_get(v_impl_749_, 4);
v___x_757_ = lean_unsigned_to_nat(3u);
v___x_758_ = lean_nat_mul(v___x_757_, v_size_751_);
v___x_759_ = lean_nat_dec_lt(v___x_758_, v_size_752_);
lean_dec(v___x_758_);
if (v___x_759_ == 0)
{
lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_763_; 
lean_dec(v_l_755_);
v___x_760_ = lean_nat_add(v___x_750_, v_size_751_);
v___x_761_ = lean_nat_add(v___x_760_, v_size_752_);
lean_dec(v___x_760_);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v_impl_749_);
lean_ctor_set(v___x_606_, 0, v___x_761_);
v___x_763_ = v___x_606_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v___x_761_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_764_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_764_, 3, v_l_603_);
lean_ctor_set(v_reuseFailAlloc_764_, 4, v_impl_749_);
v___x_763_ = v_reuseFailAlloc_764_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
return v___x_763_;
}
}
else
{
lean_object* v___x_766_; uint8_t v_isShared_767_; uint8_t v_isSharedCheck_828_; 
lean_inc(v_r_756_);
lean_inc(v_v_754_);
lean_inc(v_k_753_);
lean_inc(v_size_752_);
v_isSharedCheck_828_ = !lean_is_exclusive(v_impl_749_);
if (v_isSharedCheck_828_ == 0)
{
lean_object* v_unused_829_; lean_object* v_unused_830_; lean_object* v_unused_831_; lean_object* v_unused_832_; lean_object* v_unused_833_; 
v_unused_829_ = lean_ctor_get(v_impl_749_, 4);
lean_dec(v_unused_829_);
v_unused_830_ = lean_ctor_get(v_impl_749_, 3);
lean_dec(v_unused_830_);
v_unused_831_ = lean_ctor_get(v_impl_749_, 2);
lean_dec(v_unused_831_);
v_unused_832_ = lean_ctor_get(v_impl_749_, 1);
lean_dec(v_unused_832_);
v_unused_833_ = lean_ctor_get(v_impl_749_, 0);
lean_dec(v_unused_833_);
v___x_766_ = v_impl_749_;
v_isShared_767_ = v_isSharedCheck_828_;
goto v_resetjp_765_;
}
else
{
lean_dec(v_impl_749_);
v___x_766_ = lean_box(0);
v_isShared_767_ = v_isSharedCheck_828_;
goto v_resetjp_765_;
}
v_resetjp_765_:
{
lean_object* v_size_768_; lean_object* v_k_769_; lean_object* v_v_770_; lean_object* v_l_771_; lean_object* v_r_772_; lean_object* v_size_773_; lean_object* v___x_774_; lean_object* v___x_775_; uint8_t v___x_776_; 
v_size_768_ = lean_ctor_get(v_l_755_, 0);
v_k_769_ = lean_ctor_get(v_l_755_, 1);
v_v_770_ = lean_ctor_get(v_l_755_, 2);
v_l_771_ = lean_ctor_get(v_l_755_, 3);
v_r_772_ = lean_ctor_get(v_l_755_, 4);
v_size_773_ = lean_ctor_get(v_r_756_, 0);
v___x_774_ = lean_unsigned_to_nat(2u);
v___x_775_ = lean_nat_mul(v___x_774_, v_size_773_);
v___x_776_ = lean_nat_dec_lt(v_size_768_, v___x_775_);
lean_dec(v___x_775_);
if (v___x_776_ == 0)
{
lean_object* v___x_778_; uint8_t v_isShared_779_; uint8_t v_isSharedCheck_804_; 
lean_inc(v_r_772_);
lean_inc(v_l_771_);
lean_inc(v_v_770_);
lean_inc(v_k_769_);
v_isSharedCheck_804_ = !lean_is_exclusive(v_l_755_);
if (v_isSharedCheck_804_ == 0)
{
lean_object* v_unused_805_; lean_object* v_unused_806_; lean_object* v_unused_807_; lean_object* v_unused_808_; lean_object* v_unused_809_; 
v_unused_805_ = lean_ctor_get(v_l_755_, 4);
lean_dec(v_unused_805_);
v_unused_806_ = lean_ctor_get(v_l_755_, 3);
lean_dec(v_unused_806_);
v_unused_807_ = lean_ctor_get(v_l_755_, 2);
lean_dec(v_unused_807_);
v_unused_808_ = lean_ctor_get(v_l_755_, 1);
lean_dec(v_unused_808_);
v_unused_809_ = lean_ctor_get(v_l_755_, 0);
lean_dec(v_unused_809_);
v___x_778_ = v_l_755_;
v_isShared_779_ = v_isSharedCheck_804_;
goto v_resetjp_777_;
}
else
{
lean_dec(v_l_755_);
v___x_778_ = lean_box(0);
v_isShared_779_ = v_isSharedCheck_804_;
goto v_resetjp_777_;
}
v_resetjp_777_:
{
lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___y_783_; lean_object* v___y_784_; lean_object* v___y_785_; lean_object* v___y_794_; 
v___x_780_ = lean_nat_add(v___x_750_, v_size_751_);
v___x_781_ = lean_nat_add(v___x_780_, v_size_752_);
lean_dec(v_size_752_);
if (!lean_is_scalar(v_l_771_))
{
lean_object* v_size_802_; 
v_size_802_ = lean_ctor_get(v_l_771_, 0);
lean_inc(v_size_802_);
v___y_794_ = v_size_802_;
goto v___jp_793_;
}
else
{
lean_object* v___x_803_; 
v___x_803_ = lean_unsigned_to_nat(0u);
v___y_794_ = v___x_803_;
goto v___jp_793_;
}
v___jp_782_:
{
lean_object* v___x_786_; lean_object* v___x_788_; 
v___x_786_ = lean_nat_add(v___y_784_, v___y_785_);
lean_dec(v___y_785_);
lean_dec(v___y_784_);
if (v_isShared_779_ == 0)
{
lean_ctor_set(v___x_778_, 4, v_r_756_);
lean_ctor_set(v___x_778_, 3, v_r_772_);
lean_ctor_set(v___x_778_, 2, v_v_754_);
lean_ctor_set(v___x_778_, 1, v_k_753_);
lean_ctor_set(v___x_778_, 0, v___x_786_);
v___x_788_ = v___x_778_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_792_; 
v_reuseFailAlloc_792_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_792_, 0, v___x_786_);
lean_ctor_set(v_reuseFailAlloc_792_, 1, v_k_753_);
lean_ctor_set(v_reuseFailAlloc_792_, 2, v_v_754_);
lean_ctor_set(v_reuseFailAlloc_792_, 3, v_r_772_);
lean_ctor_set(v_reuseFailAlloc_792_, 4, v_r_756_);
v___x_788_ = v_reuseFailAlloc_792_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
lean_object* v___x_790_; 
if (v_isShared_767_ == 0)
{
lean_ctor_set(v___x_766_, 4, v___x_788_);
lean_ctor_set(v___x_766_, 3, v___y_783_);
lean_ctor_set(v___x_766_, 2, v_v_770_);
lean_ctor_set(v___x_766_, 1, v_k_769_);
lean_ctor_set(v___x_766_, 0, v___x_781_);
v___x_790_ = v___x_766_;
goto v_reusejp_789_;
}
else
{
lean_object* v_reuseFailAlloc_791_; 
v_reuseFailAlloc_791_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_791_, 0, v___x_781_);
lean_ctor_set(v_reuseFailAlloc_791_, 1, v_k_769_);
lean_ctor_set(v_reuseFailAlloc_791_, 2, v_v_770_);
lean_ctor_set(v_reuseFailAlloc_791_, 3, v___y_783_);
lean_ctor_set(v_reuseFailAlloc_791_, 4, v___x_788_);
v___x_790_ = v_reuseFailAlloc_791_;
goto v_reusejp_789_;
}
v_reusejp_789_:
{
return v___x_790_;
}
}
}
v___jp_793_:
{
lean_object* v___x_795_; lean_object* v___x_797_; 
v___x_795_ = lean_nat_add(v___x_780_, v___y_794_);
lean_dec(v___y_794_);
lean_dec(v___x_780_);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v_l_771_);
lean_ctor_set(v___x_606_, 0, v___x_795_);
v___x_797_ = v___x_606_;
goto v_reusejp_796_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v___x_795_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_801_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_801_, 3, v_l_603_);
lean_ctor_set(v_reuseFailAlloc_801_, 4, v_l_771_);
v___x_797_ = v_reuseFailAlloc_801_;
goto v_reusejp_796_;
}
v_reusejp_796_:
{
lean_object* v___x_798_; 
v___x_798_ = lean_nat_add(v___x_750_, v_size_773_);
if (!lean_is_scalar(v_r_772_))
{
lean_object* v_size_799_; 
v_size_799_ = lean_ctor_get(v_r_772_, 0);
lean_inc(v_size_799_);
v___y_783_ = v___x_797_;
v___y_784_ = v___x_798_;
v___y_785_ = v_size_799_;
goto v___jp_782_;
}
else
{
lean_object* v___x_800_; 
v___x_800_ = lean_unsigned_to_nat(0u);
v___y_783_ = v___x_797_;
v___y_784_ = v___x_798_;
v___y_785_ = v___x_800_;
goto v___jp_782_;
}
}
}
}
}
else
{
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_814_; 
lean_del_object(v___x_606_);
v___x_810_ = lean_nat_add(v___x_750_, v_size_751_);
v___x_811_ = lean_nat_add(v___x_810_, v_size_752_);
lean_dec(v_size_752_);
v___x_812_ = lean_nat_add(v___x_810_, v_size_768_);
lean_dec(v___x_810_);
lean_inc_ref(v_l_603_);
if (v_isShared_767_ == 0)
{
lean_ctor_set(v___x_766_, 4, v_l_755_);
lean_ctor_set(v___x_766_, 3, v_l_603_);
lean_ctor_set(v___x_766_, 2, v_v_602_);
lean_ctor_set(v___x_766_, 1, v_k_601_);
lean_ctor_set(v___x_766_, 0, v___x_812_);
v___x_814_ = v___x_766_;
goto v_reusejp_813_;
}
else
{
lean_object* v_reuseFailAlloc_827_; 
v_reuseFailAlloc_827_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_827_, 0, v___x_812_);
lean_ctor_set(v_reuseFailAlloc_827_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_827_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_827_, 3, v_l_603_);
lean_ctor_set(v_reuseFailAlloc_827_, 4, v_l_755_);
v___x_814_ = v_reuseFailAlloc_827_;
goto v_reusejp_813_;
}
v_reusejp_813_:
{
lean_object* v___x_816_; uint8_t v_isShared_817_; uint8_t v_isSharedCheck_821_; 
v_isSharedCheck_821_ = !lean_is_exclusive(v_l_603_);
if (v_isSharedCheck_821_ == 0)
{
lean_object* v_unused_822_; lean_object* v_unused_823_; lean_object* v_unused_824_; lean_object* v_unused_825_; lean_object* v_unused_826_; 
v_unused_822_ = lean_ctor_get(v_l_603_, 4);
lean_dec(v_unused_822_);
v_unused_823_ = lean_ctor_get(v_l_603_, 3);
lean_dec(v_unused_823_);
v_unused_824_ = lean_ctor_get(v_l_603_, 2);
lean_dec(v_unused_824_);
v_unused_825_ = lean_ctor_get(v_l_603_, 1);
lean_dec(v_unused_825_);
v_unused_826_ = lean_ctor_get(v_l_603_, 0);
lean_dec(v_unused_826_);
v___x_816_ = v_l_603_;
v_isShared_817_ = v_isSharedCheck_821_;
goto v_resetjp_815_;
}
else
{
lean_dec(v_l_603_);
v___x_816_ = lean_box(0);
v_isShared_817_ = v_isSharedCheck_821_;
goto v_resetjp_815_;
}
v_resetjp_815_:
{
lean_object* v___x_819_; 
if (v_isShared_817_ == 0)
{
lean_ctor_set(v___x_816_, 4, v_r_756_);
lean_ctor_set(v___x_816_, 3, v___x_814_);
lean_ctor_set(v___x_816_, 2, v_v_754_);
lean_ctor_set(v___x_816_, 1, v_k_753_);
lean_ctor_set(v___x_816_, 0, v___x_811_);
v___x_819_ = v___x_816_;
goto v_reusejp_818_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v___x_811_);
lean_ctor_set(v_reuseFailAlloc_820_, 1, v_k_753_);
lean_ctor_set(v_reuseFailAlloc_820_, 2, v_v_754_);
lean_ctor_set(v_reuseFailAlloc_820_, 3, v___x_814_);
lean_ctor_set(v_reuseFailAlloc_820_, 4, v_r_756_);
v___x_819_ = v_reuseFailAlloc_820_;
goto v_reusejp_818_;
}
v_reusejp_818_:
{
return v___x_819_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_834_; 
v_l_834_ = lean_ctor_get(v_impl_749_, 3);
lean_inc(v_l_834_);
if (!lean_is_scalar(v_l_834_))
{
lean_object* v_r_835_; lean_object* v_k_836_; lean_object* v_v_837_; lean_object* v___x_839_; uint8_t v_isShared_840_; uint8_t v_isSharedCheck_860_; 
v_r_835_ = lean_ctor_get(v_impl_749_, 4);
v_k_836_ = lean_ctor_get(v_impl_749_, 1);
v_v_837_ = lean_ctor_get(v_impl_749_, 2);
v_isSharedCheck_860_ = !lean_is_exclusive(v_impl_749_);
if (v_isSharedCheck_860_ == 0)
{
lean_object* v_unused_861_; lean_object* v_unused_862_; 
v_unused_861_ = lean_ctor_get(v_impl_749_, 3);
lean_dec(v_unused_861_);
v_unused_862_ = lean_ctor_get(v_impl_749_, 0);
lean_dec(v_unused_862_);
v___x_839_ = v_impl_749_;
v_isShared_840_ = v_isSharedCheck_860_;
goto v_resetjp_838_;
}
else
{
lean_inc(v_r_835_);
lean_inc(v_v_837_);
lean_inc(v_k_836_);
lean_dec(v_impl_749_);
v___x_839_ = lean_box(0);
v_isShared_840_ = v_isSharedCheck_860_;
goto v_resetjp_838_;
}
v_resetjp_838_:
{
lean_object* v_k_841_; lean_object* v_v_842_; lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_856_; 
v_k_841_ = lean_ctor_get(v_l_834_, 1);
v_v_842_ = lean_ctor_get(v_l_834_, 2);
v_isSharedCheck_856_ = !lean_is_exclusive(v_l_834_);
if (v_isSharedCheck_856_ == 0)
{
lean_object* v_unused_857_; lean_object* v_unused_858_; lean_object* v_unused_859_; 
v_unused_857_ = lean_ctor_get(v_l_834_, 4);
lean_dec(v_unused_857_);
v_unused_858_ = lean_ctor_get(v_l_834_, 3);
lean_dec(v_unused_858_);
v_unused_859_ = lean_ctor_get(v_l_834_, 0);
lean_dec(v_unused_859_);
v___x_844_ = v_l_834_;
v_isShared_845_ = v_isSharedCheck_856_;
goto v_resetjp_843_;
}
else
{
lean_inc(v_v_842_);
lean_inc(v_k_841_);
lean_dec(v_l_834_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_856_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
lean_object* v___x_846_; lean_object* v___x_848_; 
v___x_846_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_835_, 2);
if (v_isShared_845_ == 0)
{
lean_ctor_set(v___x_844_, 4, v_r_835_);
lean_ctor_set(v___x_844_, 3, v_r_835_);
lean_ctor_set(v___x_844_, 2, v_v_602_);
lean_ctor_set(v___x_844_, 1, v_k_601_);
lean_ctor_set(v___x_844_, 0, v___x_750_);
v___x_848_ = v___x_844_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_855_; 
v_reuseFailAlloc_855_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_855_, 0, v___x_750_);
lean_ctor_set(v_reuseFailAlloc_855_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_855_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_855_, 3, v_r_835_);
lean_ctor_set(v_reuseFailAlloc_855_, 4, v_r_835_);
v___x_848_ = v_reuseFailAlloc_855_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
lean_object* v___x_850_; 
lean_inc(v_r_835_);
if (v_isShared_840_ == 0)
{
lean_ctor_set(v___x_839_, 3, v_r_835_);
lean_ctor_set(v___x_839_, 0, v___x_750_);
v___x_850_ = v___x_839_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v___x_750_);
lean_ctor_set(v_reuseFailAlloc_854_, 1, v_k_836_);
lean_ctor_set(v_reuseFailAlloc_854_, 2, v_v_837_);
lean_ctor_set(v_reuseFailAlloc_854_, 3, v_r_835_);
lean_ctor_set(v_reuseFailAlloc_854_, 4, v_r_835_);
v___x_850_ = v_reuseFailAlloc_854_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
lean_object* v___x_852_; 
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v___x_850_);
lean_ctor_set(v___x_606_, 3, v___x_848_);
lean_ctor_set(v___x_606_, 2, v_v_842_);
lean_ctor_set(v___x_606_, 1, v_k_841_);
lean_ctor_set(v___x_606_, 0, v___x_846_);
v___x_852_ = v___x_606_;
goto v_reusejp_851_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v___x_846_);
lean_ctor_set(v_reuseFailAlloc_853_, 1, v_k_841_);
lean_ctor_set(v_reuseFailAlloc_853_, 2, v_v_842_);
lean_ctor_set(v_reuseFailAlloc_853_, 3, v___x_848_);
lean_ctor_set(v_reuseFailAlloc_853_, 4, v___x_850_);
v___x_852_ = v_reuseFailAlloc_853_;
goto v_reusejp_851_;
}
v_reusejp_851_:
{
return v___x_852_;
}
}
}
}
}
}
else
{
lean_object* v_r_863_; 
v_r_863_ = lean_ctor_get(v_impl_749_, 4);
lean_inc(v_r_863_);
if (!lean_is_scalar(v_r_863_))
{
lean_object* v_k_864_; lean_object* v_v_865_; lean_object* v___x_867_; uint8_t v_isShared_868_; uint8_t v_isSharedCheck_876_; 
v_k_864_ = lean_ctor_get(v_impl_749_, 1);
v_v_865_ = lean_ctor_get(v_impl_749_, 2);
v_isSharedCheck_876_ = !lean_is_exclusive(v_impl_749_);
if (v_isSharedCheck_876_ == 0)
{
lean_object* v_unused_877_; lean_object* v_unused_878_; lean_object* v_unused_879_; 
v_unused_877_ = lean_ctor_get(v_impl_749_, 4);
lean_dec(v_unused_877_);
v_unused_878_ = lean_ctor_get(v_impl_749_, 3);
lean_dec(v_unused_878_);
v_unused_879_ = lean_ctor_get(v_impl_749_, 0);
lean_dec(v_unused_879_);
v___x_867_ = v_impl_749_;
v_isShared_868_ = v_isSharedCheck_876_;
goto v_resetjp_866_;
}
else
{
lean_inc(v_v_865_);
lean_inc(v_k_864_);
lean_dec(v_impl_749_);
v___x_867_ = lean_box(0);
v_isShared_868_ = v_isSharedCheck_876_;
goto v_resetjp_866_;
}
v_resetjp_866_:
{
lean_object* v___x_869_; lean_object* v___x_871_; 
v___x_869_ = lean_unsigned_to_nat(3u);
if (v_isShared_868_ == 0)
{
lean_ctor_set(v___x_867_, 4, v_l_834_);
lean_ctor_set(v___x_867_, 2, v_v_602_);
lean_ctor_set(v___x_867_, 1, v_k_601_);
lean_ctor_set(v___x_867_, 0, v___x_750_);
v___x_871_ = v___x_867_;
goto v_reusejp_870_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v___x_750_);
lean_ctor_set(v_reuseFailAlloc_875_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_875_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_875_, 3, v_l_834_);
lean_ctor_set(v_reuseFailAlloc_875_, 4, v_l_834_);
v___x_871_ = v_reuseFailAlloc_875_;
goto v_reusejp_870_;
}
v_reusejp_870_:
{
lean_object* v___x_873_; 
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v_r_863_);
lean_ctor_set(v___x_606_, 3, v___x_871_);
lean_ctor_set(v___x_606_, 2, v_v_865_);
lean_ctor_set(v___x_606_, 1, v_k_864_);
lean_ctor_set(v___x_606_, 0, v___x_869_);
v___x_873_ = v___x_606_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_874_; 
v_reuseFailAlloc_874_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_874_, 0, v___x_869_);
lean_ctor_set(v_reuseFailAlloc_874_, 1, v_k_864_);
lean_ctor_set(v_reuseFailAlloc_874_, 2, v_v_865_);
lean_ctor_set(v_reuseFailAlloc_874_, 3, v___x_871_);
lean_ctor_set(v_reuseFailAlloc_874_, 4, v_r_863_);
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
else
{
lean_object* v___x_880_; lean_object* v___x_882_; 
v___x_880_ = lean_unsigned_to_nat(2u);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v_impl_749_);
lean_ctor_set(v___x_606_, 3, v_r_863_);
lean_ctor_set(v___x_606_, 0, v___x_880_);
v___x_882_ = v___x_606_;
goto v_reusejp_881_;
}
else
{
lean_object* v_reuseFailAlloc_883_; 
v_reuseFailAlloc_883_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_883_, 0, v___x_880_);
lean_ctor_set(v_reuseFailAlloc_883_, 1, v_k_601_);
lean_ctor_set(v_reuseFailAlloc_883_, 2, v_v_602_);
lean_ctor_set(v_reuseFailAlloc_883_, 3, v_r_863_);
lean_ctor_set(v_reuseFailAlloc_883_, 4, v_impl_749_);
v___x_882_ = v_reuseFailAlloc_883_;
goto v_reusejp_881_;
}
v_reusejp_881_:
{
return v___x_882_;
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
lean_object* v___x_885_; lean_object* v___x_886_; 
v___x_885_ = lean_unsigned_to_nat(1u);
v___x_886_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_886_, 0, v___x_885_);
lean_ctor_set(v___x_886_, 1, v_k_597_);
lean_ctor_set(v___x_886_, 2, v_v_598_);
lean_ctor_set(v___x_886_, 3, v_t_599_);
lean_ctor_set(v___x_886_, 4, v_t_599_);
return v___x_886_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(lean_object* v_m_887_, lean_object* v_a_888_){
_start:
{
lean_object* v_buckets_889_; lean_object* v___x_890_; uint64_t v___x_891_; uint64_t v___x_892_; uint64_t v___x_893_; uint64_t v_fold_894_; uint64_t v___x_895_; uint64_t v___x_896_; uint64_t v___x_897_; size_t v___x_898_; size_t v___x_899_; size_t v___x_900_; size_t v___x_901_; size_t v___x_902_; lean_object* v___x_903_; uint8_t v___x_904_; 
v_buckets_889_ = lean_ctor_get(v_m_887_, 1);
v___x_890_ = lean_array_get_size(v_buckets_889_);
v___x_891_ = l_Lean_instHashableFVarId_hash(v_a_888_);
v___x_892_ = 32ULL;
v___x_893_ = lean_uint64_shift_right(v___x_891_, v___x_892_);
v_fold_894_ = lean_uint64_xor(v___x_891_, v___x_893_);
v___x_895_ = 16ULL;
v___x_896_ = lean_uint64_shift_right(v_fold_894_, v___x_895_);
v___x_897_ = lean_uint64_xor(v_fold_894_, v___x_896_);
v___x_898_ = lean_uint64_to_usize(v___x_897_);
v___x_899_ = lean_usize_of_nat(v___x_890_);
v___x_900_ = ((size_t)1ULL);
v___x_901_ = lean_usize_sub(v___x_899_, v___x_900_);
v___x_902_ = lean_usize_land(v___x_898_, v___x_901_);
v___x_903_ = lean_array_uget_borrowed(v_buckets_889_, v___x_902_);
v___x_904_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_888_, v___x_903_);
return v___x_904_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg___boxed(lean_object* v_m_905_, lean_object* v_a_906_){
_start:
{
uint8_t v_res_907_; lean_object* v_r_908_; 
v_res_907_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_m_905_, v_a_906_);
lean_dec(v_a_906_);
lean_dec_ref(v_m_905_);
v_r_908_ = lean_box(v_res_907_);
return v_r_908_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(lean_object* v_ctx_909_, lean_object* v_parents_910_, lean_object* v_child_911_){
_start:
{
lean_object* v_resetTargets_912_; lean_object* v_unconditionalBorrows_913_; lean_object* v_derivedValMap_914_; lean_object* v_varMap_915_; lean_object* v_jpLiveVarMap_916_; lean_object* v_idx_917_; lean_object* v___x_919_; uint8_t v_isShared_920_; uint8_t v_isSharedCheck_940_; 
v_resetTargets_912_ = lean_ctor_get(v_ctx_909_, 0);
v_unconditionalBorrows_913_ = lean_ctor_get(v_ctx_909_, 1);
v_derivedValMap_914_ = lean_ctor_get(v_ctx_909_, 2);
v_varMap_915_ = lean_ctor_get(v_ctx_909_, 3);
v_jpLiveVarMap_916_ = lean_ctor_get(v_ctx_909_, 4);
v_idx_917_ = lean_ctor_get(v_ctx_909_, 5);
v_isSharedCheck_940_ = !lean_is_exclusive(v_ctx_909_);
if (v_isSharedCheck_940_ == 0)
{
v___x_919_ = v_ctx_909_;
v_isShared_920_ = v_isSharedCheck_940_;
goto v_resetjp_918_;
}
else
{
lean_inc(v_idx_917_);
lean_inc(v_jpLiveVarMap_916_);
lean_inc(v_varMap_915_);
lean_inc(v_derivedValMap_914_);
lean_inc(v_unconditionalBorrows_913_);
lean_inc(v_resetTargets_912_);
lean_dec(v_ctx_909_);
v___x_919_ = lean_box(0);
v_isShared_920_ = v_isSharedCheck_940_;
goto v_resetjp_918_;
}
v_resetjp_918_:
{
lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v_derivedValMap_923_; uint8_t v___x_924_; 
v___x_921_ = lean_box(0);
lean_inc_ref(v_parents_910_);
v___x_922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_922_, 0, v_parents_910_);
lean_ctor_set(v___x_922_, 1, v___x_921_);
lean_inc(v_child_911_);
v_derivedValMap_923_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_child_911_, v___x_922_, v_derivedValMap_914_);
v___x_924_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_resetTargets_912_, v_child_911_);
if (v___x_924_ == 0)
{
lean_object* v___x_925_; lean_object* v___x_926_; uint8_t v___x_927_; 
v___x_925_ = lean_unsigned_to_nat(0u);
v___x_926_ = lean_array_get_size(v_parents_910_);
v___x_927_ = lean_nat_dec_lt(v___x_925_, v___x_926_);
if (v___x_927_ == 0)
{
lean_object* v___x_929_; 
lean_dec(v_child_911_);
lean_dec_ref(v_parents_910_);
if (v_isShared_920_ == 0)
{
lean_ctor_set(v___x_919_, 2, v_derivedValMap_923_);
v___x_929_ = v___x_919_;
goto v_reusejp_928_;
}
else
{
lean_object* v_reuseFailAlloc_930_; 
v_reuseFailAlloc_930_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_930_, 0, v_resetTargets_912_);
lean_ctor_set(v_reuseFailAlloc_930_, 1, v_unconditionalBorrows_913_);
lean_ctor_set(v_reuseFailAlloc_930_, 2, v_derivedValMap_923_);
lean_ctor_set(v_reuseFailAlloc_930_, 3, v_varMap_915_);
lean_ctor_set(v_reuseFailAlloc_930_, 4, v_jpLiveVarMap_916_);
lean_ctor_set(v_reuseFailAlloc_930_, 5, v_idx_917_);
v___x_929_ = v_reuseFailAlloc_930_;
goto v_reusejp_928_;
}
v_reusejp_928_:
{
return v___x_929_;
}
}
else
{
size_t v___x_931_; size_t v___x_932_; lean_object* v___x_933_; lean_object* v___x_935_; 
v___x_931_ = ((size_t)0ULL);
v___x_932_ = lean_usize_of_nat(v___x_926_);
v___x_933_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3(v_child_911_, v_parents_910_, v___x_931_, v___x_932_, v_derivedValMap_923_);
lean_dec_ref(v_parents_910_);
if (v_isShared_920_ == 0)
{
lean_ctor_set(v___x_919_, 2, v___x_933_);
v___x_935_ = v___x_919_;
goto v_reusejp_934_;
}
else
{
lean_object* v_reuseFailAlloc_936_; 
v_reuseFailAlloc_936_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_936_, 0, v_resetTargets_912_);
lean_ctor_set(v_reuseFailAlloc_936_, 1, v_unconditionalBorrows_913_);
lean_ctor_set(v_reuseFailAlloc_936_, 2, v___x_933_);
lean_ctor_set(v_reuseFailAlloc_936_, 3, v_varMap_915_);
lean_ctor_set(v_reuseFailAlloc_936_, 4, v_jpLiveVarMap_916_);
lean_ctor_set(v_reuseFailAlloc_936_, 5, v_idx_917_);
v___x_935_ = v_reuseFailAlloc_936_;
goto v_reusejp_934_;
}
v_reusejp_934_:
{
return v___x_935_;
}
}
}
else
{
lean_object* v___x_938_; 
lean_dec(v_child_911_);
lean_dec_ref(v_parents_910_);
if (v_isShared_920_ == 0)
{
lean_ctor_set(v___x_919_, 2, v_derivedValMap_923_);
v___x_938_ = v___x_919_;
goto v_reusejp_937_;
}
else
{
lean_object* v_reuseFailAlloc_939_; 
v_reuseFailAlloc_939_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_939_, 0, v_resetTargets_912_);
lean_ctor_set(v_reuseFailAlloc_939_, 1, v_unconditionalBorrows_913_);
lean_ctor_set(v_reuseFailAlloc_939_, 2, v_derivedValMap_923_);
lean_ctor_set(v_reuseFailAlloc_939_, 3, v_varMap_915_);
lean_ctor_set(v_reuseFailAlloc_939_, 4, v_jpLiveVarMap_916_);
lean_ctor_set(v_reuseFailAlloc_939_, 5, v_idx_917_);
v___x_938_ = v_reuseFailAlloc_939_;
goto v_reusejp_937_;
}
v_reusejp_937_:
{
return v___x_938_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1(lean_object* v_00_u03b2_941_, lean_object* v_k_942_, lean_object* v_v_943_, lean_object* v_t_944_, lean_object* v_hl_945_){
_start:
{
lean_object* v___x_946_; 
v___x_946_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_k_942_, v_v_943_, v_t_944_);
return v___x_946_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2(lean_object* v_00_u03b2_947_, lean_object* v_m_948_, lean_object* v_a_949_){
_start:
{
uint8_t v___x_950_; 
v___x_950_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_m_948_, v_a_949_);
return v___x_950_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___boxed(lean_object* v_00_u03b2_951_, lean_object* v_m_952_, lean_object* v_a_953_){
_start:
{
uint8_t v_res_954_; lean_object* v_r_955_; 
v_res_954_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2(v_00_u03b2_951_, v_m_952_, v_a_953_);
lean_dec(v_a_953_);
lean_dec_ref(v_m_952_);
v_r_955_ = lean_box(v_res_954_);
return v_r_955_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(lean_object* v_ctx_956_, lean_object* v_fvarId_957_){
_start:
{
lean_object* v_resetTargets_958_; lean_object* v_unconditionalBorrows_959_; lean_object* v_derivedValMap_960_; lean_object* v_varMap_961_; lean_object* v_jpLiveVarMap_962_; lean_object* v_idx_963_; lean_object* v___x_965_; uint8_t v_isShared_966_; uint8_t v_isSharedCheck_971_; 
v_resetTargets_958_ = lean_ctor_get(v_ctx_956_, 0);
v_unconditionalBorrows_959_ = lean_ctor_get(v_ctx_956_, 1);
v_derivedValMap_960_ = lean_ctor_get(v_ctx_956_, 2);
v_varMap_961_ = lean_ctor_get(v_ctx_956_, 3);
v_jpLiveVarMap_962_ = lean_ctor_get(v_ctx_956_, 4);
v_idx_963_ = lean_ctor_get(v_ctx_956_, 5);
v_isSharedCheck_971_ = !lean_is_exclusive(v_ctx_956_);
if (v_isSharedCheck_971_ == 0)
{
v___x_965_ = v_ctx_956_;
v_isShared_966_ = v_isSharedCheck_971_;
goto v_resetjp_964_;
}
else
{
lean_inc(v_idx_963_);
lean_inc(v_jpLiveVarMap_962_);
lean_inc(v_varMap_961_);
lean_inc(v_derivedValMap_960_);
lean_inc(v_unconditionalBorrows_959_);
lean_inc(v_resetTargets_958_);
lean_dec(v_ctx_956_);
v___x_965_ = lean_box(0);
v_isShared_966_ = v_isSharedCheck_971_;
goto v_resetjp_964_;
}
v_resetjp_964_:
{
lean_object* v___x_967_; lean_object* v___x_969_; 
v___x_967_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_967_, 0, v_fvarId_957_);
lean_ctor_set(v___x_967_, 1, v_unconditionalBorrows_959_);
if (v_isShared_966_ == 0)
{
lean_ctor_set(v___x_965_, 1, v___x_967_);
v___x_969_ = v___x_965_;
goto v_reusejp_968_;
}
else
{
lean_object* v_reuseFailAlloc_970_; 
v_reuseFailAlloc_970_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_970_, 0, v_resetTargets_958_);
lean_ctor_set(v_reuseFailAlloc_970_, 1, v___x_967_);
lean_ctor_set(v_reuseFailAlloc_970_, 2, v_derivedValMap_960_);
lean_ctor_set(v_reuseFailAlloc_970_, 3, v_varMap_961_);
lean_ctor_set(v_reuseFailAlloc_970_, 4, v_jpLiveVarMap_962_);
lean_ctor_set(v_reuseFailAlloc_970_, 5, v_idx_963_);
v___x_969_ = v_reuseFailAlloc_970_;
goto v_reusejp_968_;
}
v_reusejp_968_:
{
return v___x_969_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(lean_object* v_t_972_, lean_object* v_k_973_){
_start:
{
if (!lean_is_scalar(v_t_972_))
{
lean_object* v_k_974_; lean_object* v_v_975_; lean_object* v_l_976_; lean_object* v_r_977_; uint8_t v___x_978_; 
v_k_974_ = lean_ctor_get(v_t_972_, 1);
v_v_975_ = lean_ctor_get(v_t_972_, 2);
v_l_976_ = lean_ctor_get(v_t_972_, 3);
v_r_977_ = lean_ctor_get(v_t_972_, 4);
v___x_978_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_973_, v_k_974_);
switch(v___x_978_)
{
case 0:
{
v_t_972_ = v_l_976_;
goto _start;
}
case 1:
{
lean_object* v___x_980_; 
lean_inc(v_v_975_);
v___x_980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_980_, 0, v_v_975_);
return v___x_980_;
}
case 2:
{
v_t_972_ = v_r_977_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_982_; 
v___x_982_ = lean_box(0);
return v___x_982_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg___boxed(lean_object* v_t_983_, lean_object* v_k_984_){
_start:
{
lean_object* v_res_985_; 
v_res_985_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_t_983_, v_k_984_);
lean_dec(v_k_984_);
lean_dec(v_t_983_);
return v_res_985_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1(lean_object* v_ctx_986_, lean_object* v_as_987_, size_t v_i_988_, size_t v_stop_989_, lean_object* v_b_990_){
_start:
{
lean_object* v___y_992_; uint8_t v___x_996_; 
v___x_996_ = lean_usize_dec_eq(v_i_988_, v_stop_989_);
if (v___x_996_ == 0)
{
lean_object* v_varMap_997_; lean_object* v___x_998_; lean_object* v___x_999_; 
v_varMap_997_ = lean_ctor_get(v_ctx_986_, 3);
v___x_998_ = lean_array_uget_borrowed(v_as_987_, v_i_988_);
v___x_999_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_varMap_997_, v___x_998_);
if (!lean_is_scalar(v___x_999_))
{
lean_object* v_val_1000_; uint8_t v_isPossibleRef_1001_; 
v_val_1000_ = lean_ctor_get(v___x_999_, 0);
lean_inc(v_val_1000_);
lean_dec_ref_known(v___x_999_, 1);
v_isPossibleRef_1001_ = lean_ctor_get_uint8(v_val_1000_, sizeof(void*)*2);
lean_dec(v_val_1000_);
if (v_isPossibleRef_1001_ == 0)
{
v___y_992_ = v_b_990_;
goto v___jp_991_;
}
else
{
lean_object* v___x_1002_; 
lean_inc(v___x_998_);
v___x_1002_ = lean_array_push(v_b_990_, v___x_998_);
v___y_992_ = v___x_1002_;
goto v___jp_991_;
}
}
else
{
v___y_992_ = v_b_990_;
goto v___jp_991_;
}
}
else
{
return v_b_990_;
}
v___jp_991_:
{
size_t v___x_993_; size_t v___x_994_; 
v___x_993_ = ((size_t)1ULL);
v___x_994_ = lean_usize_add(v_i_988_, v___x_993_);
v_i_988_ = v___x_994_;
v_b_990_ = v___y_992_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1___boxed(lean_object* v_ctx_1003_, lean_object* v_as_1004_, lean_object* v_i_1005_, lean_object* v_stop_1006_, lean_object* v_b_1007_){
_start:
{
size_t v_i_boxed_1008_; size_t v_stop_boxed_1009_; lean_object* v_res_1010_; 
v_i_boxed_1008_ = lean_unbox_usize(v_i_1005_);
lean_dec(v_i_1005_);
v_stop_boxed_1009_ = lean_unbox_usize(v_stop_1006_);
lean_dec(v_stop_1006_);
v_res_1010_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1(v_ctx_1003_, v_as_1004_, v_i_boxed_1008_, v_stop_boxed_1009_, v_b_1007_);
lean_dec_ref(v_as_1004_);
lean_dec_ref(v_ctx_1003_);
return v_res_1010_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(lean_object* v_ctx_1013_, lean_object* v_parents_1014_, lean_object* v_decl_1015_){
_start:
{
lean_object* v_fvarId_1016_; lean_object* v_type_1017_; uint8_t v___x_1018_; 
v_fvarId_1016_ = lean_ctor_get(v_decl_1015_, 0);
lean_inc(v_fvarId_1016_);
v_type_1017_ = lean_ctor_get(v_decl_1015_, 2);
lean_inc_ref(v_type_1017_);
lean_dec_ref(v_decl_1015_);
v___x_1018_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1017_);
lean_dec_ref(v_type_1017_);
if (v___x_1018_ == 0)
{
lean_dec(v_fvarId_1016_);
return v_ctx_1013_;
}
else
{
lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; uint8_t v___x_1022_; 
v___x_1019_ = lean_unsigned_to_nat(0u);
v___x_1020_ = lean_array_get_size(v_parents_1014_);
v___x_1021_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1022_ = lean_nat_dec_lt(v___x_1019_, v___x_1020_);
if (v___x_1022_ == 0)
{
lean_object* v___x_1023_; 
v___x_1023_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_1013_, v___x_1021_, v_fvarId_1016_);
return v___x_1023_;
}
else
{
size_t v___x_1024_; size_t v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
v___x_1024_ = ((size_t)0ULL);
v___x_1025_ = lean_usize_of_nat(v___x_1020_);
v___x_1026_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1(v_ctx_1013_, v_parents_1014_, v___x_1024_, v___x_1025_, v___x_1021_);
v___x_1027_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_1013_, v___x_1026_, v_fvarId_1016_);
return v___x_1027_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___boxed(lean_object* v_ctx_1028_, lean_object* v_parents_1029_, lean_object* v_decl_1030_){
_start:
{
lean_object* v_res_1031_; 
v_res_1031_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1028_, v_parents_1029_, v_decl_1030_);
lean_dec_ref(v_parents_1029_);
return v_res_1031_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0(lean_object* v_00_u03b4_1032_, lean_object* v_t_1033_, lean_object* v_k_1034_){
_start:
{
lean_object* v___x_1035_; 
v___x_1035_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_t_1033_, v_k_1034_);
return v___x_1035_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___boxed(lean_object* v_00_u03b4_1036_, lean_object* v_t_1037_, lean_object* v_k_1038_){
_start:
{
lean_object* v_res_1039_; 
v_res_1039_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0(v_00_u03b4_1036_, v_t_1037_, v_k_1038_);
lean_dec(v_k_1038_);
lean_dec(v_t_1037_);
return v_res_1039_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(lean_object* v_as_1040_, size_t v_i_1041_, size_t v_stop_1042_, lean_object* v_b_1043_){
_start:
{
lean_object* v___y_1045_; uint8_t v___x_1049_; 
v___x_1049_ = lean_usize_dec_eq(v_i_1041_, v_stop_1042_);
if (v___x_1049_ == 0)
{
lean_object* v___x_1050_; 
v___x_1050_ = lean_array_uget_borrowed(v_as_1040_, v_i_1041_);
if (!lean_is_scalar(v___x_1050_))
{
lean_object* v_fvarId_1051_; lean_object* v___x_1052_; 
v_fvarId_1051_ = lean_ctor_get(v___x_1050_, 0);
lean_inc(v_fvarId_1051_);
v___x_1052_ = lean_array_push(v_b_1043_, v_fvarId_1051_);
v___y_1045_ = v___x_1052_;
goto v___jp_1044_;
}
else
{
v___y_1045_ = v_b_1043_;
goto v___jp_1044_;
}
}
else
{
return v_b_1043_;
}
v___jp_1044_:
{
size_t v___x_1046_; size_t v___x_1047_; 
v___x_1046_ = ((size_t)1ULL);
v___x_1047_ = lean_usize_add(v_i_1041_, v___x_1046_);
v_i_1041_ = v___x_1047_;
v_b_1043_ = v___y_1045_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0___boxed(lean_object* v_as_1053_, lean_object* v_i_1054_, lean_object* v_stop_1055_, lean_object* v_b_1056_){
_start:
{
size_t v_i_boxed_1057_; size_t v_stop_boxed_1058_; lean_object* v_res_1059_; 
v_i_boxed_1057_ = lean_unbox_usize(v_i_1054_);
lean_dec(v_i_1054_);
v_stop_boxed_1058_ = lean_unbox_usize(v_stop_1055_);
lean_dec(v_stop_1055_);
v_res_1059_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(v_as_1053_, v_i_boxed_1057_, v_stop_boxed_1058_, v_b_1056_);
lean_dec_ref(v_as_1053_);
return v_res_1059_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0(lean_object* v_as_1060_, lean_object* v_start_1061_, lean_object* v_stop_1062_){
_start:
{
lean_object* v___x_1063_; uint8_t v___x_1064_; 
v___x_1063_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1064_ = lean_nat_dec_lt(v_start_1061_, v_stop_1062_);
if (v___x_1064_ == 0)
{
return v___x_1063_;
}
else
{
lean_object* v___x_1065_; uint8_t v___x_1066_; 
v___x_1065_ = lean_array_get_size(v_as_1060_);
v___x_1066_ = lean_nat_dec_le(v_stop_1062_, v___x_1065_);
if (v___x_1066_ == 0)
{
uint8_t v___x_1067_; 
v___x_1067_ = lean_nat_dec_lt(v_start_1061_, v___x_1065_);
if (v___x_1067_ == 0)
{
return v___x_1063_;
}
else
{
size_t v___x_1068_; size_t v___x_1069_; lean_object* v___x_1070_; 
v___x_1068_ = lean_usize_of_nat(v_start_1061_);
v___x_1069_ = lean_usize_of_nat(v___x_1065_);
v___x_1070_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(v_as_1060_, v___x_1068_, v___x_1069_, v___x_1063_);
return v___x_1070_;
}
}
else
{
size_t v___x_1071_; size_t v___x_1072_; lean_object* v___x_1073_; 
v___x_1071_ = lean_usize_of_nat(v_start_1061_);
v___x_1072_ = lean_usize_of_nat(v_stop_1062_);
v___x_1073_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(v_as_1060_, v___x_1071_, v___x_1072_, v___x_1063_);
return v___x_1073_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0___boxed(lean_object* v_as_1074_, lean_object* v_start_1075_, lean_object* v_stop_1076_){
_start:
{
lean_object* v_res_1077_; 
v_res_1077_ = l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0(v_as_1074_, v_start_1075_, v_stop_1076_);
lean_dec(v_stop_1076_);
lean_dec(v_start_1075_);
lean_dec_ref(v_as_1074_);
return v_res_1077_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(lean_object* v_ctx_1082_, lean_object* v_decl_1083_){
_start:
{
lean_object* v_args_1085_; lean_object* v_fvarId_1096_; lean_object* v_value_1097_; 
v_fvarId_1096_ = lean_ctor_get(v_decl_1083_, 0);
v_value_1097_ = lean_ctor_get(v_decl_1083_, 3);
switch(lean_obj_tag(v_value_1097_))
{
case 6:
{
lean_object* v_var_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; 
v_var_1102_ = lean_ctor_get(v_value_1097_, 1);
v___x_1103_ = lean_unsigned_to_nat(1u);
v___x_1104_ = lean_mk_empty_array_with_capacity(v___x_1103_);
lean_inc(v_var_1102_);
v___x_1105_ = lean_array_push(v___x_1104_, v_var_1102_);
v___x_1106_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1082_, v___x_1105_, v_decl_1083_);
lean_dec_ref(v___x_1105_);
return v___x_1106_;
}
case 9:
{
lean_object* v_fn_1107_; 
v_fn_1107_ = lean_ctor_get(v_value_1097_, 0);
if (lean_obj_tag(v_fn_1107_) == 1)
{
lean_object* v_pre_1108_; 
v_pre_1108_ = lean_ctor_get(v_fn_1107_, 0);
if (lean_obj_tag(v_pre_1108_) == 1)
{
lean_object* v_pre_1109_; 
v_pre_1109_ = lean_ctor_get(v_pre_1108_, 0);
if (lean_obj_tag(v_pre_1109_) == 0)
{
lean_object* v_args_1110_; lean_object* v_str_1111_; lean_object* v_str_1112_; lean_object* v___x_1113_; uint8_t v___x_1114_; 
v_args_1110_ = lean_ctor_get(v_value_1097_, 1);
v_str_1111_ = lean_ctor_get(v_fn_1107_, 1);
v_str_1112_ = lean_ctor_get(v_pre_1108_, 1);
v___x_1113_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__0));
v___x_1114_ = lean_string_dec_eq(v_str_1112_, v___x_1113_);
if (v___x_1114_ == 0)
{
lean_object* v___x_1115_; lean_object* v___x_1116_; uint8_t v___x_1117_; 
v___x_1115_ = lean_array_get_size(v_args_1110_);
v___x_1116_ = lean_unsigned_to_nat(0u);
v___x_1117_ = lean_nat_dec_eq(v___x_1115_, v___x_1116_);
if (v___x_1117_ == 0)
{
goto v___jp_1093_;
}
else
{
lean_inc(v_fvarId_1096_);
goto v___jp_1098_;
}
}
else
{
lean_object* v___x_1118_; uint8_t v___x_1119_; 
v___x_1118_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__1));
v___x_1119_ = lean_string_dec_eq(v_str_1111_, v___x_1118_);
if (v___x_1119_ == 0)
{
lean_object* v___x_1120_; uint8_t v___x_1121_; 
v___x_1120_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__2));
v___x_1121_ = lean_string_dec_eq(v_str_1111_, v___x_1120_);
if (v___x_1121_ == 0)
{
lean_object* v___x_1122_; uint8_t v___x_1123_; 
v___x_1122_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__3));
v___x_1123_ = lean_string_dec_eq(v_str_1111_, v___x_1122_);
if (v___x_1123_ == 0)
{
lean_object* v___x_1124_; lean_object* v___x_1125_; uint8_t v___x_1126_; 
v___x_1124_ = lean_array_get_size(v_args_1110_);
v___x_1125_ = lean_unsigned_to_nat(0u);
v___x_1126_ = lean_nat_dec_eq(v___x_1124_, v___x_1125_);
if (v___x_1126_ == 0)
{
goto v___jp_1093_;
}
else
{
lean_inc(v_fvarId_1096_);
goto v___jp_1098_;
}
}
else
{
lean_inc_ref(v_args_1110_);
v_args_1085_ = v_args_1110_;
goto v___jp_1084_;
}
}
else
{
lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v_parents_1137_; lean_object* v___x_1138_; 
v___x_1127_ = lean_box(0);
v___x_1128_ = lean_unsigned_to_nat(1u);
v___x_1129_ = lean_array_get_borrowed(v___x_1127_, v_args_1110_, v___x_1128_);
v___x_1130_ = lean_unsigned_to_nat(2u);
v___x_1131_ = lean_array_get_borrowed(v___x_1127_, v_args_1110_, v___x_1130_);
v___x_1132_ = lean_mk_empty_array_with_capacity(v___x_1130_);
lean_inc(v___x_1129_);
v___x_1133_ = lean_array_push(v___x_1132_, v___x_1129_);
lean_inc(v___x_1131_);
v___x_1134_ = lean_array_push(v___x_1133_, v___x_1131_);
v___x_1135_ = lean_unsigned_to_nat(0u);
v___x_1136_ = lean_array_get_size(v___x_1134_);
v_parents_1137_ = l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0(v___x_1134_, v___x_1135_, v___x_1136_);
lean_dec_ref(v___x_1134_);
v___x_1138_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1082_, v_parents_1137_, v_decl_1083_);
lean_dec_ref(v_parents_1137_);
return v___x_1138_;
}
}
else
{
lean_inc_ref(v_args_1110_);
v_args_1085_ = v_args_1110_;
goto v___jp_1084_;
}
}
}
else
{
lean_object* v_args_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; uint8_t v___x_1142_; 
v_args_1139_ = lean_ctor_get(v_value_1097_, 1);
v___x_1140_ = lean_array_get_size(v_args_1139_);
v___x_1141_ = lean_unsigned_to_nat(0u);
v___x_1142_ = lean_nat_dec_eq(v___x_1140_, v___x_1141_);
if (v___x_1142_ == 0)
{
goto v___jp_1093_;
}
else
{
lean_inc(v_fvarId_1096_);
goto v___jp_1098_;
}
}
}
else
{
lean_object* v_args_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; uint8_t v___x_1146_; 
v_args_1143_ = lean_ctor_get(v_value_1097_, 1);
v___x_1144_ = lean_array_get_size(v_args_1143_);
v___x_1145_ = lean_unsigned_to_nat(0u);
v___x_1146_ = lean_nat_dec_eq(v___x_1144_, v___x_1145_);
if (v___x_1146_ == 0)
{
goto v___jp_1093_;
}
else
{
lean_inc(v_fvarId_1096_);
goto v___jp_1098_;
}
}
}
else
{
lean_object* v_args_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; uint8_t v___x_1150_; 
v_args_1147_ = lean_ctor_get(v_value_1097_, 1);
v___x_1148_ = lean_array_get_size(v_args_1147_);
v___x_1149_ = lean_unsigned_to_nat(0u);
v___x_1150_ = lean_nat_dec_eq(v___x_1148_, v___x_1149_);
if (v___x_1150_ == 0)
{
goto v___jp_1093_;
}
else
{
lean_inc(v_fvarId_1096_);
goto v___jp_1098_;
}
}
}
case 5:
{
lean_object* v___x_1151_; lean_object* v___x_1152_; 
v___x_1151_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1152_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1082_, v___x_1151_, v_decl_1083_);
return v___x_1152_;
}
case 12:
{
lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1153_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1154_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1082_, v___x_1153_, v_decl_1083_);
return v___x_1154_;
}
default: 
{
lean_dec_ref(v_decl_1083_);
return v_ctx_1082_;
}
}
v___jp_1084_:
{
lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; 
v___x_1086_ = lean_box(0);
v___x_1087_ = lean_unsigned_to_nat(1u);
v___x_1088_ = lean_array_get(v___x_1086_, v_args_1085_, v___x_1087_);
lean_dec_ref(v_args_1085_);
if (lean_obj_tag(v___x_1088_) == 1)
{
lean_object* v_fvarId_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; 
v_fvarId_1089_ = lean_ctor_get(v___x_1088_, 0);
lean_inc(v_fvarId_1089_);
lean_dec_ref_known(v___x_1088_, 1);
v___x_1090_ = lean_mk_empty_array_with_capacity(v___x_1087_);
v___x_1091_ = lean_array_push(v___x_1090_, v_fvarId_1089_);
v___x_1092_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1082_, v___x_1091_, v_decl_1083_);
lean_dec_ref(v___x_1091_);
return v___x_1092_;
}
else
{
lean_dec(v___x_1088_);
lean_dec_ref(v_decl_1083_);
return v_ctx_1082_;
}
}
v___jp_1093_:
{
lean_object* v___x_1094_; lean_object* v___x_1095_; 
v___x_1094_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1095_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1082_, v___x_1094_, v_decl_1083_);
return v___x_1095_;
}
v___jp_1098_:
{
lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; 
v___x_1099_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1100_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1082_, v___x_1099_, v_decl_1083_);
v___x_1101_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(v___x_1100_, v_fvarId_1096_);
return v___x_1101_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___lam__0(lean_object* v_x1_1155_, lean_object* v_x2_1156_){
_start:
{
lean_object* v_resetTargets_1157_; lean_object* v_unconditionalBorrows_1158_; lean_object* v_derivedValMap_1159_; lean_object* v_varMap_1160_; lean_object* v_jpLiveVarMap_1161_; lean_object* v_idx_1162_; lean_object* v___x_1164_; uint8_t v_isShared_1165_; uint8_t v_isSharedCheck_1183_; 
v_resetTargets_1157_ = lean_ctor_get(v_x1_1155_, 0);
v_unconditionalBorrows_1158_ = lean_ctor_get(v_x1_1155_, 1);
v_derivedValMap_1159_ = lean_ctor_get(v_x1_1155_, 2);
v_varMap_1160_ = lean_ctor_get(v_x1_1155_, 3);
v_jpLiveVarMap_1161_ = lean_ctor_get(v_x1_1155_, 4);
v_idx_1162_ = lean_ctor_get(v_x1_1155_, 5);
v_isSharedCheck_1183_ = !lean_is_exclusive(v_x1_1155_);
if (v_isSharedCheck_1183_ == 0)
{
v___x_1164_ = v_x1_1155_;
v_isShared_1165_ = v_isSharedCheck_1183_;
goto v_resetjp_1163_;
}
else
{
lean_inc(v_idx_1162_);
lean_inc(v_jpLiveVarMap_1161_);
lean_inc(v_varMap_1160_);
lean_inc(v_derivedValMap_1159_);
lean_inc(v_unconditionalBorrows_1158_);
lean_inc(v_resetTargets_1157_);
lean_dec(v_x1_1155_);
v___x_1164_ = lean_box(0);
v_isShared_1165_ = v_isSharedCheck_1183_;
goto v_resetjp_1163_;
}
v_resetjp_1163_:
{
lean_object* v_fvarId_1166_; lean_object* v_type_1167_; uint8_t v_borrow_1168_; uint8_t v___x_1169_; uint8_t v___x_1170_; uint8_t v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v_varMap_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v_ctx_1178_; 
v_fvarId_1166_ = lean_ctor_get(v_x2_1156_, 0);
lean_inc_n(v_fvarId_1166_, 2);
v_type_1167_ = lean_ctor_get(v_x2_1156_, 2);
lean_inc_ref(v_type_1167_);
v_borrow_1168_ = lean_ctor_get_uint8(v_x2_1156_, sizeof(void*)*3);
lean_dec_ref(v_x2_1156_);
v___x_1169_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1167_);
v___x_1170_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_1167_);
lean_dec_ref(v_type_1167_);
v___x_1171_ = 0;
v___x_1172_ = lean_box(0);
lean_inc(v_idx_1162_);
v___x_1173_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_1173_, 0, v_idx_1162_);
lean_ctor_set(v___x_1173_, 1, v___x_1172_);
lean_ctor_set_uint8(v___x_1173_, sizeof(void*)*2, v___x_1169_);
lean_ctor_set_uint8(v___x_1173_, sizeof(void*)*2 + 1, v___x_1170_);
lean_ctor_set_uint8(v___x_1173_, sizeof(void*)*2 + 2, v___x_1171_);
v_varMap_1174_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1166_, v___x_1173_, v_varMap_1160_);
v___x_1175_ = lean_unsigned_to_nat(1u);
v___x_1176_ = lean_nat_add(v_idx_1162_, v___x_1175_);
lean_dec(v_idx_1162_);
if (v_isShared_1165_ == 0)
{
lean_ctor_set(v___x_1164_, 5, v___x_1176_);
lean_ctor_set(v___x_1164_, 3, v_varMap_1174_);
v_ctx_1178_ = v___x_1164_;
goto v_reusejp_1177_;
}
else
{
lean_object* v_reuseFailAlloc_1182_; 
v_reuseFailAlloc_1182_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1182_, 0, v_resetTargets_1157_);
lean_ctor_set(v_reuseFailAlloc_1182_, 1, v_unconditionalBorrows_1158_);
lean_ctor_set(v_reuseFailAlloc_1182_, 2, v_derivedValMap_1159_);
lean_ctor_set(v_reuseFailAlloc_1182_, 3, v_varMap_1174_);
lean_ctor_set(v_reuseFailAlloc_1182_, 4, v_jpLiveVarMap_1161_);
lean_ctor_set(v_reuseFailAlloc_1182_, 5, v___x_1176_);
v_ctx_1178_ = v_reuseFailAlloc_1182_;
goto v_reusejp_1177_;
}
v_reusejp_1177_:
{
lean_object* v___x_1179_; lean_object* v_ctx_1180_; 
v___x_1179_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
lean_inc(v_fvarId_1166_);
v_ctx_1180_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_1178_, v___x_1179_, v_fvarId_1166_);
if (v_borrow_1168_ == 0)
{
lean_dec(v_fvarId_1166_);
return v_ctx_1180_;
}
else
{
if (v___x_1169_ == 0)
{
lean_dec(v_fvarId_1166_);
return v_ctx_1180_;
}
else
{
lean_object* v___x_1181_; 
v___x_1181_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(v_ctx_1180_, v_fvarId_1166_);
return v___x_1181_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg(lean_object* v_ps_1185_, lean_object* v_x_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_){
_start:
{
lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; uint8_t v___x_1197_; 
v___x_1194_ = lean_unsigned_to_nat(0u);
v___x_1195_ = lean_array_get_size(v_ps_1185_);
v___x_1196_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v___x_1197_ = lean_nat_dec_lt(v___x_1194_, v___x_1195_);
if (v___x_1197_ == 0)
{
lean_object* v___x_1198_; 
lean_dec_ref(v_ps_1185_);
lean_inc(v_a_1192_);
lean_inc_ref(v_a_1191_);
lean_inc(v_a_1190_);
lean_inc_ref(v_a_1189_);
lean_inc(v_a_1188_);
lean_inc_ref(v_a_1187_);
v___x_1198_ = lean_apply_7(v_x_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, lean_box(0));
return v___x_1198_;
}
else
{
lean_object* v___f_1199_; size_t v___x_1200_; size_t v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; 
v___f_1199_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___closed__0));
v___x_1200_ = ((size_t)0ULL);
v___x_1201_ = lean_usize_of_nat(v___x_1195_);
lean_inc_ref(v_a_1187_);
v___x_1202_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1196_, v___f_1199_, v_ps_1185_, v___x_1200_, v___x_1201_, v_a_1187_);
lean_inc(v_a_1192_);
lean_inc_ref(v_a_1191_);
lean_inc(v_a_1190_);
lean_inc_ref(v_a_1189_);
lean_inc(v_a_1188_);
v___x_1203_ = lean_apply_7(v_x_1186_, v___x_1202_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, lean_box(0));
return v___x_1203_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___boxed(lean_object* v_ps_1204_, lean_object* v_x_1205_, lean_object* v_a_1206_, lean_object* v_a_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_){
_start:
{
lean_object* v_res_1213_; 
v_res_1213_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg(v_ps_1204_, v_x_1205_, v_a_1206_, v_a_1207_, v_a_1208_, v_a_1209_, v_a_1210_, v_a_1211_);
lean_dec(v_a_1211_);
lean_dec_ref(v_a_1210_);
lean_dec(v_a_1209_);
lean_dec_ref(v_a_1208_);
lean_dec(v_a_1207_);
lean_dec_ref(v_a_1206_);
return v_res_1213_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams(lean_object* v_00_u03b1_1214_, lean_object* v_ps_1215_, lean_object* v_x_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_, lean_object* v_a_1219_, lean_object* v_a_1220_, lean_object* v_a_1221_, lean_object* v_a_1222_){
_start:
{
lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; uint8_t v___x_1227_; 
v___x_1224_ = lean_unsigned_to_nat(0u);
v___x_1225_ = lean_array_get_size(v_ps_1215_);
v___x_1226_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v___x_1227_ = lean_nat_dec_lt(v___x_1224_, v___x_1225_);
if (v___x_1227_ == 0)
{
lean_object* v___x_1228_; 
lean_dec_ref(v_ps_1215_);
lean_inc(v_a_1222_);
lean_inc_ref(v_a_1221_);
lean_inc(v_a_1220_);
lean_inc_ref(v_a_1219_);
lean_inc(v_a_1218_);
lean_inc_ref(v_a_1217_);
v___x_1228_ = lean_apply_7(v_x_1216_, v_a_1217_, v_a_1218_, v_a_1219_, v_a_1220_, v_a_1221_, v_a_1222_, lean_box(0));
return v___x_1228_;
}
else
{
lean_object* v___f_1229_; size_t v___x_1230_; size_t v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; 
v___f_1229_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___closed__0));
v___x_1230_ = ((size_t)0ULL);
v___x_1231_ = lean_usize_of_nat(v___x_1225_);
lean_inc_ref(v_a_1217_);
v___x_1232_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1226_, v___f_1229_, v_ps_1215_, v___x_1230_, v___x_1231_, v_a_1217_);
lean_inc(v_a_1222_);
lean_inc_ref(v_a_1221_);
lean_inc(v_a_1220_);
lean_inc_ref(v_a_1219_);
lean_inc(v_a_1218_);
v___x_1233_ = lean_apply_7(v_x_1216_, v___x_1232_, v_a_1218_, v_a_1219_, v_a_1220_, v_a_1221_, v_a_1222_, lean_box(0));
return v___x_1233_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___boxed(lean_object* v_00_u03b1_1234_, lean_object* v_ps_1235_, lean_object* v_x_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_){
_start:
{
lean_object* v_res_1244_; 
v_res_1244_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams(v_00_u03b1_1234_, v_ps_1235_, v_x_1236_, v_a_1237_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_);
lean_dec(v_a_1242_);
lean_dec_ref(v_a_1241_);
lean_dec(v_a_1240_);
lean_dec_ref(v_a_1239_);
lean_dec(v_a_1238_);
lean_dec_ref(v_a_1237_);
return v_res_1244_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg(lean_object* v_decl_1245_, lean_object* v_x_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_){
_start:
{
lean_object* v_fvarId_1254_; lean_object* v_type_1255_; lean_object* v_value_1256_; lean_object* v___y_1258_; 
v_fvarId_1254_ = lean_ctor_get(v_decl_1245_, 0);
v_type_1255_ = lean_ctor_get(v_decl_1245_, 2);
v_value_1256_ = lean_ctor_get(v_decl_1245_, 3);
if (lean_obj_tag(v_value_1256_) == 5)
{
lean_object* v_i_1275_; lean_object* v___x_1276_; 
v_i_1275_ = lean_ctor_get(v_value_1256_, 0);
lean_inc_ref(v_i_1275_);
v___x_1276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1276_, 0, v_i_1275_);
v___y_1258_ = v___x_1276_;
goto v___jp_1257_;
}
else
{
lean_object* v___x_1277_; 
v___x_1277_ = lean_box(0);
v___y_1258_ = v___x_1277_;
goto v___jp_1257_;
}
v___jp_1257_:
{
lean_object* v_resetTargets_1259_; lean_object* v_unconditionalBorrows_1260_; lean_object* v_derivedValMap_1261_; lean_object* v_varMap_1262_; lean_object* v_jpLiveVarMap_1263_; lean_object* v_idx_1264_; uint8_t v___x_1265_; uint8_t v___x_1266_; uint8_t v___x_1267_; lean_object* v_varInfo_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v_ctx_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; 
v_resetTargets_1259_ = lean_ctor_get(v_a_1247_, 0);
v_unconditionalBorrows_1260_ = lean_ctor_get(v_a_1247_, 1);
v_derivedValMap_1261_ = lean_ctor_get(v_a_1247_, 2);
v_varMap_1262_ = lean_ctor_get(v_a_1247_, 3);
v_jpLiveVarMap_1263_ = lean_ctor_get(v_a_1247_, 4);
v_idx_1264_ = lean_ctor_get(v_a_1247_, 5);
v___x_1265_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1255_);
v___x_1266_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_1255_);
v___x_1267_ = l_Lean_Compiler_LCNF_LetValue_isPersistent(v_value_1256_);
lean_inc(v_idx_1264_);
v_varInfo_1268_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_varInfo_1268_, 0, v_idx_1264_);
lean_ctor_set(v_varInfo_1268_, 1, v___y_1258_);
lean_ctor_set_uint8(v_varInfo_1268_, sizeof(void*)*2, v___x_1265_);
lean_ctor_set_uint8(v_varInfo_1268_, sizeof(void*)*2 + 1, v___x_1266_);
lean_ctor_set_uint8(v_varInfo_1268_, sizeof(void*)*2 + 2, v___x_1267_);
lean_inc(v_varMap_1262_);
lean_inc(v_fvarId_1254_);
v___x_1269_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1254_, v_varInfo_1268_, v_varMap_1262_);
v___x_1270_ = lean_unsigned_to_nat(1u);
v___x_1271_ = lean_nat_add(v_idx_1264_, v___x_1270_);
lean_inc(v_jpLiveVarMap_1263_);
lean_inc(v_derivedValMap_1261_);
lean_inc(v_unconditionalBorrows_1260_);
lean_inc_ref(v_resetTargets_1259_);
v_ctx_1272_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_ctx_1272_, 0, v_resetTargets_1259_);
lean_ctor_set(v_ctx_1272_, 1, v_unconditionalBorrows_1260_);
lean_ctor_set(v_ctx_1272_, 2, v_derivedValMap_1261_);
lean_ctor_set(v_ctx_1272_, 3, v___x_1269_);
lean_ctor_set(v_ctx_1272_, 4, v_jpLiveVarMap_1263_);
lean_ctor_set(v_ctx_1272_, 5, v___x_1271_);
v___x_1273_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(v_ctx_1272_, v_decl_1245_);
lean_inc(v_a_1252_);
lean_inc_ref(v_a_1251_);
lean_inc(v_a_1250_);
lean_inc_ref(v_a_1249_);
lean_inc(v_a_1248_);
v___x_1274_ = lean_apply_7(v_x_1246_, v___x_1273_, v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_, lean_box(0));
return v___x_1274_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg___boxed(lean_object* v_decl_1278_, lean_object* v_x_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_){
_start:
{
lean_object* v_res_1287_; 
v_res_1287_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg(v_decl_1278_, v_x_1279_, v_a_1280_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_);
lean_dec(v_a_1285_);
lean_dec_ref(v_a_1284_);
lean_dec(v_a_1283_);
lean_dec_ref(v_a_1282_);
lean_dec(v_a_1281_);
lean_dec_ref(v_a_1280_);
return v_res_1287_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl(lean_object* v_00_u03b1_1288_, lean_object* v_decl_1289_, lean_object* v_x_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_){
_start:
{
lean_object* v_fvarId_1298_; lean_object* v_type_1299_; lean_object* v_value_1300_; lean_object* v___y_1302_; 
v_fvarId_1298_ = lean_ctor_get(v_decl_1289_, 0);
v_type_1299_ = lean_ctor_get(v_decl_1289_, 2);
v_value_1300_ = lean_ctor_get(v_decl_1289_, 3);
if (lean_obj_tag(v_value_1300_) == 5)
{
lean_object* v_i_1319_; lean_object* v___x_1320_; 
v_i_1319_ = lean_ctor_get(v_value_1300_, 0);
lean_inc_ref(v_i_1319_);
v___x_1320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1320_, 0, v_i_1319_);
v___y_1302_ = v___x_1320_;
goto v___jp_1301_;
}
else
{
lean_object* v___x_1321_; 
v___x_1321_ = lean_box(0);
v___y_1302_ = v___x_1321_;
goto v___jp_1301_;
}
v___jp_1301_:
{
lean_object* v_resetTargets_1303_; lean_object* v_unconditionalBorrows_1304_; lean_object* v_derivedValMap_1305_; lean_object* v_varMap_1306_; lean_object* v_jpLiveVarMap_1307_; lean_object* v_idx_1308_; uint8_t v___x_1309_; uint8_t v___x_1310_; uint8_t v___x_1311_; lean_object* v_varInfo_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v_ctx_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; 
v_resetTargets_1303_ = lean_ctor_get(v_a_1291_, 0);
v_unconditionalBorrows_1304_ = lean_ctor_get(v_a_1291_, 1);
v_derivedValMap_1305_ = lean_ctor_get(v_a_1291_, 2);
v_varMap_1306_ = lean_ctor_get(v_a_1291_, 3);
v_jpLiveVarMap_1307_ = lean_ctor_get(v_a_1291_, 4);
v_idx_1308_ = lean_ctor_get(v_a_1291_, 5);
v___x_1309_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1299_);
v___x_1310_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_1299_);
v___x_1311_ = l_Lean_Compiler_LCNF_LetValue_isPersistent(v_value_1300_);
lean_inc(v_idx_1308_);
v_varInfo_1312_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_varInfo_1312_, 0, v_idx_1308_);
lean_ctor_set(v_varInfo_1312_, 1, v___y_1302_);
lean_ctor_set_uint8(v_varInfo_1312_, sizeof(void*)*2, v___x_1309_);
lean_ctor_set_uint8(v_varInfo_1312_, sizeof(void*)*2 + 1, v___x_1310_);
lean_ctor_set_uint8(v_varInfo_1312_, sizeof(void*)*2 + 2, v___x_1311_);
lean_inc(v_varMap_1306_);
lean_inc(v_fvarId_1298_);
v___x_1313_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1298_, v_varInfo_1312_, v_varMap_1306_);
v___x_1314_ = lean_unsigned_to_nat(1u);
v___x_1315_ = lean_nat_add(v_idx_1308_, v___x_1314_);
lean_inc(v_jpLiveVarMap_1307_);
lean_inc(v_derivedValMap_1305_);
lean_inc(v_unconditionalBorrows_1304_);
lean_inc_ref(v_resetTargets_1303_);
v_ctx_1316_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_ctx_1316_, 0, v_resetTargets_1303_);
lean_ctor_set(v_ctx_1316_, 1, v_unconditionalBorrows_1304_);
lean_ctor_set(v_ctx_1316_, 2, v_derivedValMap_1305_);
lean_ctor_set(v_ctx_1316_, 3, v___x_1313_);
lean_ctor_set(v_ctx_1316_, 4, v_jpLiveVarMap_1307_);
lean_ctor_set(v_ctx_1316_, 5, v___x_1315_);
v___x_1317_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(v_ctx_1316_, v_decl_1289_);
lean_inc(v_a_1296_);
lean_inc_ref(v_a_1295_);
lean_inc(v_a_1294_);
lean_inc_ref(v_a_1293_);
lean_inc(v_a_1292_);
v___x_1318_ = lean_apply_7(v_x_1290_, v___x_1317_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_, lean_box(0));
return v___x_1318_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___boxed(lean_object* v_00_u03b1_1322_, lean_object* v_decl_1323_, lean_object* v_x_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_){
_start:
{
lean_object* v_res_1332_; 
v_res_1332_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl(v_00_u03b1_1322_, v_decl_1323_, v_x_1324_, v_a_1325_, v_a_1326_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_);
lean_dec(v_a_1330_);
lean_dec_ref(v_a_1329_);
lean_dec(v_a_1328_);
lean_dec_ref(v_a_1327_);
lean_dec(v_a_1326_);
lean_dec_ref(v_a_1325_);
return v_res_1332_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg(lean_object* v_discr_1333_, lean_object* v_c_1334_, lean_object* v_x_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_){
_start:
{
lean_object* v_resetTargets_1343_; lean_object* v_unconditionalBorrows_1344_; lean_object* v_derivedValMap_1345_; lean_object* v_varMap_1346_; lean_object* v_jpLiveVarMap_1347_; lean_object* v_idx_1348_; lean_object* v___y_1350_; lean_object* v___f_1355_; lean_object* v___x_1356_; 
v_resetTargets_1343_ = lean_ctor_get(v_a_1336_, 0);
v_unconditionalBorrows_1344_ = lean_ctor_get(v_a_1336_, 1);
v_derivedValMap_1345_ = lean_ctor_get(v_a_1336_, 2);
v_varMap_1346_ = lean_ctor_get(v_a_1336_, 3);
v_jpLiveVarMap_1347_ = lean_ctor_get(v_a_1336_, 4);
v_idx_1348_ = lean_ctor_get(v_a_1336_, 5);
v___f_1355_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
lean_inc(v_discr_1333_);
lean_inc(v_varMap_1346_);
v___x_1356_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_1355_, v_varMap_1346_, v_discr_1333_);
if (!lean_is_scalar(v___x_1356_))
{
lean_object* v_val_1357_; lean_object* v___x_1359_; uint8_t v_isShared_1360_; uint8_t v_isSharedCheck_1378_; 
v_val_1357_ = lean_ctor_get(v___x_1356_, 0);
v_isSharedCheck_1378_ = !lean_is_exclusive(v___x_1356_);
if (v_isSharedCheck_1378_ == 0)
{
v___x_1359_ = v___x_1356_;
v_isShared_1360_ = v_isSharedCheck_1378_;
goto v_resetjp_1358_;
}
else
{
lean_inc(v_val_1357_);
lean_dec(v___x_1356_);
v___x_1359_ = lean_box(0);
v_isShared_1360_ = v_isSharedCheck_1378_;
goto v_resetjp_1358_;
}
v_resetjp_1358_:
{
uint8_t v_persistent_1361_; lean_object* v___x_1363_; uint8_t v_isShared_1364_; uint8_t v_isSharedCheck_1375_; 
v_persistent_1361_ = lean_ctor_get_uint8(v_val_1357_, sizeof(void*)*2 + 2);
v_isSharedCheck_1375_ = !lean_is_exclusive(v_val_1357_);
if (v_isSharedCheck_1375_ == 0)
{
lean_object* v_unused_1376_; lean_object* v_unused_1377_; 
v_unused_1376_ = lean_ctor_get(v_val_1357_, 1);
lean_dec(v_unused_1376_);
v_unused_1377_ = lean_ctor_get(v_val_1357_, 0);
lean_dec(v_unused_1377_);
v___x_1363_ = v_val_1357_;
v_isShared_1364_ = v_isSharedCheck_1375_;
goto v_resetjp_1362_;
}
else
{
lean_dec(v_val_1357_);
v___x_1363_ = lean_box(0);
v_isShared_1364_ = v_isSharedCheck_1375_;
goto v_resetjp_1362_;
}
v_resetjp_1362_:
{
uint8_t v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1369_; 
v___x_1365_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_c_1334_);
v___x_1366_ = lean_unsigned_to_nat(1u);
v___x_1367_ = lean_nat_add(v_idx_1348_, v___x_1366_);
if (v_isShared_1360_ == 0)
{
lean_ctor_set(v___x_1359_, 0, v_c_1334_);
v___x_1369_ = v___x_1359_;
goto v_reusejp_1368_;
}
else
{
lean_object* v_reuseFailAlloc_1374_; 
v_reuseFailAlloc_1374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1374_, 0, v_c_1334_);
v___x_1369_ = v_reuseFailAlloc_1374_;
goto v_reusejp_1368_;
}
v_reusejp_1368_:
{
lean_object* v___x_1371_; 
if (v_isShared_1364_ == 0)
{
lean_ctor_set(v___x_1363_, 1, v___x_1369_);
lean_ctor_set(v___x_1363_, 0, v___x_1367_);
v___x_1371_ = v___x_1363_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v___x_1367_);
lean_ctor_set(v_reuseFailAlloc_1373_, 1, v___x_1369_);
lean_ctor_set_uint8(v_reuseFailAlloc_1373_, sizeof(void*)*2 + 2, v_persistent_1361_);
v___x_1371_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
lean_object* v___x_1372_; 
lean_ctor_set_uint8(v___x_1371_, sizeof(void*)*2, v___x_1365_);
lean_ctor_set_uint8(v___x_1371_, sizeof(void*)*2 + 1, v___x_1365_);
lean_inc(v_varMap_1346_);
v___x_1372_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_1333_, v___x_1371_, v_varMap_1346_);
v___y_1350_ = v___x_1372_;
goto v___jp_1349_;
}
}
}
}
}
else
{
lean_dec_ref(v_c_1334_);
lean_dec(v_discr_1333_);
lean_inc(v_varMap_1346_);
v___y_1350_ = v_varMap_1346_;
goto v___jp_1349_;
}
v___jp_1349_:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1351_ = lean_unsigned_to_nat(1u);
v___x_1352_ = lean_nat_add(v_idx_1348_, v___x_1351_);
lean_inc(v_jpLiveVarMap_1347_);
lean_inc(v_derivedValMap_1345_);
lean_inc(v_unconditionalBorrows_1344_);
lean_inc_ref(v_resetTargets_1343_);
v___x_1353_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1353_, 0, v_resetTargets_1343_);
lean_ctor_set(v___x_1353_, 1, v_unconditionalBorrows_1344_);
lean_ctor_set(v___x_1353_, 2, v_derivedValMap_1345_);
lean_ctor_set(v___x_1353_, 3, v___y_1350_);
lean_ctor_set(v___x_1353_, 4, v_jpLiveVarMap_1347_);
lean_ctor_set(v___x_1353_, 5, v___x_1352_);
lean_inc(v_a_1341_);
lean_inc_ref(v_a_1340_);
lean_inc(v_a_1339_);
lean_inc_ref(v_a_1338_);
lean_inc(v_a_1337_);
v___x_1354_ = lean_apply_7(v_x_1335_, v___x_1353_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, lean_box(0));
return v___x_1354_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg___boxed(lean_object* v_discr_1379_, lean_object* v_c_1380_, lean_object* v_x_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_, lean_object* v_a_1385_, lean_object* v_a_1386_, lean_object* v_a_1387_, lean_object* v_a_1388_){
_start:
{
lean_object* v_res_1389_; 
v_res_1389_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg(v_discr_1379_, v_c_1380_, v_x_1381_, v_a_1382_, v_a_1383_, v_a_1384_, v_a_1385_, v_a_1386_, v_a_1387_);
lean_dec(v_a_1387_);
lean_dec_ref(v_a_1386_);
lean_dec(v_a_1385_);
lean_dec_ref(v_a_1384_);
lean_dec(v_a_1383_);
lean_dec_ref(v_a_1382_);
return v_res_1389_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt(lean_object* v_00_u03b1_1390_, lean_object* v_discr_1391_, lean_object* v_c_1392_, lean_object* v_x_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_){
_start:
{
lean_object* v_resetTargets_1401_; lean_object* v_unconditionalBorrows_1402_; lean_object* v_derivedValMap_1403_; lean_object* v_varMap_1404_; lean_object* v_jpLiveVarMap_1405_; lean_object* v_idx_1406_; lean_object* v___y_1408_; lean_object* v___f_1413_; lean_object* v___x_1414_; 
v_resetTargets_1401_ = lean_ctor_get(v_a_1394_, 0);
v_unconditionalBorrows_1402_ = lean_ctor_get(v_a_1394_, 1);
v_derivedValMap_1403_ = lean_ctor_get(v_a_1394_, 2);
v_varMap_1404_ = lean_ctor_get(v_a_1394_, 3);
v_jpLiveVarMap_1405_ = lean_ctor_get(v_a_1394_, 4);
v_idx_1406_ = lean_ctor_get(v_a_1394_, 5);
v___f_1413_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
lean_inc(v_discr_1391_);
lean_inc(v_varMap_1404_);
v___x_1414_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_1413_, v_varMap_1404_, v_discr_1391_);
if (!lean_is_scalar(v___x_1414_))
{
lean_object* v_val_1415_; lean_object* v___x_1417_; uint8_t v_isShared_1418_; uint8_t v_isSharedCheck_1436_; 
v_val_1415_ = lean_ctor_get(v___x_1414_, 0);
v_isSharedCheck_1436_ = !lean_is_exclusive(v___x_1414_);
if (v_isSharedCheck_1436_ == 0)
{
v___x_1417_ = v___x_1414_;
v_isShared_1418_ = v_isSharedCheck_1436_;
goto v_resetjp_1416_;
}
else
{
lean_inc(v_val_1415_);
lean_dec(v___x_1414_);
v___x_1417_ = lean_box(0);
v_isShared_1418_ = v_isSharedCheck_1436_;
goto v_resetjp_1416_;
}
v_resetjp_1416_:
{
uint8_t v_persistent_1419_; lean_object* v___x_1421_; uint8_t v_isShared_1422_; uint8_t v_isSharedCheck_1433_; 
v_persistent_1419_ = lean_ctor_get_uint8(v_val_1415_, sizeof(void*)*2 + 2);
v_isSharedCheck_1433_ = !lean_is_exclusive(v_val_1415_);
if (v_isSharedCheck_1433_ == 0)
{
lean_object* v_unused_1434_; lean_object* v_unused_1435_; 
v_unused_1434_ = lean_ctor_get(v_val_1415_, 1);
lean_dec(v_unused_1434_);
v_unused_1435_ = lean_ctor_get(v_val_1415_, 0);
lean_dec(v_unused_1435_);
v___x_1421_ = v_val_1415_;
v_isShared_1422_ = v_isSharedCheck_1433_;
goto v_resetjp_1420_;
}
else
{
lean_dec(v_val_1415_);
v___x_1421_ = lean_box(0);
v_isShared_1422_ = v_isSharedCheck_1433_;
goto v_resetjp_1420_;
}
v_resetjp_1420_:
{
uint8_t v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1427_; 
v___x_1423_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_c_1392_);
v___x_1424_ = lean_unsigned_to_nat(1u);
v___x_1425_ = lean_nat_add(v_idx_1406_, v___x_1424_);
if (v_isShared_1418_ == 0)
{
lean_ctor_set(v___x_1417_, 0, v_c_1392_);
v___x_1427_ = v___x_1417_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v_c_1392_);
v___x_1427_ = v_reuseFailAlloc_1432_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
lean_object* v___x_1429_; 
if (v_isShared_1422_ == 0)
{
lean_ctor_set(v___x_1421_, 1, v___x_1427_);
lean_ctor_set(v___x_1421_, 0, v___x_1425_);
v___x_1429_ = v___x_1421_;
goto v_reusejp_1428_;
}
else
{
lean_object* v_reuseFailAlloc_1431_; 
v_reuseFailAlloc_1431_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_1431_, 0, v___x_1425_);
lean_ctor_set(v_reuseFailAlloc_1431_, 1, v___x_1427_);
lean_ctor_set_uint8(v_reuseFailAlloc_1431_, sizeof(void*)*2 + 2, v_persistent_1419_);
v___x_1429_ = v_reuseFailAlloc_1431_;
goto v_reusejp_1428_;
}
v_reusejp_1428_:
{
lean_object* v___x_1430_; 
lean_ctor_set_uint8(v___x_1429_, sizeof(void*)*2, v___x_1423_);
lean_ctor_set_uint8(v___x_1429_, sizeof(void*)*2 + 1, v___x_1423_);
lean_inc(v_varMap_1404_);
v___x_1430_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_1391_, v___x_1429_, v_varMap_1404_);
v___y_1408_ = v___x_1430_;
goto v___jp_1407_;
}
}
}
}
}
else
{
lean_dec_ref(v_c_1392_);
lean_dec(v_discr_1391_);
lean_inc(v_varMap_1404_);
v___y_1408_ = v_varMap_1404_;
goto v___jp_1407_;
}
v___jp_1407_:
{
lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; 
v___x_1409_ = lean_unsigned_to_nat(1u);
v___x_1410_ = lean_nat_add(v_idx_1406_, v___x_1409_);
lean_inc(v_jpLiveVarMap_1405_);
lean_inc(v_derivedValMap_1403_);
lean_inc(v_unconditionalBorrows_1402_);
lean_inc_ref(v_resetTargets_1401_);
v___x_1411_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1411_, 0, v_resetTargets_1401_);
lean_ctor_set(v___x_1411_, 1, v_unconditionalBorrows_1402_);
lean_ctor_set(v___x_1411_, 2, v_derivedValMap_1403_);
lean_ctor_set(v___x_1411_, 3, v___y_1408_);
lean_ctor_set(v___x_1411_, 4, v_jpLiveVarMap_1405_);
lean_ctor_set(v___x_1411_, 5, v___x_1410_);
lean_inc(v_a_1399_);
lean_inc_ref(v_a_1398_);
lean_inc(v_a_1397_);
lean_inc_ref(v_a_1396_);
lean_inc(v_a_1395_);
v___x_1412_ = lean_apply_7(v_x_1393_, v___x_1411_, v_a_1395_, v_a_1396_, v_a_1397_, v_a_1398_, v_a_1399_, lean_box(0));
return v___x_1412_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___boxed(lean_object* v_00_u03b1_1437_, lean_object* v_discr_1438_, lean_object* v_c_1439_, lean_object* v_x_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_, lean_object* v_a_1443_, lean_object* v_a_1444_, lean_object* v_a_1445_, lean_object* v_a_1446_, lean_object* v_a_1447_){
_start:
{
lean_object* v_res_1448_; 
v_res_1448_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt(v_00_u03b1_1437_, v_discr_1438_, v_c_1439_, v_x_1440_, v_a_1441_, v_a_1442_, v_a_1443_, v_a_1444_, v_a_1445_, v_a_1446_);
lean_dec(v_a_1446_);
lean_dec_ref(v_a_1445_);
lean_dec(v_a_1444_);
lean_dec_ref(v_a_1443_);
lean_dec(v_a_1442_);
lean_dec_ref(v_a_1441_);
return v_res_1448_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg(lean_object* v_x_1449_, lean_object* v_a_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_, lean_object* v_a_1453_, lean_object* v_a_1454_, lean_object* v_a_1455_){
_start:
{
lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; 
v___x_1457_ = lean_st_ref_get(v_a_1451_);
v___x_1458_ = lean_st_ref_take(v_a_1451_);
lean_dec(v___x_1458_);
v___x_1459_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_1460_ = lean_st_ref_put(v_a_1451_, v___x_1459_);
lean_inc(v_a_1455_);
lean_inc_ref(v_a_1454_);
lean_inc(v_a_1453_);
lean_inc_ref(v_a_1452_);
lean_inc(v_a_1451_);
lean_inc_ref(v_a_1450_);
v___x_1461_ = lean_apply_7(v_x_1449_, v_a_1450_, v_a_1451_, v_a_1452_, v_a_1453_, v_a_1454_, v_a_1455_, lean_box(0));
if (lean_ptr_tag(v___x_1461_) == 0)
{
lean_object* v_a_1462_; lean_object* v___x_1464_; uint8_t v_isShared_1465_; uint8_t v_isSharedCheck_1473_; 
v_a_1462_ = lean_ctor_get(v___x_1461_, 0);
v_isSharedCheck_1473_ = !lean_is_exclusive(v___x_1461_);
if (v_isSharedCheck_1473_ == 0)
{
v___x_1464_ = v___x_1461_;
v_isShared_1465_ = v_isSharedCheck_1473_;
goto v_resetjp_1463_;
}
else
{
lean_inc(v_a_1462_);
lean_dec(v___x_1461_);
v___x_1464_ = lean_box(0);
v_isShared_1465_ = v_isSharedCheck_1473_;
goto v_resetjp_1463_;
}
v_resetjp_1463_:
{
lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1471_; 
v___x_1466_ = lean_st_ref_get(v_a_1451_);
v___x_1467_ = lean_st_ref_take(v_a_1451_);
lean_dec(v___x_1467_);
v___x_1468_ = lean_st_ref_put(v_a_1451_, v___x_1457_);
v___x_1469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1469_, 0, v_a_1462_);
lean_ctor_set(v___x_1469_, 1, v___x_1466_);
if (v_isShared_1465_ == 0)
{
lean_ctor_set(v___x_1464_, 0, v___x_1469_);
v___x_1471_ = v___x_1464_;
goto v_reusejp_1470_;
}
else
{
lean_object* v_reuseFailAlloc_1472_; 
v_reuseFailAlloc_1472_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1472_, 0, v___x_1469_);
v___x_1471_ = v_reuseFailAlloc_1472_;
goto v_reusejp_1470_;
}
v_reusejp_1470_:
{
return v___x_1471_;
}
}
}
else
{
lean_object* v_a_1474_; lean_object* v___x_1476_; uint8_t v_isShared_1477_; uint8_t v_isSharedCheck_1481_; 
lean_dec(v___x_1457_);
v_a_1474_ = lean_ctor_get(v___x_1461_, 0);
v_isSharedCheck_1481_ = !lean_is_exclusive(v___x_1461_);
if (v_isSharedCheck_1481_ == 0)
{
v___x_1476_ = v___x_1461_;
v_isShared_1477_ = v_isSharedCheck_1481_;
goto v_resetjp_1475_;
}
else
{
lean_inc(v_a_1474_);
lean_dec(v___x_1461_);
v___x_1476_ = lean_box(0);
v_isShared_1477_ = v_isSharedCheck_1481_;
goto v_resetjp_1475_;
}
v_resetjp_1475_:
{
lean_object* v___x_1479_; 
if (v_isShared_1477_ == 0)
{
v___x_1479_ = v___x_1476_;
goto v_reusejp_1478_;
}
else
{
lean_object* v_reuseFailAlloc_1480_; 
v_reuseFailAlloc_1480_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1480_, 0, v_a_1474_);
v___x_1479_ = v_reuseFailAlloc_1480_;
goto v_reusejp_1478_;
}
v_reusejp_1478_:
{
return v___x_1479_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg___boxed(lean_object* v_x_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_){
_start:
{
lean_object* v_res_1490_; 
v_res_1490_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg(v_x_1482_, v_a_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_);
lean_dec(v_a_1488_);
lean_dec_ref(v_a_1487_);
lean_dec(v_a_1486_);
lean_dec_ref(v_a_1485_);
lean_dec(v_a_1484_);
lean_dec_ref(v_a_1483_);
return v_res_1490_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars(lean_object* v_00_u03b1_1491_, lean_object* v_x_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_){
_start:
{
lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; 
v___x_1500_ = lean_st_ref_get(v_a_1494_);
v___x_1501_ = lean_st_ref_take(v_a_1494_);
lean_dec(v___x_1501_);
v___x_1502_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_1503_ = lean_st_ref_put(v_a_1494_, v___x_1502_);
lean_inc(v_a_1498_);
lean_inc_ref(v_a_1497_);
lean_inc(v_a_1496_);
lean_inc_ref(v_a_1495_);
lean_inc(v_a_1494_);
lean_inc_ref(v_a_1493_);
v___x_1504_ = lean_apply_7(v_x_1492_, v_a_1493_, v_a_1494_, v_a_1495_, v_a_1496_, v_a_1497_, v_a_1498_, lean_box(0));
if (lean_ptr_tag(v___x_1504_) == 0)
{
lean_object* v_a_1505_; lean_object* v___x_1507_; uint8_t v_isShared_1508_; uint8_t v_isSharedCheck_1516_; 
v_a_1505_ = lean_ctor_get(v___x_1504_, 0);
v_isSharedCheck_1516_ = !lean_is_exclusive(v___x_1504_);
if (v_isSharedCheck_1516_ == 0)
{
v___x_1507_ = v___x_1504_;
v_isShared_1508_ = v_isSharedCheck_1516_;
goto v_resetjp_1506_;
}
else
{
lean_inc(v_a_1505_);
lean_dec(v___x_1504_);
v___x_1507_ = lean_box(0);
v_isShared_1508_ = v_isSharedCheck_1516_;
goto v_resetjp_1506_;
}
v_resetjp_1506_:
{
lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1514_; 
v___x_1509_ = lean_st_ref_get(v_a_1494_);
v___x_1510_ = lean_st_ref_take(v_a_1494_);
lean_dec(v___x_1510_);
v___x_1511_ = lean_st_ref_put(v_a_1494_, v___x_1500_);
v___x_1512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1512_, 0, v_a_1505_);
lean_ctor_set(v___x_1512_, 1, v___x_1509_);
if (v_isShared_1508_ == 0)
{
lean_ctor_set(v___x_1507_, 0, v___x_1512_);
v___x_1514_ = v___x_1507_;
goto v_reusejp_1513_;
}
else
{
lean_object* v_reuseFailAlloc_1515_; 
v_reuseFailAlloc_1515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1515_, 0, v___x_1512_);
v___x_1514_ = v_reuseFailAlloc_1515_;
goto v_reusejp_1513_;
}
v_reusejp_1513_:
{
return v___x_1514_;
}
}
}
else
{
lean_object* v_a_1517_; lean_object* v___x_1519_; uint8_t v_isShared_1520_; uint8_t v_isSharedCheck_1524_; 
lean_dec(v___x_1500_);
v_a_1517_ = lean_ctor_get(v___x_1504_, 0);
v_isSharedCheck_1524_ = !lean_is_exclusive(v___x_1504_);
if (v_isSharedCheck_1524_ == 0)
{
v___x_1519_ = v___x_1504_;
v_isShared_1520_ = v_isSharedCheck_1524_;
goto v_resetjp_1518_;
}
else
{
lean_inc(v_a_1517_);
lean_dec(v___x_1504_);
v___x_1519_ = lean_box(0);
v_isShared_1520_ = v_isSharedCheck_1524_;
goto v_resetjp_1518_;
}
v_resetjp_1518_:
{
lean_object* v___x_1522_; 
if (v_isShared_1520_ == 0)
{
v___x_1522_ = v___x_1519_;
goto v_reusejp_1521_;
}
else
{
lean_object* v_reuseFailAlloc_1523_; 
v_reuseFailAlloc_1523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1523_, 0, v_a_1517_);
v___x_1522_ = v_reuseFailAlloc_1523_;
goto v_reusejp_1521_;
}
v_reusejp_1521_:
{
return v___x_1522_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___boxed(lean_object* v_00_u03b1_1525_, lean_object* v_x_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_, lean_object* v_a_1533_){
_start:
{
lean_object* v_res_1534_; 
v_res_1534_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars(v_00_u03b1_1525_, v_x_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
lean_dec(v_a_1532_);
lean_dec_ref(v_a_1531_);
lean_dec(v_a_1530_);
lean_dec_ref(v_a_1529_);
lean_dec(v_a_1528_);
lean_dec_ref(v_a_1527_);
return v_res_1534_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0(lean_object* v_liveVars_1535_, lean_object* v___x_1536_, lean_object* v___x_1537_, uint8_t v___x_1538_, lean_object* v_v_1539_){
_start:
{
lean_object* v_vars_1540_; lean_object* v_borrows_1541_; uint8_t v___x_1542_; 
v_vars_1540_ = lean_ctor_get(v_liveVars_1535_, 0);
v_borrows_1541_ = lean_ctor_get(v_liveVars_1535_, 1);
lean_inc(v_v_1539_);
lean_inc_ref(v___x_1537_);
lean_inc_ref(v___x_1536_);
v___x_1542_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1536_, v___x_1537_, v_vars_1540_, v_v_1539_);
if (v___x_1542_ == 0)
{
uint8_t v___x_1543_; 
v___x_1543_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1536_, v___x_1537_, v_borrows_1541_, v_v_1539_);
if (v___x_1543_ == 0)
{
return v___x_1538_;
}
else
{
return v___x_1542_;
}
}
else
{
uint8_t v___x_1544_; 
lean_dec(v_v_1539_);
lean_dec_ref(v___x_1537_);
lean_dec_ref(v___x_1536_);
v___x_1544_ = 0;
return v___x_1544_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0___boxed(lean_object* v_liveVars_1545_, lean_object* v___x_1546_, lean_object* v___x_1547_, lean_object* v___x_1548_, lean_object* v_v_1549_){
_start:
{
uint8_t v___x_367__boxed_1550_; uint8_t v_res_1551_; lean_object* v_r_1552_; 
v___x_367__boxed_1550_ = lean_unbox(v___x_1548_);
v_res_1551_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0(v_liveVars_1545_, v___x_1546_, v___x_1547_, v___x_367__boxed_1550_, v_v_1549_);
lean_dec_ref(v_liveVars_1545_);
v_r_1552_ = lean_box(v_res_1551_);
return v_r_1552_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1(lean_object* v___f_1553_, lean_object* v___x_1554_, lean_object* v_derivedValMap_1555_, lean_object* v_shouldAdd_1556_, lean_object* v___x_1557_, lean_object* v___x_1558_, lean_object* v_liveVars_1559_, lean_object* v_child_1560_){
_start:
{
lean_object* v_cinfo_1577_; lean_object* v_parents_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; uint8_t v___x_1582_; 
lean_inc(v_child_1560_);
lean_inc(v_derivedValMap_1555_);
v_cinfo_1577_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_1553_, v___x_1554_, v_derivedValMap_1555_, v_child_1560_);
v_parents_1578_ = lean_ctor_get(v_cinfo_1577_, 0);
lean_inc_ref(v_parents_1578_);
lean_dec(v_cinfo_1577_);
v___x_1579_ = lean_unsigned_to_nat(0u);
v___x_1580_ = lean_array_get_size(v_parents_1578_);
v___x_1581_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v___x_1582_ = lean_nat_dec_lt(v___x_1579_, v___x_1580_);
if (v___x_1582_ == 0)
{
lean_dec_ref(v_parents_1578_);
goto v___jp_1561_;
}
else
{
if (v___x_1582_ == 0)
{
lean_dec_ref(v_parents_1578_);
goto v___jp_1561_;
}
else
{
lean_object* v___x_1583_; lean_object* v___f_1584_; size_t v___x_1585_; size_t v___x_1586_; lean_object* v___x_1587_; uint8_t v___x_1588_; 
v___x_1583_ = lean_box(v___x_1582_);
lean_inc_ref(v___x_1558_);
lean_inc_ref(v___x_1557_);
lean_inc_ref(v_liveVars_1559_);
v___f_1584_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1584_, 0, v_liveVars_1559_);
lean_closure_set(v___f_1584_, 1, v___x_1557_);
lean_closure_set(v___f_1584_, 2, v___x_1558_);
lean_closure_set(v___f_1584_, 3, v___x_1583_);
v___x_1585_ = ((size_t)0ULL);
v___x_1586_ = lean_usize_of_nat(v___x_1580_);
v___x_1587_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_1581_, v___f_1584_, v_parents_1578_, v___x_1585_, v___x_1586_);
v___x_1588_ = lean_unbox(v___x_1587_);
lean_dec(v___x_1587_);
if (v___x_1588_ == 0)
{
goto v___jp_1561_;
}
else
{
lean_object* v___x_1589_; 
lean_dec_ref(v___x_1558_);
lean_dec_ref(v___x_1557_);
v___x_1589_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_child_1560_, v_derivedValMap_1555_, v_liveVars_1559_, v_shouldAdd_1556_);
return v___x_1589_;
}
}
}
v___jp_1561_:
{
lean_object* v___x_1562_; uint8_t v___x_1563_; 
lean_inc_ref(v_shouldAdd_1556_);
lean_inc(v_child_1560_);
v___x_1562_ = lean_apply_1(v_shouldAdd_1556_, v_child_1560_);
v___x_1563_ = lean_unbox(v___x_1562_);
if (v___x_1563_ == 0)
{
lean_object* v___x_1564_; 
lean_dec_ref(v___x_1558_);
lean_dec_ref(v___x_1557_);
v___x_1564_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_child_1560_, v_derivedValMap_1555_, v_liveVars_1559_, v_shouldAdd_1556_);
return v___x_1564_;
}
else
{
lean_object* v_vars_1565_; lean_object* v_borrows_1566_; lean_object* v___x_1568_; uint8_t v_isShared_1569_; uint8_t v_isSharedCheck_1576_; 
v_vars_1565_ = lean_ctor_get(v_liveVars_1559_, 0);
v_borrows_1566_ = lean_ctor_get(v_liveVars_1559_, 1);
v_isSharedCheck_1576_ = !lean_is_exclusive(v_liveVars_1559_);
if (v_isSharedCheck_1576_ == 0)
{
v___x_1568_ = v_liveVars_1559_;
v_isShared_1569_ = v_isSharedCheck_1576_;
goto v_resetjp_1567_;
}
else
{
lean_inc(v_borrows_1566_);
lean_inc(v_vars_1565_);
lean_dec(v_liveVars_1559_);
v___x_1568_ = lean_box(0);
v_isShared_1569_ = v_isSharedCheck_1576_;
goto v_resetjp_1567_;
}
v_resetjp_1567_:
{
lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1573_; 
v___x_1570_ = lean_box(0);
lean_inc(v_child_1560_);
v___x_1571_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_1557_, v___x_1558_, v_borrows_1566_, v_child_1560_, v___x_1570_);
if (v_isShared_1569_ == 0)
{
lean_ctor_set(v___x_1568_, 1, v___x_1571_);
v___x_1573_ = v___x_1568_;
goto v_reusejp_1572_;
}
else
{
lean_object* v_reuseFailAlloc_1575_; 
v_reuseFailAlloc_1575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1575_, 0, v_vars_1565_);
lean_ctor_set(v_reuseFailAlloc_1575_, 1, v___x_1571_);
v___x_1573_ = v_reuseFailAlloc_1575_;
goto v_reusejp_1572_;
}
v_reusejp_1572_:
{
lean_object* v___x_1574_; 
v___x_1574_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_child_1560_, v_derivedValMap_1555_, v___x_1573_, v_shouldAdd_1556_);
return v___x_1574_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1___boxed(lean_object* v___f_1590_, lean_object* v___x_1591_, lean_object* v_derivedValMap_1592_, lean_object* v_shouldAdd_1593_, lean_object* v___x_1594_, lean_object* v___x_1595_, lean_object* v_liveVars_1596_, lean_object* v_child_1597_){
_start:
{
lean_object* v_res_1598_; 
v_res_1598_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1(v___f_1590_, v___x_1591_, v_derivedValMap_1592_, v_shouldAdd_1593_, v___x_1594_, v___x_1595_, v_liveVars_1596_, v_child_1597_);
lean_dec_ref(v___x_1591_);
return v_res_1598_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(lean_object* v_fvarId_1599_, lean_object* v_derivedValMap_1600_, lean_object* v_liveVars_1601_, lean_object* v_shouldAdd_1602_){
_start:
{
lean_object* v___f_1603_; lean_object* v___x_1604_; 
v___f_1603_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
lean_inc(v_derivedValMap_1600_);
v___x_1604_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_1603_, v_derivedValMap_1600_, v_fvarId_1599_);
if (lean_obj_tag(v___x_1604_) == 1)
{
lean_object* v_val_1605_; lean_object* v_children_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___f_1610_; lean_object* v___x_1611_; 
v_val_1605_ = lean_ctor_get(v___x_1604_, 0);
lean_inc(v_val_1605_);
lean_dec_ref_known(v___x_1604_, 1);
v_children_1606_ = lean_ctor_get(v_val_1605_, 1);
lean_inc(v_children_1606_);
lean_dec(v_val_1605_);
v___x_1607_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default));
v___x_1608_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_1609_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___f_1610_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1___boxed), 8, 6);
lean_closure_set(v___f_1610_, 0, v___f_1603_);
lean_closure_set(v___f_1610_, 1, v___x_1607_);
lean_closure_set(v___f_1610_, 2, v_derivedValMap_1600_);
lean_closure_set(v___f_1610_, 3, v_shouldAdd_1602_);
lean_closure_set(v___f_1610_, 4, v___x_1608_);
lean_closure_set(v___f_1610_, 5, v___x_1609_);
v___x_1611_ = l_List_foldl___redArg(v___f_1610_, v_liveVars_1601_, v_children_1606_);
return v___x_1611_;
}
else
{
lean_dec(v___x_1604_);
lean_dec_ref(v_shouldAdd_1602_);
lean_dec(v_derivedValMap_1600_);
return v_liveVars_1601_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0(lean_object* v_val_1612_, lean_object* v___x_1613_, lean_object* v___x_1614_, lean_object* v_shouldBorrow_1615_, uint8_t v___x_1616_, lean_object* v_y_1617_){
_start:
{
lean_object* v_vars_1618_; uint8_t v___x_1619_; 
v_vars_1618_ = lean_ctor_get(v_val_1612_, 0);
lean_inc(v_y_1617_);
v___x_1619_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1613_, v___x_1614_, v_vars_1618_, v_y_1617_);
if (v___x_1619_ == 0)
{
lean_object* v___x_1620_; uint8_t v___x_1621_; 
v___x_1620_ = lean_apply_1(v_shouldBorrow_1615_, v_y_1617_);
v___x_1621_ = lean_unbox(v___x_1620_);
return v___x_1621_;
}
else
{
lean_dec(v_y_1617_);
lean_dec_ref(v_shouldBorrow_1615_);
return v___x_1616_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0___boxed(lean_object* v_val_1622_, lean_object* v___x_1623_, lean_object* v___x_1624_, lean_object* v_shouldBorrow_1625_, lean_object* v___x_1626_, lean_object* v_y_1627_){
_start:
{
uint8_t v___x_1760__boxed_1628_; uint8_t v_res_1629_; lean_object* v_r_1630_; 
v___x_1760__boxed_1628_ = lean_unbox(v___x_1626_);
v_res_1629_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0(v_val_1622_, v___x_1623_, v___x_1624_, v_shouldBorrow_1625_, v___x_1760__boxed_1628_, v_y_1627_);
lean_dec_ref(v_val_1622_);
v_r_1630_ = lean_box(v_res_1629_);
return v_r_1630_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg(lean_object* v_fvarId_1631_, lean_object* v_shouldBorrow_1632_, lean_object* v_a_1633_, lean_object* v_a_1634_){
_start:
{
lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v_vars_1639_; uint8_t v___x_1640_; 
v___x_1636_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_1637_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_1638_ = lean_st_ref_get(v_a_1634_);
v_vars_1639_ = lean_ctor_get(v___x_1638_, 0);
lean_inc_ref(v_vars_1639_);
lean_dec(v___x_1638_);
lean_inc(v_fvarId_1631_);
v___x_1640_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1636_, v___x_1637_, v_vars_1639_, v_fvarId_1631_);
lean_dec_ref(v_vars_1639_);
if (v___x_1640_ == 0)
{
lean_object* v_derivedValMap_1641_; lean_object* v___x_1642_; lean_object* v_vars_1643_; lean_object* v_borrows_1644_; lean_object* v___x_1646_; uint8_t v_isShared_1647_; uint8_t v_isSharedCheck_1660_; 
v_derivedValMap_1641_ = lean_ctor_get(v_a_1633_, 2);
v___x_1642_ = lean_st_ref_take(v_a_1634_);
v_vars_1643_ = lean_ctor_get(v___x_1642_, 0);
v_borrows_1644_ = lean_ctor_get(v___x_1642_, 1);
v_isSharedCheck_1660_ = !lean_is_exclusive(v___x_1642_);
if (v_isSharedCheck_1660_ == 0)
{
v___x_1646_ = v___x_1642_;
v_isShared_1647_ = v_isSharedCheck_1660_;
goto v_resetjp_1645_;
}
else
{
lean_inc(v_borrows_1644_);
lean_inc(v_vars_1643_);
lean_dec(v___x_1642_);
v___x_1646_ = lean_box(0);
v_isShared_1647_ = v_isSharedCheck_1660_;
goto v_resetjp_1645_;
}
v_resetjp_1645_:
{
lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1651_; 
v___x_1648_ = lean_box(0);
lean_inc(v_fvarId_1631_);
v___x_1649_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_1636_, v___x_1637_, v_vars_1643_, v_fvarId_1631_, v___x_1648_);
if (v_isShared_1647_ == 0)
{
lean_ctor_set(v___x_1646_, 0, v___x_1649_);
v___x_1651_ = v___x_1646_;
goto v_reusejp_1650_;
}
else
{
lean_object* v_reuseFailAlloc_1659_; 
v_reuseFailAlloc_1659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1659_, 0, v___x_1649_);
lean_ctor_set(v_reuseFailAlloc_1659_, 1, v_borrows_1644_);
v___x_1651_ = v_reuseFailAlloc_1659_;
goto v_reusejp_1650_;
}
v_reusejp_1650_:
{
lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___f_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; 
v___x_1652_ = lean_st_ref_put(v_a_1634_, v___x_1651_);
v___x_1653_ = lean_st_ref_take(v_a_1634_);
v___x_1654_ = lean_box(v___x_1640_);
lean_inc(v___x_1653_);
v___f_1655_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1655_, 0, v___x_1653_);
lean_closure_set(v___f_1655_, 1, v___x_1636_);
lean_closure_set(v___f_1655_, 2, v___x_1637_);
lean_closure_set(v___f_1655_, 3, v_shouldBorrow_1632_);
lean_closure_set(v___f_1655_, 4, v___x_1654_);
lean_inc(v_derivedValMap_1641_);
v___x_1656_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_fvarId_1631_, v_derivedValMap_1641_, v___x_1653_, v___f_1655_);
v___x_1657_ = lean_st_ref_put(v_a_1634_, v___x_1656_);
v___x_1658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1658_, 0, v___x_1648_);
return v___x_1658_;
}
}
}
else
{
lean_object* v___x_1661_; lean_object* v___x_1662_; 
lean_dec_ref(v_shouldBorrow_1632_);
lean_dec(v_fvarId_1631_);
v___x_1661_ = lean_box(0);
v___x_1662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1662_, 0, v___x_1661_);
return v___x_1662_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___boxed(lean_object* v_fvarId_1663_, lean_object* v_shouldBorrow_1664_, lean_object* v_a_1665_, lean_object* v_a_1666_, lean_object* v_a_1667_){
_start:
{
lean_object* v_res_1668_; 
v_res_1668_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg(v_fvarId_1663_, v_shouldBorrow_1664_, v_a_1665_, v_a_1666_);
lean_dec(v_a_1666_);
lean_dec_ref(v_a_1665_);
return v_res_1668_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar(lean_object* v_fvarId_1669_, lean_object* v_shouldBorrow_1670_, lean_object* v_a_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_, lean_object* v_a_1676_){
_start:
{
lean_object* v___x_1678_; 
v___x_1678_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg(v_fvarId_1669_, v_shouldBorrow_1670_, v_a_1671_, v_a_1672_);
return v___x_1678_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___boxed(lean_object* v_fvarId_1679_, lean_object* v_shouldBorrow_1680_, lean_object* v_a_1681_, lean_object* v_a_1682_, lean_object* v_a_1683_, lean_object* v_a_1684_, lean_object* v_a_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_){
_start:
{
lean_object* v_res_1688_; 
v_res_1688_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar(v_fvarId_1679_, v_shouldBorrow_1680_, v_a_1681_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_);
lean_dec(v_a_1686_);
lean_dec_ref(v_a_1685_);
lean_dec(v_a_1684_);
lean_dec_ref(v_a_1683_);
lean_dec(v_a_1682_);
lean_dec_ref(v_a_1681_);
return v_res_1688_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(lean_object* v_liveVars_1689_, lean_object* v_as_1690_, size_t v_i_1691_, size_t v_stop_1692_){
_start:
{
uint8_t v___x_1697_; 
v___x_1697_ = lean_usize_dec_eq(v_i_1691_, v_stop_1692_);
if (v___x_1697_ == 0)
{
lean_object* v_vars_1698_; lean_object* v_borrows_1699_; lean_object* v___x_1700_; uint8_t v___x_1701_; 
v_vars_1698_ = lean_ctor_get(v_liveVars_1689_, 0);
v_borrows_1699_ = lean_ctor_get(v_liveVars_1689_, 1);
v___x_1700_ = lean_array_uget_borrowed(v_as_1690_, v_i_1691_);
v___x_1701_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1698_, v___x_1700_);
if (v___x_1701_ == 0)
{
uint8_t v___x_1702_; 
v___x_1702_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_1699_, v___x_1700_);
if (v___x_1702_ == 0)
{
uint8_t v___x_1703_; 
v___x_1703_ = 1;
return v___x_1703_;
}
else
{
goto v___jp_1693_;
}
}
else
{
goto v___jp_1693_;
}
}
else
{
uint8_t v___x_1704_; 
v___x_1704_ = 0;
return v___x_1704_;
}
v___jp_1693_:
{
size_t v___x_1694_; size_t v___x_1695_; 
v___x_1694_ = ((size_t)1ULL);
v___x_1695_ = lean_usize_add(v_i_1691_, v___x_1694_);
v_i_1691_ = v___x_1695_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3___boxed(lean_object* v_liveVars_1705_, lean_object* v_as_1706_, lean_object* v_i_1707_, lean_object* v_stop_1708_){
_start:
{
size_t v_i_boxed_1709_; size_t v_stop_boxed_1710_; uint8_t v_res_1711_; lean_object* v_r_1712_; 
v_i_boxed_1709_ = lean_unbox_usize(v_i_1707_);
lean_dec(v_i_1707_);
v_stop_boxed_1710_ = lean_unbox_usize(v_stop_1708_);
lean_dec(v_stop_1708_);
v_res_1711_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_liveVars_1705_, v_as_1706_, v_i_boxed_1709_, v_stop_boxed_1710_);
lean_dec_ref(v_as_1706_);
lean_dec_ref(v_liveVars_1705_);
v_r_1712_ = lean_box(v_res_1711_);
return v_r_1712_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(lean_object* v_y_1713_, lean_object* v_as_1714_, size_t v_i_1715_, size_t v_stop_1716_){
_start:
{
uint8_t v___x_1721_; 
v___x_1721_ = lean_usize_dec_eq(v_i_1715_, v_stop_1716_);
if (v___x_1721_ == 0)
{
lean_object* v___x_1722_; 
v___x_1722_ = lean_array_uget_borrowed(v_as_1714_, v_i_1715_);
if (!lean_is_scalar(v___x_1722_))
{
lean_object* v_fvarId_1723_; uint8_t v___x_1724_; 
v_fvarId_1723_ = lean_ctor_get(v___x_1722_, 0);
v___x_1724_ = l_Lean_instBEqFVarId_beq(v_y_1713_, v_fvarId_1723_);
if (v___x_1724_ == 0)
{
goto v___jp_1717_;
}
else
{
return v___x_1724_;
}
}
else
{
goto v___jp_1717_;
}
}
else
{
uint8_t v___x_1725_; 
v___x_1725_ = 0;
return v___x_1725_;
}
v___jp_1717_:
{
size_t v___x_1718_; size_t v___x_1719_; 
v___x_1718_ = ((size_t)1ULL);
v___x_1719_ = lean_usize_add(v_i_1715_, v___x_1718_);
v_i_1715_ = v___x_1719_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0___boxed(lean_object* v_y_1726_, lean_object* v_as_1727_, lean_object* v_i_1728_, lean_object* v_stop_1729_){
_start:
{
size_t v_i_boxed_1730_; size_t v_stop_boxed_1731_; uint8_t v_res_1732_; lean_object* v_r_1733_; 
v_i_boxed_1730_ = lean_unbox_usize(v_i_1728_);
lean_dec(v_i_1728_);
v_stop_boxed_1731_ = lean_unbox_usize(v_stop_1729_);
lean_dec(v_stop_1729_);
v_res_1732_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(v_y_1726_, v_as_1727_, v_i_boxed_1730_, v_stop_boxed_1731_);
lean_dec_ref(v_as_1727_);
lean_dec(v_y_1726_);
v_r_1733_ = lean_box(v_res_1732_);
return v_r_1733_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2_spec__4(lean_object* v_msg_1734_){
_start:
{
lean_object* v___x_1735_; lean_object* v___x_1736_; 
v___x_1735_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default));
v___x_1736_ = lean_panic_fn_borrowed(v___x_1735_, v_msg_1734_);
return v___x_1736_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; 
v___x_1740_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__2));
v___x_1741_ = lean_unsigned_to_nat(13u);
v___x_1742_ = lean_unsigned_to_nat(227u);
v___x_1743_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__1));
v___x_1744_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__0));
v___x_1745_ = l_mkPanicMessageWithDecl(v___x_1744_, v___x_1743_, v___x_1742_, v___x_1741_, v___x_1740_);
return v___x_1745_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(lean_object* v_t_1746_, lean_object* v_k_1747_){
_start:
{
if (!lean_is_scalar(v_t_1746_))
{
lean_object* v_k_1748_; lean_object* v_v_1749_; lean_object* v_l_1750_; lean_object* v_r_1751_; uint8_t v___x_1752_; 
v_k_1748_ = lean_ctor_get(v_t_1746_, 1);
v_v_1749_ = lean_ctor_get(v_t_1746_, 2);
v_l_1750_ = lean_ctor_get(v_t_1746_, 3);
v_r_1751_ = lean_ctor_get(v_t_1746_, 4);
v___x_1752_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1747_, v_k_1748_);
switch(v___x_1752_)
{
case 0:
{
v_t_1746_ = v_l_1750_;
goto _start;
}
case 1:
{
lean_inc(v_v_1749_);
return v_v_1749_;
}
case 2:
{
v_t_1746_ = v_r_1751_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_1755_; lean_object* v___x_1756_; 
v___x_1755_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3);
v___x_1756_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2_spec__4(v___x_1755_);
return v___x_1756_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___boxed(lean_object* v_t_1757_, lean_object* v_k_1758_){
_start:
{
lean_object* v_res_1759_; 
v_res_1759_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_t_1757_, v_k_1758_);
lean_dec(v_k_1758_);
lean_dec(v_t_1757_);
return v_res_1759_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(lean_object* v___x_1760_, lean_object* v_args_1761_, uint8_t v___x_1762_, lean_object* v_derivedValMap_1763_, lean_object* v_x_1764_, lean_object* v_x_1765_){
_start:
{
if (!lean_is_scalar(v_x_1765_))
{
lean_object* v_head_1766_; lean_object* v_tail_1767_; lean_object* v_cinfo_1795_; lean_object* v_parents_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; uint8_t v___x_1799_; 
v_head_1766_ = lean_ctor_get(v_x_1765_, 0);
lean_inc(v_head_1766_);
v_tail_1767_ = lean_ctor_get(v_x_1765_, 1);
lean_inc(v_tail_1767_);
lean_dec_ref_known(v_x_1765_, 2);
v_cinfo_1795_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_1763_, v_head_1766_);
v_parents_1796_ = lean_ctor_get(v_cinfo_1795_, 0);
lean_inc_ref(v_parents_1796_);
lean_dec_ref(v_cinfo_1795_);
v___x_1797_ = lean_unsigned_to_nat(0u);
v___x_1798_ = lean_array_get_size(v_parents_1796_);
v___x_1799_ = lean_nat_dec_lt(v___x_1797_, v___x_1798_);
if (v___x_1799_ == 0)
{
lean_dec_ref(v_parents_1796_);
goto v___jp_1782_;
}
else
{
size_t v___x_1800_; size_t v___x_1801_; uint8_t v___x_1802_; 
v___x_1800_ = ((size_t)0ULL);
v___x_1801_ = lean_usize_of_nat(v___x_1798_);
v___x_1802_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_1764_, v_parents_1796_, v___x_1800_, v___x_1801_);
lean_dec_ref(v_parents_1796_);
if (v___x_1802_ == 0)
{
goto v___jp_1782_;
}
else
{
lean_object* v___x_1803_; 
v___x_1803_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1760_, v_args_1761_, v___x_1762_, v_head_1766_, v_derivedValMap_1763_, v_x_1764_);
lean_dec(v_head_1766_);
v_x_1764_ = v___x_1803_;
v_x_1765_ = v_tail_1767_;
goto _start;
}
}
v___jp_1768_:
{
lean_object* v_vars_1769_; lean_object* v_borrows_1770_; lean_object* v___x_1772_; uint8_t v_isShared_1773_; uint8_t v_isSharedCheck_1781_; 
v_vars_1769_ = lean_ctor_get(v_x_1764_, 0);
v_borrows_1770_ = lean_ctor_get(v_x_1764_, 1);
v_isSharedCheck_1781_ = !lean_is_exclusive(v_x_1764_);
if (v_isSharedCheck_1781_ == 0)
{
v___x_1772_ = v_x_1764_;
v_isShared_1773_ = v_isSharedCheck_1781_;
goto v_resetjp_1771_;
}
else
{
lean_inc(v_borrows_1770_);
lean_inc(v_vars_1769_);
lean_dec(v_x_1764_);
v___x_1772_ = lean_box(0);
v_isShared_1773_ = v_isSharedCheck_1781_;
goto v_resetjp_1771_;
}
v_resetjp_1771_:
{
lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1777_; 
v___x_1774_ = lean_box(0);
lean_inc(v_head_1766_);
v___x_1775_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_1770_, v_head_1766_, v___x_1774_);
if (v_isShared_1773_ == 0)
{
lean_ctor_set(v___x_1772_, 1, v___x_1775_);
v___x_1777_ = v___x_1772_;
goto v_reusejp_1776_;
}
else
{
lean_object* v_reuseFailAlloc_1780_; 
v_reuseFailAlloc_1780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1780_, 0, v_vars_1769_);
lean_ctor_set(v_reuseFailAlloc_1780_, 1, v___x_1775_);
v___x_1777_ = v_reuseFailAlloc_1780_;
goto v_reusejp_1776_;
}
v_reusejp_1776_:
{
lean_object* v___x_1778_; 
v___x_1778_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1760_, v_args_1761_, v___x_1762_, v_head_1766_, v_derivedValMap_1763_, v___x_1777_);
lean_dec(v_head_1766_);
v_x_1764_ = v___x_1778_;
v_x_1765_ = v_tail_1767_;
goto _start;
}
}
}
v___jp_1782_:
{
lean_object* v_vars_1783_; uint8_t v___x_1784_; 
v_vars_1783_ = lean_ctor_get(v___x_1760_, 0);
v___x_1784_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1783_, v_head_1766_);
if (v___x_1784_ == 0)
{
lean_object* v___x_1785_; lean_object* v___x_1786_; uint8_t v___x_1787_; 
v___x_1785_ = lean_unsigned_to_nat(0u);
v___x_1786_ = lean_array_get_size(v_args_1761_);
v___x_1787_ = lean_nat_dec_lt(v___x_1785_, v___x_1786_);
if (v___x_1787_ == 0)
{
goto v___jp_1768_;
}
else
{
if (v___x_1787_ == 0)
{
goto v___jp_1768_;
}
else
{
size_t v___x_1788_; size_t v___x_1789_; uint8_t v___x_1790_; 
v___x_1788_ = ((size_t)0ULL);
v___x_1789_ = lean_usize_of_nat(v___x_1786_);
v___x_1790_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(v_head_1766_, v_args_1761_, v___x_1788_, v___x_1789_);
if (v___x_1790_ == 0)
{
goto v___jp_1768_;
}
else
{
lean_object* v___x_1791_; 
v___x_1791_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1760_, v_args_1761_, v___x_1762_, v_head_1766_, v_derivedValMap_1763_, v_x_1764_);
lean_dec(v_head_1766_);
v_x_1764_ = v___x_1791_;
v_x_1765_ = v_tail_1767_;
goto _start;
}
}
}
}
else
{
if (v___x_1762_ == 0)
{
lean_object* v___x_1793_; 
v___x_1793_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1760_, v_args_1761_, v___x_1762_, v_head_1766_, v_derivedValMap_1763_, v_x_1764_);
lean_dec(v_head_1766_);
v_x_1764_ = v___x_1793_;
v_x_1765_ = v_tail_1767_;
goto _start;
}
else
{
goto v___jp_1768_;
}
}
}
}
else
{
return v_x_1764_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4(lean_object* v___x_1805_, lean_object* v_args_1806_, uint8_t v___x_1807_, lean_object* v_derivedValMap_1808_, lean_object* v_x_1809_, lean_object* v_x_1810_){
_start:
{
if (!lean_is_scalar(v_x_1810_))
{
lean_object* v_head_1811_; lean_object* v_tail_1812_; lean_object* v_cinfo_1840_; lean_object* v_parents_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; uint8_t v___x_1844_; 
v_head_1811_ = lean_ctor_get(v_x_1810_, 0);
lean_inc(v_head_1811_);
v_tail_1812_ = lean_ctor_get(v_x_1810_, 1);
lean_inc(v_tail_1812_);
lean_dec_ref_known(v_x_1810_, 2);
v_cinfo_1840_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_1808_, v_head_1811_);
v_parents_1841_ = lean_ctor_get(v_cinfo_1840_, 0);
lean_inc_ref(v_parents_1841_);
lean_dec_ref(v_cinfo_1840_);
v___x_1842_ = lean_unsigned_to_nat(0u);
v___x_1843_ = lean_array_get_size(v_parents_1841_);
v___x_1844_ = lean_nat_dec_lt(v___x_1842_, v___x_1843_);
if (v___x_1844_ == 0)
{
lean_dec_ref(v_parents_1841_);
goto v___jp_1827_;
}
else
{
size_t v___x_1845_; size_t v___x_1846_; uint8_t v___x_1847_; 
v___x_1845_ = ((size_t)0ULL);
v___x_1846_ = lean_usize_of_nat(v___x_1843_);
v___x_1847_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_1809_, v_parents_1841_, v___x_1845_, v___x_1846_);
lean_dec_ref(v_parents_1841_);
if (v___x_1847_ == 0)
{
goto v___jp_1827_;
}
else
{
lean_object* v___x_1848_; lean_object* v___x_1849_; 
v___x_1848_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1805_, v_args_1806_, v___x_1807_, v_head_1811_, v_derivedValMap_1808_, v_x_1809_);
lean_dec(v_head_1811_);
v___x_1849_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1805_, v_args_1806_, v___x_1807_, v_derivedValMap_1808_, v___x_1848_, v_tail_1812_);
return v___x_1849_;
}
}
v___jp_1813_:
{
lean_object* v_vars_1814_; lean_object* v_borrows_1815_; lean_object* v___x_1817_; uint8_t v_isShared_1818_; uint8_t v_isSharedCheck_1826_; 
v_vars_1814_ = lean_ctor_get(v_x_1809_, 0);
v_borrows_1815_ = lean_ctor_get(v_x_1809_, 1);
v_isSharedCheck_1826_ = !lean_is_exclusive(v_x_1809_);
if (v_isSharedCheck_1826_ == 0)
{
v___x_1817_ = v_x_1809_;
v_isShared_1818_ = v_isSharedCheck_1826_;
goto v_resetjp_1816_;
}
else
{
lean_inc(v_borrows_1815_);
lean_inc(v_vars_1814_);
lean_dec(v_x_1809_);
v___x_1817_ = lean_box(0);
v_isShared_1818_ = v_isSharedCheck_1826_;
goto v_resetjp_1816_;
}
v_resetjp_1816_:
{
lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1822_; 
v___x_1819_ = lean_box(0);
lean_inc(v_head_1811_);
v___x_1820_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_1815_, v_head_1811_, v___x_1819_);
if (v_isShared_1818_ == 0)
{
lean_ctor_set(v___x_1817_, 1, v___x_1820_);
v___x_1822_ = v___x_1817_;
goto v_reusejp_1821_;
}
else
{
lean_object* v_reuseFailAlloc_1825_; 
v_reuseFailAlloc_1825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1825_, 0, v_vars_1814_);
lean_ctor_set(v_reuseFailAlloc_1825_, 1, v___x_1820_);
v___x_1822_ = v_reuseFailAlloc_1825_;
goto v_reusejp_1821_;
}
v_reusejp_1821_:
{
lean_object* v___x_1823_; lean_object* v___x_1824_; 
v___x_1823_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1805_, v_args_1806_, v___x_1807_, v_head_1811_, v_derivedValMap_1808_, v___x_1822_);
lean_dec(v_head_1811_);
v___x_1824_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1805_, v_args_1806_, v___x_1807_, v_derivedValMap_1808_, v___x_1823_, v_tail_1812_);
return v___x_1824_;
}
}
}
v___jp_1827_:
{
lean_object* v_vars_1828_; uint8_t v___x_1829_; 
v_vars_1828_ = lean_ctor_get(v___x_1805_, 0);
v___x_1829_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1828_, v_head_1811_);
if (v___x_1829_ == 0)
{
lean_object* v___x_1830_; lean_object* v___x_1831_; uint8_t v___x_1832_; 
v___x_1830_ = lean_unsigned_to_nat(0u);
v___x_1831_ = lean_array_get_size(v_args_1806_);
v___x_1832_ = lean_nat_dec_lt(v___x_1830_, v___x_1831_);
if (v___x_1832_ == 0)
{
goto v___jp_1813_;
}
else
{
if (v___x_1832_ == 0)
{
goto v___jp_1813_;
}
else
{
size_t v___x_1833_; size_t v___x_1834_; uint8_t v___x_1835_; 
v___x_1833_ = ((size_t)0ULL);
v___x_1834_ = lean_usize_of_nat(v___x_1831_);
v___x_1835_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(v_head_1811_, v_args_1806_, v___x_1833_, v___x_1834_);
if (v___x_1835_ == 0)
{
goto v___jp_1813_;
}
else
{
lean_object* v___x_1836_; lean_object* v___x_1837_; 
v___x_1836_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1805_, v_args_1806_, v___x_1807_, v_head_1811_, v_derivedValMap_1808_, v_x_1809_);
lean_dec(v_head_1811_);
v___x_1837_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1805_, v_args_1806_, v___x_1807_, v_derivedValMap_1808_, v___x_1836_, v_tail_1812_);
return v___x_1837_;
}
}
}
}
else
{
if (v___x_1807_ == 0)
{
lean_object* v___x_1838_; lean_object* v___x_1839_; 
v___x_1838_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1805_, v_args_1806_, v___x_1807_, v_head_1811_, v_derivedValMap_1808_, v_x_1809_);
lean_dec(v_head_1811_);
v___x_1839_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1805_, v_args_1806_, v___x_1807_, v_derivedValMap_1808_, v___x_1838_, v_tail_1812_);
return v___x_1839_;
}
else
{
goto v___jp_1813_;
}
}
}
}
else
{
return v_x_1809_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(lean_object* v___x_1850_, lean_object* v_args_1851_, uint8_t v___x_1852_, lean_object* v_fvarId_1853_, lean_object* v_derivedValMap_1854_, lean_object* v_liveVars_1855_){
_start:
{
lean_object* v___x_1856_; 
v___x_1856_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_derivedValMap_1854_, v_fvarId_1853_);
if (lean_obj_tag(v___x_1856_) == 1)
{
lean_object* v_val_1857_; lean_object* v_children_1858_; lean_object* v___x_1859_; 
v_val_1857_ = lean_ctor_get(v___x_1856_, 0);
lean_inc(v_val_1857_);
lean_dec_ref_known(v___x_1856_, 1);
v_children_1858_ = lean_ctor_get(v_val_1857_, 1);
lean_inc(v_children_1858_);
lean_dec(v_val_1857_);
v___x_1859_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4(v___x_1850_, v_args_1851_, v___x_1852_, v_derivedValMap_1854_, v_liveVars_1855_, v_children_1858_);
return v___x_1859_;
}
else
{
lean_dec(v___x_1856_);
return v_liveVars_1855_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1___boxed(lean_object* v___x_1860_, lean_object* v_args_1861_, lean_object* v___x_1862_, lean_object* v_fvarId_1863_, lean_object* v_derivedValMap_1864_, lean_object* v_liveVars_1865_){
_start:
{
uint8_t v___x_1738__boxed_1866_; lean_object* v_res_1867_; 
v___x_1738__boxed_1866_ = lean_unbox(v___x_1862_);
v_res_1867_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1860_, v_args_1861_, v___x_1738__boxed_1866_, v_fvarId_1863_, v_derivedValMap_1864_, v_liveVars_1865_);
lean_dec(v_derivedValMap_1864_);
lean_dec(v_fvarId_1863_);
lean_dec_ref(v_args_1861_);
lean_dec_ref(v___x_1860_);
return v_res_1867_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7___boxed(lean_object* v___x_1868_, lean_object* v_args_1869_, lean_object* v___x_1870_, lean_object* v_derivedValMap_1871_, lean_object* v_x_1872_, lean_object* v_x_1873_){
_start:
{
uint8_t v___x_1743__boxed_1874_; lean_object* v_res_1875_; 
v___x_1743__boxed_1874_ = lean_unbox(v___x_1870_);
v_res_1875_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1868_, v_args_1869_, v___x_1743__boxed_1874_, v_derivedValMap_1871_, v_x_1872_, v_x_1873_);
lean_dec(v_derivedValMap_1871_);
lean_dec_ref(v_args_1869_);
lean_dec_ref(v___x_1868_);
return v_res_1875_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4___boxed(lean_object* v___x_1876_, lean_object* v_args_1877_, lean_object* v___x_1878_, lean_object* v_derivedValMap_1879_, lean_object* v_x_1880_, lean_object* v_x_1881_){
_start:
{
uint8_t v___x_1775__boxed_1882_; lean_object* v_res_1883_; 
v___x_1775__boxed_1882_ = lean_unbox(v___x_1878_);
v_res_1883_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4(v___x_1876_, v_args_1877_, v___x_1775__boxed_1882_, v_derivedValMap_1879_, v_x_1880_, v_x_1881_);
lean_dec(v_derivedValMap_1879_);
lean_dec_ref(v_args_1877_);
lean_dec_ref(v___x_1876_);
return v_res_1883_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(lean_object* v_args_1884_, lean_object* v_fvarId_1885_, lean_object* v_a_1886_, lean_object* v_a_1887_){
_start:
{
lean_object* v___x_1889_; lean_object* v_vars_1890_; uint8_t v___x_1891_; 
v___x_1889_ = lean_st_ref_get(v_a_1887_);
v_vars_1890_ = lean_ctor_get(v___x_1889_, 0);
lean_inc_ref(v_vars_1890_);
lean_dec(v___x_1889_);
v___x_1891_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1890_, v_fvarId_1885_);
lean_dec_ref(v_vars_1890_);
if (v___x_1891_ == 0)
{
lean_object* v_derivedValMap_1892_; lean_object* v___x_1893_; lean_object* v_vars_1894_; lean_object* v_borrows_1895_; lean_object* v___x_1897_; uint8_t v_isShared_1898_; uint8_t v_isSharedCheck_1909_; 
v_derivedValMap_1892_ = lean_ctor_get(v_a_1886_, 2);
v___x_1893_ = lean_st_ref_take(v_a_1887_);
v_vars_1894_ = lean_ctor_get(v___x_1893_, 0);
v_borrows_1895_ = lean_ctor_get(v___x_1893_, 1);
v_isSharedCheck_1909_ = !lean_is_exclusive(v___x_1893_);
if (v_isSharedCheck_1909_ == 0)
{
v___x_1897_ = v___x_1893_;
v_isShared_1898_ = v_isSharedCheck_1909_;
goto v_resetjp_1896_;
}
else
{
lean_inc(v_borrows_1895_);
lean_inc(v_vars_1894_);
lean_dec(v___x_1893_);
v___x_1897_ = lean_box(0);
v_isShared_1898_ = v_isSharedCheck_1909_;
goto v_resetjp_1896_;
}
v_resetjp_1896_:
{
lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1902_; 
v___x_1899_ = lean_box(0);
lean_inc(v_fvarId_1885_);
v___x_1900_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_vars_1894_, v_fvarId_1885_, v___x_1899_);
if (v_isShared_1898_ == 0)
{
lean_ctor_set(v___x_1897_, 0, v___x_1900_);
v___x_1902_ = v___x_1897_;
goto v_reusejp_1901_;
}
else
{
lean_object* v_reuseFailAlloc_1908_; 
v_reuseFailAlloc_1908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1908_, 0, v___x_1900_);
lean_ctor_set(v_reuseFailAlloc_1908_, 1, v_borrows_1895_);
v___x_1902_ = v_reuseFailAlloc_1908_;
goto v_reusejp_1901_;
}
v_reusejp_1901_:
{
lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; 
v___x_1903_ = lean_st_ref_put(v_a_1887_, v___x_1902_);
v___x_1904_ = lean_st_ref_take(v_a_1887_);
lean_inc(v___x_1904_);
v___x_1905_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1904_, v_args_1884_, v___x_1891_, v_fvarId_1885_, v_derivedValMap_1892_, v___x_1904_);
lean_dec(v_fvarId_1885_);
lean_dec(v___x_1904_);
v___x_1906_ = lean_st_ref_put(v_a_1887_, v___x_1905_);
v___x_1907_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1907_, 0, v___x_1899_);
return v___x_1907_;
}
}
}
else
{
lean_object* v___x_1910_; lean_object* v___x_1911_; 
lean_dec(v_fvarId_1885_);
v___x_1910_ = lean_box(0);
v___x_1911_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1911_, 0, v___x_1910_);
return v___x_1911_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg___boxed(lean_object* v_args_1912_, lean_object* v_fvarId_1913_, lean_object* v_a_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_){
_start:
{
lean_object* v_res_1917_; 
v_res_1917_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(v_args_1912_, v_fvarId_1913_, v_a_1914_, v_a_1915_);
lean_dec(v_a_1915_);
lean_dec_ref(v_a_1914_);
lean_dec_ref(v_args_1912_);
return v_res_1917_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2(lean_object* v_args_1918_, lean_object* v_as_1919_, size_t v_i_1920_, size_t v_stop_1921_, lean_object* v_b_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_){
_start:
{
lean_object* v_a_1931_; uint8_t v___x_1935_; 
v___x_1935_ = lean_usize_dec_eq(v_i_1920_, v_stop_1921_);
if (v___x_1935_ == 0)
{
lean_object* v___x_1936_; 
v___x_1936_ = lean_array_uget_borrowed(v_as_1919_, v_i_1920_);
if (!lean_is_scalar(v___x_1936_))
{
lean_object* v_fvarId_1938_; lean_object* v___x_1939_; 
v_fvarId_1938_ = lean_ctor_get(v___x_1936_, 0);
lean_inc(v_fvarId_1938_);
v___x_1939_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(v_args_1918_, v_fvarId_1938_, v___y_1923_, v___y_1924_);
if (lean_ptr_tag(v___x_1939_) == 0)
{
lean_object* v_a_1940_; 
v_a_1940_ = lean_ctor_get(v___x_1939_, 0);
lean_inc(v_a_1940_);
lean_dec_ref_known(v___x_1939_, 1);
v_a_1931_ = v_a_1940_;
goto v___jp_1930_;
}
else
{
return v___x_1939_;
}
}
else
{
lean_object* v___x_1937_; 
v___x_1937_ = lean_box(0);
v_a_1931_ = v___x_1937_;
goto v___jp_1930_;
}
}
else
{
lean_object* v___x_1941_; 
v___x_1941_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1941_, 0, v_b_1922_);
return v___x_1941_;
}
v___jp_1930_:
{
size_t v___x_1932_; size_t v___x_1933_; 
v___x_1932_ = ((size_t)1ULL);
v___x_1933_ = lean_usize_add(v_i_1920_, v___x_1932_);
v_i_1920_ = v___x_1933_;
v_b_1922_ = v_a_1931_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2___boxed(lean_object* v_args_1942_, lean_object* v_as_1943_, lean_object* v_i_1944_, lean_object* v_stop_1945_, lean_object* v_b_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_){
_start:
{
size_t v_i_boxed_1954_; size_t v_stop_boxed_1955_; lean_object* v_res_1956_; 
v_i_boxed_1954_ = lean_unbox_usize(v_i_1944_);
lean_dec(v_i_1944_);
v_stop_boxed_1955_ = lean_unbox_usize(v_stop_1945_);
lean_dec(v_stop_1945_);
v_res_1956_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2(v_args_1942_, v_as_1943_, v_i_boxed_1954_, v_stop_boxed_1955_, v_b_1946_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_);
lean_dec(v___y_1952_);
lean_dec_ref(v___y_1951_);
lean_dec(v___y_1950_);
lean_dec_ref(v___y_1949_);
lean_dec(v___y_1948_);
lean_dec_ref(v___y_1947_);
lean_dec_ref(v_as_1943_);
lean_dec_ref(v_args_1942_);
return v_res_1956_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(lean_object* v_args_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_){
_start:
{
lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; uint8_t v___x_1968_; 
v___x_1965_ = lean_unsigned_to_nat(0u);
v___x_1966_ = lean_array_get_size(v_args_1957_);
v___x_1967_ = lean_box(0);
v___x_1968_ = lean_nat_dec_lt(v___x_1965_, v___x_1966_);
if (v___x_1968_ == 0)
{
lean_object* v___x_1969_; 
v___x_1969_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1969_, 0, v___x_1967_);
return v___x_1969_;
}
else
{
size_t v___x_1970_; size_t v___x_1971_; lean_object* v___x_1972_; 
v___x_1970_ = ((size_t)0ULL);
v___x_1971_ = lean_usize_of_nat(v___x_1966_);
v___x_1972_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2(v_args_1957_, v_args_1957_, v___x_1970_, v___x_1971_, v___x_1967_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_);
return v___x_1972_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs___boxed(lean_object* v_args_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_){
_start:
{
lean_object* v_res_1981_; 
v_res_1981_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_1973_, v_a_1974_, v_a_1975_, v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_);
lean_dec(v_a_1979_);
lean_dec_ref(v_a_1978_);
lean_dec(v_a_1977_);
lean_dec_ref(v_a_1976_);
lean_dec(v_a_1975_);
lean_dec_ref(v_a_1974_);
lean_dec_ref(v_args_1973_);
return v_res_1981_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1(lean_object* v_args_1982_, lean_object* v_fvarId_1983_, lean_object* v_a_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_){
_start:
{
lean_object* v___x_1991_; 
v___x_1991_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(v_args_1982_, v_fvarId_1983_, v_a_1984_, v_a_1985_);
return v___x_1991_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___boxed(lean_object* v_args_1992_, lean_object* v_fvarId_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_, lean_object* v_a_1997_, lean_object* v_a_1998_, lean_object* v_a_1999_, lean_object* v_a_2000_){
_start:
{
lean_object* v_res_2001_; 
v_res_2001_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1(v_args_1992_, v_fvarId_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_, v_a_1999_);
lean_dec(v_a_1999_);
lean_dec_ref(v_a_1998_);
lean_dec(v_a_1997_);
lean_dec_ref(v_a_1996_);
lean_dec(v_a_1995_);
lean_dec_ref(v_a_1994_);
lean_dec_ref(v_args_1992_);
return v_res_2001_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0(void){
_start:
{
lean_object* v___x_2002_; 
v___x_2002_ = l_instMonadEIO___redArg();
return v___x_2002_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1(lean_object* v_msg_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_, lean_object* v___y_2011_, lean_object* v___y_2012_, lean_object* v___y_2013_){
_start:
{
lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v_toApplicative_2017_; lean_object* v___x_2019_; uint8_t v_isShared_2020_; uint8_t v_isSharedCheck_2080_; 
v___x_2015_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0);
v___x_2016_ = l_StateRefT_x27_instMonad___redArg(v___x_2015_);
v_toApplicative_2017_ = lean_ctor_get(v___x_2016_, 0);
v_isSharedCheck_2080_ = !lean_is_exclusive(v___x_2016_);
if (v_isSharedCheck_2080_ == 0)
{
lean_object* v_unused_2081_; 
v_unused_2081_ = lean_ctor_get(v___x_2016_, 1);
lean_dec(v_unused_2081_);
v___x_2019_ = v___x_2016_;
v_isShared_2020_ = v_isSharedCheck_2080_;
goto v_resetjp_2018_;
}
else
{
lean_inc(v_toApplicative_2017_);
lean_dec(v___x_2016_);
v___x_2019_ = lean_box(0);
v_isShared_2020_ = v_isSharedCheck_2080_;
goto v_resetjp_2018_;
}
v_resetjp_2018_:
{
lean_object* v_toFunctor_2021_; lean_object* v_toSeq_2022_; lean_object* v_toSeqLeft_2023_; lean_object* v_toSeqRight_2024_; lean_object* v___x_2026_; uint8_t v_isShared_2027_; uint8_t v_isSharedCheck_2078_; 
v_toFunctor_2021_ = lean_ctor_get(v_toApplicative_2017_, 0);
v_toSeq_2022_ = lean_ctor_get(v_toApplicative_2017_, 2);
v_toSeqLeft_2023_ = lean_ctor_get(v_toApplicative_2017_, 3);
v_toSeqRight_2024_ = lean_ctor_get(v_toApplicative_2017_, 4);
v_isSharedCheck_2078_ = !lean_is_exclusive(v_toApplicative_2017_);
if (v_isSharedCheck_2078_ == 0)
{
lean_object* v_unused_2079_; 
v_unused_2079_ = lean_ctor_get(v_toApplicative_2017_, 1);
lean_dec(v_unused_2079_);
v___x_2026_ = v_toApplicative_2017_;
v_isShared_2027_ = v_isSharedCheck_2078_;
goto v_resetjp_2025_;
}
else
{
lean_inc(v_toSeqRight_2024_);
lean_inc(v_toSeqLeft_2023_);
lean_inc(v_toSeq_2022_);
lean_inc(v_toFunctor_2021_);
lean_dec(v_toApplicative_2017_);
v___x_2026_ = lean_box(0);
v_isShared_2027_ = v_isSharedCheck_2078_;
goto v_resetjp_2025_;
}
v_resetjp_2025_:
{
lean_object* v___f_2028_; lean_object* v___f_2029_; lean_object* v___f_2030_; lean_object* v___f_2031_; lean_object* v___x_2032_; lean_object* v___f_2033_; lean_object* v___f_2034_; lean_object* v___f_2035_; lean_object* v___x_2037_; 
v___f_2028_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__1));
v___f_2029_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__2));
lean_inc_ref(v_toFunctor_2021_);
v___f_2030_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2030_, 0, v_toFunctor_2021_);
v___f_2031_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2031_, 0, v_toFunctor_2021_);
v___x_2032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2032_, 0, v___f_2030_);
lean_ctor_set(v___x_2032_, 1, v___f_2031_);
v___f_2033_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2033_, 0, v_toSeqRight_2024_);
v___f_2034_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2034_, 0, v_toSeqLeft_2023_);
v___f_2035_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2035_, 0, v_toSeq_2022_);
if (v_isShared_2027_ == 0)
{
lean_ctor_set(v___x_2026_, 4, v___f_2033_);
lean_ctor_set(v___x_2026_, 3, v___f_2034_);
lean_ctor_set(v___x_2026_, 2, v___f_2035_);
lean_ctor_set(v___x_2026_, 1, v___f_2028_);
lean_ctor_set(v___x_2026_, 0, v___x_2032_);
v___x_2037_ = v___x_2026_;
goto v_reusejp_2036_;
}
else
{
lean_object* v_reuseFailAlloc_2077_; 
v_reuseFailAlloc_2077_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2077_, 0, v___x_2032_);
lean_ctor_set(v_reuseFailAlloc_2077_, 1, v___f_2028_);
lean_ctor_set(v_reuseFailAlloc_2077_, 2, v___f_2035_);
lean_ctor_set(v_reuseFailAlloc_2077_, 3, v___f_2034_);
lean_ctor_set(v_reuseFailAlloc_2077_, 4, v___f_2033_);
v___x_2037_ = v_reuseFailAlloc_2077_;
goto v_reusejp_2036_;
}
v_reusejp_2036_:
{
lean_object* v___x_2039_; 
if (v_isShared_2020_ == 0)
{
lean_ctor_set(v___x_2019_, 1, v___f_2029_);
lean_ctor_set(v___x_2019_, 0, v___x_2037_);
v___x_2039_ = v___x_2019_;
goto v_reusejp_2038_;
}
else
{
lean_object* v_reuseFailAlloc_2076_; 
v_reuseFailAlloc_2076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2076_, 0, v___x_2037_);
lean_ctor_set(v_reuseFailAlloc_2076_, 1, v___f_2029_);
v___x_2039_ = v_reuseFailAlloc_2076_;
goto v_reusejp_2038_;
}
v_reusejp_2038_:
{
lean_object* v___x_2040_; lean_object* v_toApplicative_2041_; lean_object* v___x_2043_; uint8_t v_isShared_2044_; uint8_t v_isSharedCheck_2074_; 
v___x_2040_ = l_StateRefT_x27_instMonad___redArg(v___x_2039_);
v_toApplicative_2041_ = lean_ctor_get(v___x_2040_, 0);
v_isSharedCheck_2074_ = !lean_is_exclusive(v___x_2040_);
if (v_isSharedCheck_2074_ == 0)
{
lean_object* v_unused_2075_; 
v_unused_2075_ = lean_ctor_get(v___x_2040_, 1);
lean_dec(v_unused_2075_);
v___x_2043_ = v___x_2040_;
v_isShared_2044_ = v_isSharedCheck_2074_;
goto v_resetjp_2042_;
}
else
{
lean_inc(v_toApplicative_2041_);
lean_dec(v___x_2040_);
v___x_2043_ = lean_box(0);
v_isShared_2044_ = v_isSharedCheck_2074_;
goto v_resetjp_2042_;
}
v_resetjp_2042_:
{
lean_object* v_toFunctor_2045_; lean_object* v_toSeq_2046_; lean_object* v_toSeqLeft_2047_; lean_object* v_toSeqRight_2048_; lean_object* v___x_2050_; uint8_t v_isShared_2051_; uint8_t v_isSharedCheck_2072_; 
v_toFunctor_2045_ = lean_ctor_get(v_toApplicative_2041_, 0);
v_toSeq_2046_ = lean_ctor_get(v_toApplicative_2041_, 2);
v_toSeqLeft_2047_ = lean_ctor_get(v_toApplicative_2041_, 3);
v_toSeqRight_2048_ = lean_ctor_get(v_toApplicative_2041_, 4);
v_isSharedCheck_2072_ = !lean_is_exclusive(v_toApplicative_2041_);
if (v_isSharedCheck_2072_ == 0)
{
lean_object* v_unused_2073_; 
v_unused_2073_ = lean_ctor_get(v_toApplicative_2041_, 1);
lean_dec(v_unused_2073_);
v___x_2050_ = v_toApplicative_2041_;
v_isShared_2051_ = v_isSharedCheck_2072_;
goto v_resetjp_2049_;
}
else
{
lean_inc(v_toSeqRight_2048_);
lean_inc(v_toSeqLeft_2047_);
lean_inc(v_toSeq_2046_);
lean_inc(v_toFunctor_2045_);
lean_dec(v_toApplicative_2041_);
v___x_2050_ = lean_box(0);
v_isShared_2051_ = v_isSharedCheck_2072_;
goto v_resetjp_2049_;
}
v_resetjp_2049_:
{
lean_object* v___f_2052_; lean_object* v___f_2053_; lean_object* v___f_2054_; lean_object* v___f_2055_; lean_object* v___x_2056_; lean_object* v___f_2057_; lean_object* v___f_2058_; lean_object* v___f_2059_; lean_object* v___x_2061_; 
v___f_2052_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__3));
v___f_2053_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__4));
lean_inc_ref(v_toFunctor_2045_);
v___f_2054_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2054_, 0, v_toFunctor_2045_);
v___f_2055_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2055_, 0, v_toFunctor_2045_);
v___x_2056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2056_, 0, v___f_2054_);
lean_ctor_set(v___x_2056_, 1, v___f_2055_);
v___f_2057_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2057_, 0, v_toSeqRight_2048_);
v___f_2058_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2058_, 0, v_toSeqLeft_2047_);
v___f_2059_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2059_, 0, v_toSeq_2046_);
if (v_isShared_2051_ == 0)
{
lean_ctor_set(v___x_2050_, 4, v___f_2057_);
lean_ctor_set(v___x_2050_, 3, v___f_2058_);
lean_ctor_set(v___x_2050_, 2, v___f_2059_);
lean_ctor_set(v___x_2050_, 1, v___f_2052_);
lean_ctor_set(v___x_2050_, 0, v___x_2056_);
v___x_2061_ = v___x_2050_;
goto v_reusejp_2060_;
}
else
{
lean_object* v_reuseFailAlloc_2071_; 
v_reuseFailAlloc_2071_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2071_, 0, v___x_2056_);
lean_ctor_set(v_reuseFailAlloc_2071_, 1, v___f_2052_);
lean_ctor_set(v_reuseFailAlloc_2071_, 2, v___f_2059_);
lean_ctor_set(v_reuseFailAlloc_2071_, 3, v___f_2058_);
lean_ctor_set(v_reuseFailAlloc_2071_, 4, v___f_2057_);
v___x_2061_ = v_reuseFailAlloc_2071_;
goto v_reusejp_2060_;
}
v_reusejp_2060_:
{
lean_object* v___x_2063_; 
if (v_isShared_2044_ == 0)
{
lean_ctor_set(v___x_2043_, 1, v___f_2053_);
lean_ctor_set(v___x_2043_, 0, v___x_2061_);
v___x_2063_ = v___x_2043_;
goto v_reusejp_2062_;
}
else
{
lean_object* v_reuseFailAlloc_2070_; 
v_reuseFailAlloc_2070_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2070_, 0, v___x_2061_);
lean_ctor_set(v_reuseFailAlloc_2070_, 1, v___f_2053_);
v___x_2063_ = v_reuseFailAlloc_2070_;
goto v_reusejp_2062_;
}
v_reusejp_2062_:
{
lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___f_2067_; lean_object* v___x_900__overap_2068_; lean_object* v___x_2069_; 
v___x_2064_ = l_StateRefT_x27_instMonad___redArg(v___x_2063_);
v___x_2065_ = lean_box(0);
v___x_2066_ = l_instInhabitedOfMonad___redArg(v___x_2064_, v___x_2065_);
v___f_2067_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2067_, 0, v___x_2066_);
v___x_900__overap_2068_ = lean_panic_fn_borrowed(v___f_2067_, v_msg_2007_);
lean_dec_ref(v___f_2067_);
lean_inc(v___y_2013_);
lean_inc_ref(v___y_2012_);
lean_inc(v___y_2011_);
lean_inc_ref(v___y_2010_);
lean_inc(v___y_2009_);
lean_inc_ref(v___y_2008_);
v___x_2069_ = lean_apply_7(v___x_900__overap_2068_, v___y_2008_, v___y_2009_, v___y_2010_, v___y_2011_, v___y_2012_, v___y_2013_, lean_box(0));
return v___x_2069_;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___boxed(lean_object* v_msg_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_){
_start:
{
lean_object* v_res_2090_; 
v_res_2090_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1(v_msg_2082_, v___y_2083_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_, v___y_2088_);
lean_dec(v___y_2088_);
lean_dec_ref(v___y_2087_);
lean_dec(v___y_2086_);
lean_dec_ref(v___y_2085_);
lean_dec(v___y_2084_);
lean_dec_ref(v___y_2083_);
return v_res_2090_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(lean_object* v___x_2091_, uint8_t v___x_2092_, lean_object* v_derivedValMap_2093_, lean_object* v_x_2094_, lean_object* v_x_2095_){
_start:
{
if (!lean_is_scalar(v_x_2095_))
{
lean_object* v_head_2096_; lean_object* v_tail_2097_; lean_object* v_cinfo_2117_; lean_object* v_parents_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; uint8_t v___x_2121_; 
v_head_2096_ = lean_ctor_get(v_x_2095_, 0);
lean_inc(v_head_2096_);
v_tail_2097_ = lean_ctor_get(v_x_2095_, 1);
lean_inc(v_tail_2097_);
lean_dec_ref_known(v_x_2095_, 2);
v_cinfo_2117_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2093_, v_head_2096_);
v_parents_2118_ = lean_ctor_get(v_cinfo_2117_, 0);
lean_inc_ref(v_parents_2118_);
lean_dec_ref(v_cinfo_2117_);
v___x_2119_ = lean_unsigned_to_nat(0u);
v___x_2120_ = lean_array_get_size(v_parents_2118_);
v___x_2121_ = lean_nat_dec_lt(v___x_2119_, v___x_2120_);
if (v___x_2121_ == 0)
{
lean_dec_ref(v_parents_2118_);
goto v___jp_2112_;
}
else
{
size_t v___x_2122_; size_t v___x_2123_; uint8_t v___x_2124_; 
v___x_2122_ = ((size_t)0ULL);
v___x_2123_ = lean_usize_of_nat(v___x_2120_);
v___x_2124_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2094_, v_parents_2118_, v___x_2122_, v___x_2123_);
lean_dec_ref(v_parents_2118_);
if (v___x_2124_ == 0)
{
goto v___jp_2112_;
}
else
{
lean_object* v___x_2125_; 
v___x_2125_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2091_, v___x_2092_, v_head_2096_, v_derivedValMap_2093_, v_x_2094_);
lean_dec(v_head_2096_);
v_x_2094_ = v___x_2125_;
v_x_2095_ = v_tail_2097_;
goto _start;
}
}
v___jp_2098_:
{
lean_object* v_vars_2099_; lean_object* v_borrows_2100_; lean_object* v___x_2102_; uint8_t v_isShared_2103_; uint8_t v_isSharedCheck_2111_; 
v_vars_2099_ = lean_ctor_get(v_x_2094_, 0);
v_borrows_2100_ = lean_ctor_get(v_x_2094_, 1);
v_isSharedCheck_2111_ = !lean_is_exclusive(v_x_2094_);
if (v_isSharedCheck_2111_ == 0)
{
v___x_2102_ = v_x_2094_;
v_isShared_2103_ = v_isSharedCheck_2111_;
goto v_resetjp_2101_;
}
else
{
lean_inc(v_borrows_2100_);
lean_inc(v_vars_2099_);
lean_dec(v_x_2094_);
v___x_2102_ = lean_box(0);
v_isShared_2103_ = v_isSharedCheck_2111_;
goto v_resetjp_2101_;
}
v_resetjp_2101_:
{
lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2107_; 
v___x_2104_ = lean_box(0);
lean_inc(v_head_2096_);
v___x_2105_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2100_, v_head_2096_, v___x_2104_);
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 1, v___x_2105_);
v___x_2107_ = v___x_2102_;
goto v_reusejp_2106_;
}
else
{
lean_object* v_reuseFailAlloc_2110_; 
v_reuseFailAlloc_2110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2110_, 0, v_vars_2099_);
lean_ctor_set(v_reuseFailAlloc_2110_, 1, v___x_2105_);
v___x_2107_ = v_reuseFailAlloc_2110_;
goto v_reusejp_2106_;
}
v_reusejp_2106_:
{
lean_object* v___x_2108_; 
v___x_2108_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2091_, v___x_2092_, v_head_2096_, v_derivedValMap_2093_, v___x_2107_);
lean_dec(v_head_2096_);
v_x_2094_ = v___x_2108_;
v_x_2095_ = v_tail_2097_;
goto _start;
}
}
}
v___jp_2112_:
{
lean_object* v_vars_2113_; uint8_t v___x_2114_; 
v_vars_2113_ = lean_ctor_get(v___x_2091_, 0);
v___x_2114_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2113_, v_head_2096_);
if (v___x_2114_ == 0)
{
goto v___jp_2098_;
}
else
{
if (v___x_2092_ == 0)
{
lean_object* v___x_2115_; 
v___x_2115_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2091_, v___x_2092_, v_head_2096_, v_derivedValMap_2093_, v_x_2094_);
lean_dec(v_head_2096_);
v_x_2094_ = v___x_2115_;
v_x_2095_ = v_tail_2097_;
goto _start;
}
else
{
goto v___jp_2098_;
}
}
}
}
else
{
return v_x_2094_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2(lean_object* v___x_2127_, uint8_t v___x_2128_, lean_object* v_derivedValMap_2129_, lean_object* v_x_2130_, lean_object* v_x_2131_){
_start:
{
if (!lean_is_scalar(v_x_2131_))
{
lean_object* v_head_2132_; lean_object* v_tail_2133_; lean_object* v_cinfo_2153_; lean_object* v_parents_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; uint8_t v___x_2157_; 
v_head_2132_ = lean_ctor_get(v_x_2131_, 0);
lean_inc(v_head_2132_);
v_tail_2133_ = lean_ctor_get(v_x_2131_, 1);
lean_inc(v_tail_2133_);
lean_dec_ref_known(v_x_2131_, 2);
v_cinfo_2153_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2129_, v_head_2132_);
v_parents_2154_ = lean_ctor_get(v_cinfo_2153_, 0);
lean_inc_ref(v_parents_2154_);
lean_dec_ref(v_cinfo_2153_);
v___x_2155_ = lean_unsigned_to_nat(0u);
v___x_2156_ = lean_array_get_size(v_parents_2154_);
v___x_2157_ = lean_nat_dec_lt(v___x_2155_, v___x_2156_);
if (v___x_2157_ == 0)
{
lean_dec_ref(v_parents_2154_);
goto v___jp_2148_;
}
else
{
size_t v___x_2158_; size_t v___x_2159_; uint8_t v___x_2160_; 
v___x_2158_ = ((size_t)0ULL);
v___x_2159_ = lean_usize_of_nat(v___x_2156_);
v___x_2160_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2130_, v_parents_2154_, v___x_2158_, v___x_2159_);
lean_dec_ref(v_parents_2154_);
if (v___x_2160_ == 0)
{
goto v___jp_2148_;
}
else
{
lean_object* v___x_2161_; lean_object* v___x_2162_; 
v___x_2161_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2127_, v___x_2128_, v_head_2132_, v_derivedValMap_2129_, v_x_2130_);
lean_dec(v_head_2132_);
v___x_2162_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2127_, v___x_2128_, v_derivedValMap_2129_, v___x_2161_, v_tail_2133_);
return v___x_2162_;
}
}
v___jp_2134_:
{
lean_object* v_vars_2135_; lean_object* v_borrows_2136_; lean_object* v___x_2138_; uint8_t v_isShared_2139_; uint8_t v_isSharedCheck_2147_; 
v_vars_2135_ = lean_ctor_get(v_x_2130_, 0);
v_borrows_2136_ = lean_ctor_get(v_x_2130_, 1);
v_isSharedCheck_2147_ = !lean_is_exclusive(v_x_2130_);
if (v_isSharedCheck_2147_ == 0)
{
v___x_2138_ = v_x_2130_;
v_isShared_2139_ = v_isSharedCheck_2147_;
goto v_resetjp_2137_;
}
else
{
lean_inc(v_borrows_2136_);
lean_inc(v_vars_2135_);
lean_dec(v_x_2130_);
v___x_2138_ = lean_box(0);
v_isShared_2139_ = v_isSharedCheck_2147_;
goto v_resetjp_2137_;
}
v_resetjp_2137_:
{
lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2143_; 
v___x_2140_ = lean_box(0);
lean_inc(v_head_2132_);
v___x_2141_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2136_, v_head_2132_, v___x_2140_);
if (v_isShared_2139_ == 0)
{
lean_ctor_set(v___x_2138_, 1, v___x_2141_);
v___x_2143_ = v___x_2138_;
goto v_reusejp_2142_;
}
else
{
lean_object* v_reuseFailAlloc_2146_; 
v_reuseFailAlloc_2146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2146_, 0, v_vars_2135_);
lean_ctor_set(v_reuseFailAlloc_2146_, 1, v___x_2141_);
v___x_2143_ = v_reuseFailAlloc_2146_;
goto v_reusejp_2142_;
}
v_reusejp_2142_:
{
lean_object* v___x_2144_; lean_object* v___x_2145_; 
v___x_2144_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2127_, v___x_2128_, v_head_2132_, v_derivedValMap_2129_, v___x_2143_);
lean_dec(v_head_2132_);
v___x_2145_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2127_, v___x_2128_, v_derivedValMap_2129_, v___x_2144_, v_tail_2133_);
return v___x_2145_;
}
}
}
v___jp_2148_:
{
lean_object* v_vars_2149_; uint8_t v___x_2150_; 
v_vars_2149_ = lean_ctor_get(v___x_2127_, 0);
v___x_2150_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2149_, v_head_2132_);
if (v___x_2150_ == 0)
{
goto v___jp_2134_;
}
else
{
if (v___x_2128_ == 0)
{
lean_object* v___x_2151_; lean_object* v___x_2152_; 
v___x_2151_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2127_, v___x_2128_, v_head_2132_, v_derivedValMap_2129_, v_x_2130_);
lean_dec(v_head_2132_);
v___x_2152_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2127_, v___x_2128_, v_derivedValMap_2129_, v___x_2151_, v_tail_2133_);
return v___x_2152_;
}
else
{
goto v___jp_2134_;
}
}
}
}
else
{
return v_x_2130_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(lean_object* v___x_2163_, uint8_t v___x_2164_, lean_object* v_fvarId_2165_, lean_object* v_derivedValMap_2166_, lean_object* v_liveVars_2167_){
_start:
{
lean_object* v___x_2168_; 
v___x_2168_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_derivedValMap_2166_, v_fvarId_2165_);
if (lean_obj_tag(v___x_2168_) == 1)
{
lean_object* v_val_2169_; lean_object* v_children_2170_; lean_object* v___x_2171_; 
v_val_2169_ = lean_ctor_get(v___x_2168_, 0);
lean_inc(v_val_2169_);
lean_dec_ref_known(v___x_2168_, 1);
v_children_2170_ = lean_ctor_get(v_val_2169_, 1);
lean_inc(v_children_2170_);
lean_dec(v_val_2169_);
v___x_2171_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2(v___x_2163_, v___x_2164_, v_derivedValMap_2166_, v_liveVars_2167_, v_children_2170_);
return v___x_2171_;
}
else
{
lean_dec(v___x_2168_);
return v_liveVars_2167_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0___boxed(lean_object* v___x_2172_, lean_object* v___x_2173_, lean_object* v_fvarId_2174_, lean_object* v_derivedValMap_2175_, lean_object* v_liveVars_2176_){
_start:
{
uint8_t v___x_1511__boxed_2177_; lean_object* v_res_2178_; 
v___x_1511__boxed_2177_ = lean_unbox(v___x_2173_);
v_res_2178_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2172_, v___x_1511__boxed_2177_, v_fvarId_2174_, v_derivedValMap_2175_, v_liveVars_2176_);
lean_dec(v_derivedValMap_2175_);
lean_dec(v_fvarId_2174_);
lean_dec_ref(v___x_2172_);
return v_res_2178_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v___x_2179_, lean_object* v___x_2180_, lean_object* v_derivedValMap_2181_, lean_object* v_x_2182_, lean_object* v_x_2183_){
_start:
{
uint8_t v___x_1516__boxed_2184_; lean_object* v_res_2185_; 
v___x_1516__boxed_2184_ = lean_unbox(v___x_2180_);
v_res_2185_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2179_, v___x_1516__boxed_2184_, v_derivedValMap_2181_, v_x_2182_, v_x_2183_);
lean_dec(v_derivedValMap_2181_);
lean_dec_ref(v___x_2179_);
return v_res_2185_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2___boxed(lean_object* v___x_2186_, lean_object* v___x_2187_, lean_object* v_derivedValMap_2188_, lean_object* v_x_2189_, lean_object* v_x_2190_){
_start:
{
uint8_t v___x_1540__boxed_2191_; lean_object* v_res_2192_; 
v___x_1540__boxed_2191_ = lean_unbox(v___x_2187_);
v_res_2192_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2(v___x_2186_, v___x_1540__boxed_2191_, v_derivedValMap_2188_, v_x_2189_, v_x_2190_);
lean_dec(v_derivedValMap_2188_);
lean_dec_ref(v___x_2186_);
return v_res_2192_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(lean_object* v_fvarId_2193_, lean_object* v_a_2194_, lean_object* v_a_2195_){
_start:
{
lean_object* v___x_2197_; lean_object* v_vars_2198_; uint8_t v___x_2199_; 
v___x_2197_ = lean_st_ref_get(v_a_2195_);
v_vars_2198_ = lean_ctor_get(v___x_2197_, 0);
lean_inc_ref(v_vars_2198_);
lean_dec(v___x_2197_);
v___x_2199_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2198_, v_fvarId_2193_);
lean_dec_ref(v_vars_2198_);
if (v___x_2199_ == 0)
{
lean_object* v_derivedValMap_2200_; lean_object* v___x_2201_; lean_object* v_vars_2202_; lean_object* v_borrows_2203_; lean_object* v___x_2205_; uint8_t v_isShared_2206_; uint8_t v_isSharedCheck_2217_; 
v_derivedValMap_2200_ = lean_ctor_get(v_a_2194_, 2);
v___x_2201_ = lean_st_ref_take(v_a_2195_);
v_vars_2202_ = lean_ctor_get(v___x_2201_, 0);
v_borrows_2203_ = lean_ctor_get(v___x_2201_, 1);
v_isSharedCheck_2217_ = !lean_is_exclusive(v___x_2201_);
if (v_isSharedCheck_2217_ == 0)
{
v___x_2205_ = v___x_2201_;
v_isShared_2206_ = v_isSharedCheck_2217_;
goto v_resetjp_2204_;
}
else
{
lean_inc(v_borrows_2203_);
lean_inc(v_vars_2202_);
lean_dec(v___x_2201_);
v___x_2205_ = lean_box(0);
v_isShared_2206_ = v_isSharedCheck_2217_;
goto v_resetjp_2204_;
}
v_resetjp_2204_:
{
lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2210_; 
v___x_2207_ = lean_box(0);
lean_inc(v_fvarId_2193_);
v___x_2208_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_vars_2202_, v_fvarId_2193_, v___x_2207_);
if (v_isShared_2206_ == 0)
{
lean_ctor_set(v___x_2205_, 0, v___x_2208_);
v___x_2210_ = v___x_2205_;
goto v_reusejp_2209_;
}
else
{
lean_object* v_reuseFailAlloc_2216_; 
v_reuseFailAlloc_2216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2216_, 0, v___x_2208_);
lean_ctor_set(v_reuseFailAlloc_2216_, 1, v_borrows_2203_);
v___x_2210_ = v_reuseFailAlloc_2216_;
goto v_reusejp_2209_;
}
v_reusejp_2209_:
{
lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; 
v___x_2211_ = lean_st_ref_put(v_a_2195_, v___x_2210_);
v___x_2212_ = lean_st_ref_take(v_a_2195_);
lean_inc(v___x_2212_);
v___x_2213_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2212_, v___x_2199_, v_fvarId_2193_, v_derivedValMap_2200_, v___x_2212_);
lean_dec(v_fvarId_2193_);
lean_dec(v___x_2212_);
v___x_2214_ = lean_st_ref_put(v_a_2195_, v___x_2213_);
v___x_2215_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2215_, 0, v___x_2207_);
return v___x_2215_;
}
}
}
else
{
lean_object* v___x_2218_; lean_object* v___x_2219_; 
lean_dec(v_fvarId_2193_);
v___x_2218_ = lean_box(0);
v___x_2219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2219_, 0, v___x_2218_);
return v___x_2219_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg___boxed(lean_object* v_fvarId_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_){
_start:
{
lean_object* v_res_2224_; 
v_res_2224_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2220_, v_a_2221_, v_a_2222_);
lean_dec(v_a_2222_);
lean_dec_ref(v_a_2221_);
return v_res_2224_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1(void){
_start:
{
lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; 
v___x_2226_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_2227_ = lean_unsigned_to_nat(20u);
v___x_2228_ = lean_unsigned_to_nat(343u);
v___x_2229_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__0));
v___x_2230_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_2231_ = l_mkPanicMessageWithDecl(v___x_2230_, v___x_2229_, v___x_2228_, v___x_2227_, v___x_2226_);
return v___x_2231_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue(lean_object* v_value_2232_, lean_object* v_a_2233_, lean_object* v_a_2234_, lean_object* v_a_2235_, lean_object* v_a_2236_, lean_object* v_a_2237_, lean_object* v_a_2238_){
_start:
{
switch(lean_obj_tag(v_value_2232_))
{
case 4:
{
lean_object* v_fvarId_2240_; lean_object* v_args_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; 
v_fvarId_2240_ = lean_ctor_get(v_value_2232_, 0);
lean_inc(v_fvarId_2240_);
v_args_2241_ = lean_ctor_get(v_value_2232_, 1);
lean_inc_ref(v_args_2241_);
lean_dec_ref_known(v_value_2232_, 2);
v___x_2242_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2240_, v_a_2233_, v_a_2234_);
lean_dec_ref(v___x_2242_);
v___x_2243_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2241_, v_a_2233_, v_a_2234_, v_a_2235_, v_a_2236_, v_a_2237_, v_a_2238_);
lean_dec_ref(v_args_2241_);
return v___x_2243_;
}
case 5:
{
lean_object* v_args_2244_; lean_object* v___x_2245_; 
v_args_2244_ = lean_ctor_get(v_value_2232_, 1);
lean_inc_ref(v_args_2244_);
lean_dec_ref_known(v_value_2232_, 2);
v___x_2245_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2244_, v_a_2233_, v_a_2234_, v_a_2235_, v_a_2236_, v_a_2237_, v_a_2238_);
lean_dec_ref(v_args_2244_);
return v___x_2245_;
}
case 6:
{
lean_object* v_var_2246_; lean_object* v___x_2247_; 
v_var_2246_ = lean_ctor_get(v_value_2232_, 1);
lean_inc(v_var_2246_);
lean_dec_ref_known(v_value_2232_, 2);
v___x_2247_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2246_, v_a_2233_, v_a_2234_);
return v___x_2247_;
}
case 7:
{
lean_object* v_var_2248_; lean_object* v___x_2249_; 
v_var_2248_ = lean_ctor_get(v_value_2232_, 1);
lean_inc(v_var_2248_);
lean_dec_ref_known(v_value_2232_, 2);
v___x_2249_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2248_, v_a_2233_, v_a_2234_);
return v___x_2249_;
}
case 8:
{
lean_object* v_var_2250_; lean_object* v___x_2251_; 
v_var_2250_ = lean_ctor_get(v_value_2232_, 2);
lean_inc(v_var_2250_);
lean_dec_ref_known(v_value_2232_, 3);
v___x_2251_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2250_, v_a_2233_, v_a_2234_);
return v___x_2251_;
}
case 9:
{
lean_object* v_args_2252_; lean_object* v___x_2253_; 
v_args_2252_ = lean_ctor_get(v_value_2232_, 1);
lean_inc_ref(v_args_2252_);
lean_dec_ref_known(v_value_2232_, 2);
v___x_2253_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2252_, v_a_2233_, v_a_2234_, v_a_2235_, v_a_2236_, v_a_2237_, v_a_2238_);
lean_dec_ref(v_args_2252_);
return v___x_2253_;
}
case 10:
{
lean_object* v_args_2254_; lean_object* v___x_2255_; 
v_args_2254_ = lean_ctor_get(v_value_2232_, 1);
lean_inc_ref(v_args_2254_);
lean_dec_ref_known(v_value_2232_, 2);
v___x_2255_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2254_, v_a_2233_, v_a_2234_, v_a_2235_, v_a_2236_, v_a_2237_, v_a_2238_);
lean_dec_ref(v_args_2254_);
return v___x_2255_;
}
case 11:
{
lean_object* v_var_2256_; lean_object* v___x_2257_; 
v_var_2256_ = lean_ctor_get(v_value_2232_, 1);
lean_inc(v_var_2256_);
lean_dec_ref_known(v_value_2232_, 2);
v___x_2257_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2256_, v_a_2233_, v_a_2234_);
return v___x_2257_;
}
case 12:
{
lean_object* v_var_2258_; lean_object* v_args_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; 
v_var_2258_ = lean_ctor_get(v_value_2232_, 0);
lean_inc(v_var_2258_);
v_args_2259_ = lean_ctor_get(v_value_2232_, 2);
lean_inc_ref(v_args_2259_);
lean_dec_ref_known(v_value_2232_, 3);
v___x_2260_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2258_, v_a_2233_, v_a_2234_);
lean_dec_ref(v___x_2260_);
v___x_2261_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2259_, v_a_2233_, v_a_2234_, v_a_2235_, v_a_2236_, v_a_2237_, v_a_2238_);
lean_dec_ref(v_args_2259_);
return v___x_2261_;
}
case 13:
{
lean_object* v_fvarId_2262_; lean_object* v___x_2263_; 
v_fvarId_2262_ = lean_ctor_get(v_value_2232_, 1);
lean_inc(v_fvarId_2262_);
lean_dec_ref_known(v_value_2232_, 2);
v___x_2263_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2262_, v_a_2233_, v_a_2234_);
return v___x_2263_;
}
case 14:
{
lean_object* v_fvarId_2264_; lean_object* v___x_2265_; 
v_fvarId_2264_ = lean_ctor_get(v_value_2232_, 0);
lean_inc(v_fvarId_2264_);
lean_dec_ref_known(v_value_2232_, 1);
v___x_2265_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2264_, v_a_2233_, v_a_2234_);
return v___x_2265_;
}
case 15:
{
lean_object* v___x_2266_; lean_object* v___x_2267_; 
lean_dec_ref_known(v_value_2232_, 1);
v___x_2266_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1);
v___x_2267_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1(v___x_2266_, v_a_2233_, v_a_2234_, v_a_2235_, v_a_2236_, v_a_2237_, v_a_2238_);
return v___x_2267_;
}
default: 
{
lean_object* v___x_2268_; lean_object* v___x_2269_; 
lean_dec(v_value_2232_);
v___x_2268_ = lean_box(0);
v___x_2269_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2269_, 0, v___x_2268_);
return v___x_2269_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___boxed(lean_object* v_value_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_, lean_object* v_a_2277_){
_start:
{
lean_object* v_res_2278_; 
v_res_2278_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue(v_value_2270_, v_a_2271_, v_a_2272_, v_a_2273_, v_a_2274_, v_a_2275_, v_a_2276_);
lean_dec(v_a_2276_);
lean_dec_ref(v_a_2275_);
lean_dec(v_a_2274_);
lean_dec_ref(v_a_2273_);
lean_dec(v_a_2272_);
lean_dec_ref(v_a_2271_);
return v_res_2278_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0(lean_object* v_fvarId_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_){
_start:
{
lean_object* v___x_2287_; 
v___x_2287_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2279_, v_a_2280_, v_a_2281_);
return v___x_2287_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___boxed(lean_object* v_fvarId_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_, lean_object* v_a_2295_){
_start:
{
lean_object* v_res_2296_; 
v_res_2296_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0(v_fvarId_2288_, v_a_2289_, v_a_2290_, v_a_2291_, v_a_2292_, v_a_2293_, v_a_2294_);
lean_dec(v_a_2294_);
lean_dec_ref(v_a_2293_);
lean_dec(v_a_2292_);
lean_dec_ref(v_a_2291_);
lean_dec(v_a_2290_);
lean_dec_ref(v_a_2289_);
return v_res_2296_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg(lean_object* v_fvarId_2297_, lean_object* v_a_2298_){
_start:
{
lean_object* v___x_2300_; lean_object* v_vars_2301_; lean_object* v_borrows_2302_; lean_object* v___x_2304_; uint8_t v_isShared_2305_; uint8_t v_isSharedCheck_2316_; 
v___x_2300_ = lean_st_ref_take(v_a_2298_);
v_vars_2301_ = lean_ctor_get(v___x_2300_, 0);
v_borrows_2302_ = lean_ctor_get(v___x_2300_, 1);
v_isSharedCheck_2316_ = !lean_is_exclusive(v___x_2300_);
if (v_isSharedCheck_2316_ == 0)
{
v___x_2304_ = v___x_2300_;
v_isShared_2305_ = v_isSharedCheck_2316_;
goto v_resetjp_2303_;
}
else
{
lean_inc(v_borrows_2302_);
lean_inc(v_vars_2301_);
lean_dec(v___x_2300_);
v___x_2304_ = lean_box(0);
v_isShared_2305_ = v_isSharedCheck_2316_;
goto v_resetjp_2303_;
}
v_resetjp_2303_:
{
lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v_vars_2309_; lean_object* v_borrows_2310_; lean_object* v___x_2312_; 
v___x_2306_ = lean_box(0);
v___x_2307_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_2308_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
lean_inc(v_fvarId_2297_);
v_vars_2309_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2307_, v___x_2308_, v_vars_2301_, v_fvarId_2297_);
v_borrows_2310_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2307_, v___x_2308_, v_borrows_2302_, v_fvarId_2297_);
if (v_isShared_2305_ == 0)
{
lean_ctor_set(v___x_2304_, 1, v_borrows_2310_);
lean_ctor_set(v___x_2304_, 0, v_vars_2309_);
v___x_2312_ = v___x_2304_;
goto v_reusejp_2311_;
}
else
{
lean_object* v_reuseFailAlloc_2315_; 
v_reuseFailAlloc_2315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2315_, 0, v_vars_2309_);
lean_ctor_set(v_reuseFailAlloc_2315_, 1, v_borrows_2310_);
v___x_2312_ = v_reuseFailAlloc_2315_;
goto v_reusejp_2311_;
}
v_reusejp_2311_:
{
lean_object* v___x_2313_; lean_object* v___x_2314_; 
v___x_2313_ = lean_st_ref_put(v_a_2298_, v___x_2312_);
v___x_2314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2314_, 0, v___x_2306_);
return v___x_2314_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg___boxed(lean_object* v_fvarId_2317_, lean_object* v_a_2318_, lean_object* v_a_2319_){
_start:
{
lean_object* v_res_2320_; 
v_res_2320_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg(v_fvarId_2317_, v_a_2318_);
lean_dec(v_a_2318_);
return v_res_2320_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar(lean_object* v_fvarId_2321_, lean_object* v_a_2322_, lean_object* v_a_2323_, lean_object* v_a_2324_, lean_object* v_a_2325_, lean_object* v_a_2326_, lean_object* v_a_2327_){
_start:
{
lean_object* v___x_2329_; lean_object* v_vars_2330_; lean_object* v_borrows_2331_; lean_object* v___x_2333_; uint8_t v_isShared_2334_; uint8_t v_isSharedCheck_2345_; 
v___x_2329_ = lean_st_ref_take(v_a_2323_);
v_vars_2330_ = lean_ctor_get(v___x_2329_, 0);
v_borrows_2331_ = lean_ctor_get(v___x_2329_, 1);
v_isSharedCheck_2345_ = !lean_is_exclusive(v___x_2329_);
if (v_isSharedCheck_2345_ == 0)
{
v___x_2333_ = v___x_2329_;
v_isShared_2334_ = v_isSharedCheck_2345_;
goto v_resetjp_2332_;
}
else
{
lean_inc(v_borrows_2331_);
lean_inc(v_vars_2330_);
lean_dec(v___x_2329_);
v___x_2333_ = lean_box(0);
v_isShared_2334_ = v_isSharedCheck_2345_;
goto v_resetjp_2332_;
}
v_resetjp_2332_:
{
lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v_vars_2338_; lean_object* v_borrows_2339_; lean_object* v___x_2341_; 
v___x_2335_ = lean_box(0);
v___x_2336_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_2337_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
lean_inc(v_fvarId_2321_);
v_vars_2338_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2336_, v___x_2337_, v_vars_2330_, v_fvarId_2321_);
v_borrows_2339_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2336_, v___x_2337_, v_borrows_2331_, v_fvarId_2321_);
if (v_isShared_2334_ == 0)
{
lean_ctor_set(v___x_2333_, 1, v_borrows_2339_);
lean_ctor_set(v___x_2333_, 0, v_vars_2338_);
v___x_2341_ = v___x_2333_;
goto v_reusejp_2340_;
}
else
{
lean_object* v_reuseFailAlloc_2344_; 
v_reuseFailAlloc_2344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2344_, 0, v_vars_2338_);
lean_ctor_set(v_reuseFailAlloc_2344_, 1, v_borrows_2339_);
v___x_2341_ = v_reuseFailAlloc_2344_;
goto v_reusejp_2340_;
}
v_reusejp_2340_:
{
lean_object* v___x_2342_; lean_object* v___x_2343_; 
v___x_2342_ = lean_st_ref_put(v_a_2323_, v___x_2341_);
v___x_2343_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2343_, 0, v___x_2335_);
return v___x_2343_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___boxed(lean_object* v_fvarId_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_){
_start:
{
lean_object* v_res_2354_; 
v_res_2354_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar(v_fvarId_2346_, v_a_2347_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_, v_a_2352_);
lean_dec(v_a_2352_);
lean_dec_ref(v_a_2351_);
lean_dec(v_a_2350_);
lean_dec_ref(v_a_2349_);
lean_dec(v_a_2348_);
lean_dec_ref(v_a_2347_);
return v_res_2354_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(lean_object* v_liveVars_2355_, lean_object* v_derivedValMap_2356_, lean_object* v_x_2357_, lean_object* v_x_2358_){
_start:
{
if (!lean_is_scalar(v_x_2358_))
{
lean_object* v_head_2359_; lean_object* v_tail_2360_; lean_object* v_cinfo_2379_; lean_object* v_parents_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; uint8_t v___x_2383_; 
v_head_2359_ = lean_ctor_get(v_x_2358_, 0);
lean_inc(v_head_2359_);
v_tail_2360_ = lean_ctor_get(v_x_2358_, 1);
lean_inc(v_tail_2360_);
lean_dec_ref_known(v_x_2358_, 2);
v_cinfo_2379_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2356_, v_head_2359_);
v_parents_2380_ = lean_ctor_get(v_cinfo_2379_, 0);
lean_inc_ref(v_parents_2380_);
lean_dec_ref(v_cinfo_2379_);
v___x_2381_ = lean_unsigned_to_nat(0u);
v___x_2382_ = lean_array_get_size(v_parents_2380_);
v___x_2383_ = lean_nat_dec_lt(v___x_2381_, v___x_2382_);
if (v___x_2383_ == 0)
{
lean_dec_ref(v_parents_2380_);
goto v___jp_2361_;
}
else
{
size_t v___x_2384_; size_t v___x_2385_; uint8_t v___x_2386_; 
v___x_2384_ = ((size_t)0ULL);
v___x_2385_ = lean_usize_of_nat(v___x_2382_);
v___x_2386_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2357_, v_parents_2380_, v___x_2384_, v___x_2385_);
lean_dec_ref(v_parents_2380_);
if (v___x_2386_ == 0)
{
goto v___jp_2361_;
}
else
{
lean_object* v___x_2387_; 
v___x_2387_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2355_, v_head_2359_, v_derivedValMap_2356_, v_x_2357_);
lean_dec(v_head_2359_);
v_x_2357_ = v___x_2387_;
v_x_2358_ = v_tail_2360_;
goto _start;
}
}
v___jp_2361_:
{
lean_object* v_vars_2362_; uint8_t v___x_2363_; 
v_vars_2362_ = lean_ctor_get(v_liveVars_2355_, 0);
v___x_2363_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2362_, v_head_2359_);
if (v___x_2363_ == 0)
{
lean_object* v_vars_2364_; lean_object* v_borrows_2365_; lean_object* v___x_2367_; uint8_t v_isShared_2368_; uint8_t v_isSharedCheck_2376_; 
v_vars_2364_ = lean_ctor_get(v_x_2357_, 0);
v_borrows_2365_ = lean_ctor_get(v_x_2357_, 1);
v_isSharedCheck_2376_ = !lean_is_exclusive(v_x_2357_);
if (v_isSharedCheck_2376_ == 0)
{
v___x_2367_ = v_x_2357_;
v_isShared_2368_ = v_isSharedCheck_2376_;
goto v_resetjp_2366_;
}
else
{
lean_inc(v_borrows_2365_);
lean_inc(v_vars_2364_);
lean_dec(v_x_2357_);
v___x_2367_ = lean_box(0);
v_isShared_2368_ = v_isSharedCheck_2376_;
goto v_resetjp_2366_;
}
v_resetjp_2366_:
{
lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2372_; 
v___x_2369_ = lean_box(0);
lean_inc(v_head_2359_);
v___x_2370_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2365_, v_head_2359_, v___x_2369_);
if (v_isShared_2368_ == 0)
{
lean_ctor_set(v___x_2367_, 1, v___x_2370_);
v___x_2372_ = v___x_2367_;
goto v_reusejp_2371_;
}
else
{
lean_object* v_reuseFailAlloc_2375_; 
v_reuseFailAlloc_2375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2375_, 0, v_vars_2364_);
lean_ctor_set(v_reuseFailAlloc_2375_, 1, v___x_2370_);
v___x_2372_ = v_reuseFailAlloc_2375_;
goto v_reusejp_2371_;
}
v_reusejp_2371_:
{
lean_object* v___x_2373_; 
v___x_2373_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2355_, v_head_2359_, v_derivedValMap_2356_, v___x_2372_);
lean_dec(v_head_2359_);
v_x_2357_ = v___x_2373_;
v_x_2358_ = v_tail_2360_;
goto _start;
}
}
}
else
{
lean_object* v___x_2377_; 
v___x_2377_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2355_, v_head_2359_, v_derivedValMap_2356_, v_x_2357_);
lean_dec(v_head_2359_);
v_x_2357_ = v___x_2377_;
v_x_2358_ = v_tail_2360_;
goto _start;
}
}
}
else
{
return v_x_2357_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0(lean_object* v_liveVars_2389_, lean_object* v_derivedValMap_2390_, lean_object* v_x_2391_, lean_object* v_x_2392_){
_start:
{
if (!lean_is_scalar(v_x_2392_))
{
lean_object* v_head_2393_; lean_object* v_tail_2394_; lean_object* v_cinfo_2413_; lean_object* v_parents_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; uint8_t v___x_2417_; 
v_head_2393_ = lean_ctor_get(v_x_2392_, 0);
lean_inc(v_head_2393_);
v_tail_2394_ = lean_ctor_get(v_x_2392_, 1);
lean_inc(v_tail_2394_);
lean_dec_ref_known(v_x_2392_, 2);
v_cinfo_2413_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2390_, v_head_2393_);
v_parents_2414_ = lean_ctor_get(v_cinfo_2413_, 0);
lean_inc_ref(v_parents_2414_);
lean_dec_ref(v_cinfo_2413_);
v___x_2415_ = lean_unsigned_to_nat(0u);
v___x_2416_ = lean_array_get_size(v_parents_2414_);
v___x_2417_ = lean_nat_dec_lt(v___x_2415_, v___x_2416_);
if (v___x_2417_ == 0)
{
lean_dec_ref(v_parents_2414_);
goto v___jp_2395_;
}
else
{
size_t v___x_2418_; size_t v___x_2419_; uint8_t v___x_2420_; 
v___x_2418_ = ((size_t)0ULL);
v___x_2419_ = lean_usize_of_nat(v___x_2416_);
v___x_2420_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2391_, v_parents_2414_, v___x_2418_, v___x_2419_);
lean_dec_ref(v_parents_2414_);
if (v___x_2420_ == 0)
{
goto v___jp_2395_;
}
else
{
lean_object* v___x_2421_; lean_object* v___x_2422_; 
v___x_2421_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2389_, v_head_2393_, v_derivedValMap_2390_, v_x_2391_);
lean_dec(v_head_2393_);
v___x_2422_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2389_, v_derivedValMap_2390_, v___x_2421_, v_tail_2394_);
return v___x_2422_;
}
}
v___jp_2395_:
{
lean_object* v_vars_2396_; uint8_t v___x_2397_; 
v_vars_2396_ = lean_ctor_get(v_liveVars_2389_, 0);
v___x_2397_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2396_, v_head_2393_);
if (v___x_2397_ == 0)
{
lean_object* v_vars_2398_; lean_object* v_borrows_2399_; lean_object* v___x_2401_; uint8_t v_isShared_2402_; uint8_t v_isSharedCheck_2410_; 
v_vars_2398_ = lean_ctor_get(v_x_2391_, 0);
v_borrows_2399_ = lean_ctor_get(v_x_2391_, 1);
v_isSharedCheck_2410_ = !lean_is_exclusive(v_x_2391_);
if (v_isSharedCheck_2410_ == 0)
{
v___x_2401_ = v_x_2391_;
v_isShared_2402_ = v_isSharedCheck_2410_;
goto v_resetjp_2400_;
}
else
{
lean_inc(v_borrows_2399_);
lean_inc(v_vars_2398_);
lean_dec(v_x_2391_);
v___x_2401_ = lean_box(0);
v_isShared_2402_ = v_isSharedCheck_2410_;
goto v_resetjp_2400_;
}
v_resetjp_2400_:
{
lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2406_; 
v___x_2403_ = lean_box(0);
lean_inc(v_head_2393_);
v___x_2404_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2399_, v_head_2393_, v___x_2403_);
if (v_isShared_2402_ == 0)
{
lean_ctor_set(v___x_2401_, 1, v___x_2404_);
v___x_2406_ = v___x_2401_;
goto v_reusejp_2405_;
}
else
{
lean_object* v_reuseFailAlloc_2409_; 
v_reuseFailAlloc_2409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2409_, 0, v_vars_2398_);
lean_ctor_set(v_reuseFailAlloc_2409_, 1, v___x_2404_);
v___x_2406_ = v_reuseFailAlloc_2409_;
goto v_reusejp_2405_;
}
v_reusejp_2405_:
{
lean_object* v___x_2407_; lean_object* v___x_2408_; 
v___x_2407_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2389_, v_head_2393_, v_derivedValMap_2390_, v___x_2406_);
lean_dec(v_head_2393_);
v___x_2408_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2389_, v_derivedValMap_2390_, v___x_2407_, v_tail_2394_);
return v___x_2408_;
}
}
}
else
{
lean_object* v___x_2411_; lean_object* v___x_2412_; 
v___x_2411_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2389_, v_head_2393_, v_derivedValMap_2390_, v_x_2391_);
lean_dec(v_head_2393_);
v___x_2412_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2389_, v_derivedValMap_2390_, v___x_2411_, v_tail_2394_);
return v___x_2412_;
}
}
}
else
{
return v_x_2391_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(lean_object* v_liveVars_2423_, lean_object* v_fvarId_2424_, lean_object* v_derivedValMap_2425_, lean_object* v_liveVars_2426_){
_start:
{
lean_object* v___x_2427_; 
v___x_2427_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_derivedValMap_2425_, v_fvarId_2424_);
if (lean_obj_tag(v___x_2427_) == 1)
{
lean_object* v_val_2428_; lean_object* v_children_2429_; lean_object* v___x_2430_; 
v_val_2428_ = lean_ctor_get(v___x_2427_, 0);
lean_inc(v_val_2428_);
lean_dec_ref_known(v___x_2427_, 1);
v_children_2429_ = lean_ctor_get(v_val_2428_, 1);
lean_inc(v_children_2429_);
lean_dec(v_val_2428_);
v___x_2430_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0(v_liveVars_2423_, v_derivedValMap_2425_, v_liveVars_2426_, v_children_2429_);
return v___x_2430_;
}
else
{
lean_dec(v___x_2427_);
return v_liveVars_2426_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0___boxed(lean_object* v_liveVars_2431_, lean_object* v_fvarId_2432_, lean_object* v_derivedValMap_2433_, lean_object* v_liveVars_2434_){
_start:
{
lean_object* v_res_2435_; 
v_res_2435_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2431_, v_fvarId_2432_, v_derivedValMap_2433_, v_liveVars_2434_);
lean_dec(v_derivedValMap_2433_);
lean_dec(v_fvarId_2432_);
lean_dec_ref(v_liveVars_2431_);
return v_res_2435_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1___boxed(lean_object* v_liveVars_2436_, lean_object* v_derivedValMap_2437_, lean_object* v_x_2438_, lean_object* v_x_2439_){
_start:
{
lean_object* v_res_2440_; 
v_res_2440_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2436_, v_derivedValMap_2437_, v_x_2438_, v_x_2439_);
lean_dec(v_derivedValMap_2437_);
lean_dec_ref(v_liveVars_2436_);
return v_res_2440_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0___boxed(lean_object* v_liveVars_2441_, lean_object* v_derivedValMap_2442_, lean_object* v_x_2443_, lean_object* v_x_2444_){
_start:
{
lean_object* v_res_2445_; 
v_res_2445_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0(v_liveVars_2441_, v_derivedValMap_2442_, v_x_2443_, v_x_2444_);
lean_dec(v_derivedValMap_2442_);
lean_dec_ref(v_liveVars_2441_);
return v_res_2445_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2(lean_object* v_a_2446_, lean_object* v_liveVars_2447_, lean_object* v_x_2448_, lean_object* v_x_2449_){
_start:
{
if (!lean_is_scalar(v_x_2449_))
{
lean_object* v_key_2450_; lean_object* v_tail_2451_; lean_object* v_derivedValMap_2452_; lean_object* v___x_2453_; 
v_key_2450_ = lean_ctor_get(v_x_2449_, 0);
v_tail_2451_ = lean_ctor_get(v_x_2449_, 2);
v_derivedValMap_2452_ = lean_ctor_get(v_a_2446_, 2);
v___x_2453_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2447_, v_key_2450_, v_derivedValMap_2452_, v_x_2448_);
v_x_2448_ = v___x_2453_;
v_x_2449_ = v_tail_2451_;
goto _start;
}
else
{
return v_x_2448_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2___boxed(lean_object* v_a_2455_, lean_object* v_liveVars_2456_, lean_object* v_x_2457_, lean_object* v_x_2458_){
_start:
{
lean_object* v_res_2459_; 
v_res_2459_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2(v_a_2455_, v_liveVars_2456_, v_x_2457_, v_x_2458_);
lean_dec(v_x_2458_);
lean_dec_ref(v_liveVars_2456_);
lean_dec_ref(v_a_2455_);
return v_res_2459_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1(lean_object* v_a_2460_, lean_object* v_liveVars_2461_, lean_object* v_x_2462_, lean_object* v_x_2463_){
_start:
{
if (!lean_is_scalar(v_x_2463_))
{
lean_object* v_key_2464_; lean_object* v_tail_2465_; lean_object* v_derivedValMap_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; 
v_key_2464_ = lean_ctor_get(v_x_2463_, 0);
v_tail_2465_ = lean_ctor_get(v_x_2463_, 2);
v_derivedValMap_2466_ = lean_ctor_get(v_a_2460_, 2);
v___x_2467_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2461_, v_key_2464_, v_derivedValMap_2466_, v_x_2462_);
v___x_2468_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2(v_a_2460_, v_liveVars_2461_, v___x_2467_, v_tail_2465_);
return v___x_2468_;
}
else
{
return v_x_2462_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1___boxed(lean_object* v_a_2469_, lean_object* v_liveVars_2470_, lean_object* v_x_2471_, lean_object* v_x_2472_){
_start:
{
lean_object* v_res_2473_; 
v_res_2473_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1(v_a_2469_, v_liveVars_2470_, v_x_2471_, v_x_2472_);
lean_dec(v_x_2472_);
lean_dec_ref(v_liveVars_2470_);
lean_dec_ref(v_a_2469_);
return v_res_2473_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(lean_object* v_a_2474_, lean_object* v_liveVars_2475_, lean_object* v_as_2476_, size_t v_i_2477_, size_t v_stop_2478_, lean_object* v_b_2479_){
_start:
{
uint8_t v___x_2480_; 
v___x_2480_ = lean_usize_dec_eq(v_i_2477_, v_stop_2478_);
if (v___x_2480_ == 0)
{
lean_object* v___x_2481_; lean_object* v___x_2482_; size_t v___x_2483_; size_t v___x_2484_; 
v___x_2481_ = lean_array_uget_borrowed(v_as_2476_, v_i_2477_);
v___x_2482_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1(v_a_2474_, v_liveVars_2475_, v_b_2479_, v___x_2481_);
v___x_2483_ = ((size_t)1ULL);
v___x_2484_ = lean_usize_add(v_i_2477_, v___x_2483_);
v_i_2477_ = v___x_2484_;
v_b_2479_ = v___x_2482_;
goto _start;
}
else
{
return v_b_2479_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2___boxed(lean_object* v_a_2486_, lean_object* v_liveVars_2487_, lean_object* v_as_2488_, lean_object* v_i_2489_, lean_object* v_stop_2490_, lean_object* v_b_2491_){
_start:
{
size_t v_i_boxed_2492_; size_t v_stop_boxed_2493_; lean_object* v_res_2494_; 
v_i_boxed_2492_ = lean_unbox_usize(v_i_2489_);
lean_dec(v_i_2489_);
v_stop_boxed_2493_ = lean_unbox_usize(v_stop_2490_);
lean_dec(v_stop_2490_);
v_res_2494_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(v_a_2486_, v_liveVars_2487_, v_as_2488_, v_i_boxed_2492_, v_stop_boxed_2493_, v_b_2491_);
lean_dec_ref(v_as_2488_);
lean_dec_ref(v_liveVars_2487_);
lean_dec_ref(v_a_2486_);
return v_res_2494_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3(lean_object* v_a_2495_, lean_object* v_liveVars_2496_, lean_object* v_x_2497_, lean_object* v_x_2498_){
_start:
{
if (!lean_is_scalar(v_x_2498_))
{
lean_object* v_head_2499_; lean_object* v_tail_2500_; lean_object* v_derivedValMap_2501_; lean_object* v_vars_2502_; lean_object* v_borrows_2503_; lean_object* v___x_2505_; uint8_t v_isShared_2506_; uint8_t v_isSharedCheck_2514_; 
v_head_2499_ = lean_ctor_get(v_x_2498_, 0);
lean_inc(v_head_2499_);
v_tail_2500_ = lean_ctor_get(v_x_2498_, 1);
lean_inc(v_tail_2500_);
lean_dec_ref_known(v_x_2498_, 2);
v_derivedValMap_2501_ = lean_ctor_get(v_a_2495_, 2);
v_vars_2502_ = lean_ctor_get(v_x_2497_, 0);
v_borrows_2503_ = lean_ctor_get(v_x_2497_, 1);
v_isSharedCheck_2514_ = !lean_is_exclusive(v_x_2497_);
if (v_isSharedCheck_2514_ == 0)
{
v___x_2505_ = v_x_2497_;
v_isShared_2506_ = v_isSharedCheck_2514_;
goto v_resetjp_2504_;
}
else
{
lean_inc(v_borrows_2503_);
lean_inc(v_vars_2502_);
lean_dec(v_x_2497_);
v___x_2505_ = lean_box(0);
v_isShared_2506_ = v_isSharedCheck_2514_;
goto v_resetjp_2504_;
}
v_resetjp_2504_:
{
lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2510_; 
v___x_2507_ = lean_box(0);
lean_inc(v_head_2499_);
v___x_2508_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2503_, v_head_2499_, v___x_2507_);
if (v_isShared_2506_ == 0)
{
lean_ctor_set(v___x_2505_, 1, v___x_2508_);
v___x_2510_ = v___x_2505_;
goto v_reusejp_2509_;
}
else
{
lean_object* v_reuseFailAlloc_2513_; 
v_reuseFailAlloc_2513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2513_, 0, v_vars_2502_);
lean_ctor_set(v_reuseFailAlloc_2513_, 1, v___x_2508_);
v___x_2510_ = v_reuseFailAlloc_2513_;
goto v_reusejp_2509_;
}
v_reusejp_2509_:
{
lean_object* v___x_2511_; 
v___x_2511_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2496_, v_head_2499_, v_derivedValMap_2501_, v___x_2510_);
lean_dec(v_head_2499_);
v_x_2497_ = v___x_2511_;
v_x_2498_ = v_tail_2500_;
goto _start;
}
}
}
else
{
return v_x_2497_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3___boxed(lean_object* v_a_2515_, lean_object* v_liveVars_2516_, lean_object* v_x_2517_, lean_object* v_x_2518_){
_start:
{
lean_object* v_res_2519_; 
v_res_2519_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3(v_a_2515_, v_liveVars_2516_, v_x_2517_, v_x_2518_);
lean_dec_ref(v_liveVars_2516_);
lean_dec_ref(v_a_2515_);
return v_res_2519_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(lean_object* v_liveVars_2520_, lean_object* v_a_2521_){
_start:
{
lean_object* v___y_2524_; lean_object* v_unconditionalBorrows_2535_; lean_object* v___x_2536_; lean_object* v_vars_2537_; lean_object* v_buckets_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; uint8_t v___x_2541_; 
v_unconditionalBorrows_2535_ = lean_ctor_get(v_a_2521_, 1);
lean_inc(v_unconditionalBorrows_2535_);
lean_inc_ref(v_liveVars_2520_);
v___x_2536_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3(v_a_2521_, v_liveVars_2520_, v_liveVars_2520_, v_unconditionalBorrows_2535_);
v_vars_2537_ = lean_ctor_get(v_liveVars_2520_, 0);
v_buckets_2538_ = lean_ctor_get(v_vars_2537_, 1);
v___x_2539_ = lean_unsigned_to_nat(0u);
v___x_2540_ = lean_array_get_size(v_buckets_2538_);
v___x_2541_ = lean_nat_dec_lt(v___x_2539_, v___x_2540_);
if (v___x_2541_ == 0)
{
v___y_2524_ = v___x_2536_;
goto v___jp_2523_;
}
else
{
size_t v___x_2542_; size_t v___x_2543_; lean_object* v___x_2544_; 
v___x_2542_ = ((size_t)0ULL);
v___x_2543_ = lean_usize_of_nat(v___x_2540_);
v___x_2544_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(v_a_2521_, v_liveVars_2520_, v_buckets_2538_, v___x_2542_, v___x_2543_, v___x_2536_);
v___y_2524_ = v___x_2544_;
goto v___jp_2523_;
}
v___jp_2523_:
{
lean_object* v_borrows_2525_; lean_object* v_buckets_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; uint8_t v___x_2529_; 
v_borrows_2525_ = lean_ctor_get(v___y_2524_, 1);
v_buckets_2526_ = lean_ctor_get(v_borrows_2525_, 1);
v___x_2527_ = lean_unsigned_to_nat(0u);
v___x_2528_ = lean_array_get_size(v_buckets_2526_);
v___x_2529_ = lean_nat_dec_lt(v___x_2527_, v___x_2528_);
if (v___x_2529_ == 0)
{
lean_object* v___x_2530_; 
lean_dec_ref(v_liveVars_2520_);
v___x_2530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2530_, 0, v___y_2524_);
return v___x_2530_;
}
else
{
size_t v___x_2531_; size_t v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; 
lean_inc_ref(v_buckets_2526_);
v___x_2531_ = ((size_t)0ULL);
v___x_2532_ = lean_usize_of_nat(v___x_2528_);
v___x_2533_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(v_a_2521_, v_liveVars_2520_, v_buckets_2526_, v___x_2531_, v___x_2532_, v___y_2524_);
lean_dec_ref(v_buckets_2526_);
lean_dec_ref(v_liveVars_2520_);
v___x_2534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2534_, 0, v___x_2533_);
return v___x_2534_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg___boxed(lean_object* v_liveVars_2545_, lean_object* v_a_2546_, lean_object* v_a_2547_){
_start:
{
lean_object* v_res_2548_; 
v_res_2548_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v_liveVars_2545_, v_a_2546_);
lean_dec_ref(v_a_2546_);
return v_res_2548_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows(lean_object* v_liveVars_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_, lean_object* v_a_2555_){
_start:
{
lean_object* v___x_2557_; 
v___x_2557_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v_liveVars_2549_, v_a_2550_);
return v___x_2557_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___boxed(lean_object* v_liveVars_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_, lean_object* v_a_2563_, lean_object* v_a_2564_, lean_object* v_a_2565_){
_start:
{
lean_object* v_res_2566_; 
v_res_2566_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows(v_liveVars_2558_, v_a_2559_, v_a_2560_, v_a_2561_, v_a_2562_, v_a_2563_, v_a_2564_);
lean_dec(v_a_2564_);
lean_dec_ref(v_a_2563_);
lean_dec(v_a_2562_);
lean_dec_ref(v_a_2561_);
lean_dec(v_a_2560_);
lean_dec_ref(v_a_2559_);
return v_res_2566_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg(lean_object* v_a_2567_, lean_object* v_a_2568_){
_start:
{
lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v_a_2572_; lean_object* v___x_2574_; uint8_t v_isShared_2575_; uint8_t v_isSharedCheck_2582_; 
v___x_2570_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_2571_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_2570_, v_a_2567_);
v_a_2572_ = lean_ctor_get(v___x_2571_, 0);
v_isSharedCheck_2582_ = !lean_is_exclusive(v___x_2571_);
if (v_isSharedCheck_2582_ == 0)
{
v___x_2574_ = v___x_2571_;
v_isShared_2575_ = v_isSharedCheck_2582_;
goto v_resetjp_2573_;
}
else
{
lean_inc(v_a_2572_);
lean_dec(v___x_2571_);
v___x_2574_ = lean_box(0);
v_isShared_2575_ = v_isSharedCheck_2582_;
goto v_resetjp_2573_;
}
v_resetjp_2573_:
{
lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2580_; 
v___x_2576_ = lean_st_ref_take(v_a_2568_);
lean_dec(v___x_2576_);
v___x_2577_ = lean_box(0);
v___x_2578_ = lean_st_ref_put(v_a_2568_, v_a_2572_);
if (v_isShared_2575_ == 0)
{
lean_ctor_set(v___x_2574_, 0, v___x_2577_);
v___x_2580_ = v___x_2574_;
goto v_reusejp_2579_;
}
else
{
lean_object* v_reuseFailAlloc_2581_; 
v_reuseFailAlloc_2581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2581_, 0, v___x_2577_);
v___x_2580_ = v_reuseFailAlloc_2581_;
goto v_reusejp_2579_;
}
v_reusejp_2579_:
{
return v___x_2580_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg___boxed(lean_object* v_a_2583_, lean_object* v_a_2584_, lean_object* v_a_2585_){
_start:
{
lean_object* v_res_2586_; 
v_res_2586_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg(v_a_2583_, v_a_2584_);
lean_dec(v_a_2584_);
lean_dec_ref(v_a_2583_);
return v_res_2586_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars(lean_object* v_a_2587_, lean_object* v_a_2588_, lean_object* v_a_2589_, lean_object* v_a_2590_, lean_object* v_a_2591_, lean_object* v_a_2592_){
_start:
{
lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v_a_2596_; lean_object* v___x_2598_; uint8_t v_isShared_2599_; uint8_t v_isSharedCheck_2606_; 
v___x_2594_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_2595_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_2594_, v_a_2587_);
v_a_2596_ = lean_ctor_get(v___x_2595_, 0);
v_isSharedCheck_2606_ = !lean_is_exclusive(v___x_2595_);
if (v_isSharedCheck_2606_ == 0)
{
v___x_2598_ = v___x_2595_;
v_isShared_2599_ = v_isSharedCheck_2606_;
goto v_resetjp_2597_;
}
else
{
lean_inc(v_a_2596_);
lean_dec(v___x_2595_);
v___x_2598_ = lean_box(0);
v_isShared_2599_ = v_isSharedCheck_2606_;
goto v_resetjp_2597_;
}
v_resetjp_2597_:
{
lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2604_; 
v___x_2600_ = lean_st_ref_take(v_a_2588_);
lean_dec(v___x_2600_);
v___x_2601_ = lean_box(0);
v___x_2602_ = lean_st_ref_put(v_a_2588_, v_a_2596_);
if (v_isShared_2599_ == 0)
{
lean_ctor_set(v___x_2598_, 0, v___x_2601_);
v___x_2604_ = v___x_2598_;
goto v_reusejp_2603_;
}
else
{
lean_object* v_reuseFailAlloc_2605_; 
v_reuseFailAlloc_2605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2605_, 0, v___x_2601_);
v___x_2604_ = v_reuseFailAlloc_2605_;
goto v_reusejp_2603_;
}
v_reusejp_2603_:
{
return v___x_2604_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___boxed(lean_object* v_a_2607_, lean_object* v_a_2608_, lean_object* v_a_2609_, lean_object* v_a_2610_, lean_object* v_a_2611_, lean_object* v_a_2612_, lean_object* v_a_2613_){
_start:
{
lean_object* v_res_2614_; 
v_res_2614_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars(v_a_2607_, v_a_2608_, v_a_2609_, v_a_2610_, v_a_2611_, v_a_2612_);
lean_dec(v_a_2612_);
lean_dec_ref(v_a_2611_);
lean_dec(v_a_2610_);
lean_dec_ref(v_a_2609_);
lean_dec(v_a_2608_);
lean_dec_ref(v_a_2607_);
return v_res_2614_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg(lean_object* v_fvarId_2615_, lean_object* v_k_2616_, lean_object* v_n_2617_, lean_object* v_a_2618_){
_start:
{
lean_object* v___x_2620_; uint8_t v___x_2621_; 
v___x_2620_ = lean_unsigned_to_nat(0u);
v___x_2621_ = lean_nat_dec_eq(v_n_2617_, v___x_2620_);
if (v___x_2621_ == 0)
{
lean_object* v_varMap_2622_; lean_object* v___f_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; uint8_t v_isDefiniteRef_2626_; uint8_t v_persistent_2627_; uint8_t v___y_2629_; 
v_varMap_2622_ = lean_ctor_get(v_a_2618_, 3);
v___f_2623_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_2624_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_fvarId_2615_);
lean_inc(v_varMap_2622_);
v___x_2625_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_2623_, v___x_2624_, v_varMap_2622_, v_fvarId_2615_);
v_isDefiniteRef_2626_ = lean_ctor_get_uint8(v___x_2625_, sizeof(void*)*2 + 1);
v_persistent_2627_ = lean_ctor_get_uint8(v___x_2625_, sizeof(void*)*2 + 2);
lean_dec(v___x_2625_);
if (v_isDefiniteRef_2626_ == 0)
{
uint8_t v___x_2632_; 
v___x_2632_ = 1;
v___y_2629_ = v___x_2632_;
goto v___jp_2628_;
}
else
{
v___y_2629_ = v___x_2621_;
goto v___jp_2628_;
}
v___jp_2628_:
{
lean_object* v___x_2630_; lean_object* v___x_2631_; 
v___x_2630_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_2630_, 0, v_fvarId_2615_);
lean_ctor_set(v___x_2630_, 1, v_n_2617_);
lean_ctor_set(v___x_2630_, 2, v_k_2616_);
lean_ctor_set_uint8(v___x_2630_, sizeof(void*)*3, v___y_2629_);
lean_ctor_set_uint8(v___x_2630_, sizeof(void*)*3 + 1, v_persistent_2627_);
v___x_2631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2631_, 0, v___x_2630_);
return v___x_2631_;
}
}
else
{
lean_object* v___x_2633_; 
lean_dec(v_n_2617_);
lean_dec(v_fvarId_2615_);
v___x_2633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2633_, 0, v_k_2616_);
return v___x_2633_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg___boxed(lean_object* v_fvarId_2634_, lean_object* v_k_2635_, lean_object* v_n_2636_, lean_object* v_a_2637_, lean_object* v_a_2638_){
_start:
{
lean_object* v_res_2639_; 
v_res_2639_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg(v_fvarId_2634_, v_k_2635_, v_n_2636_, v_a_2637_);
lean_dec_ref(v_a_2637_);
return v_res_2639_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc(lean_object* v_fvarId_2640_, lean_object* v_k_2641_, lean_object* v_n_2642_, lean_object* v_a_2643_, lean_object* v_a_2644_, lean_object* v_a_2645_, lean_object* v_a_2646_, lean_object* v_a_2647_, lean_object* v_a_2648_){
_start:
{
lean_object* v___x_2650_; uint8_t v___x_2651_; 
v___x_2650_ = lean_unsigned_to_nat(0u);
v___x_2651_ = lean_nat_dec_eq(v_n_2642_, v___x_2650_);
if (v___x_2651_ == 0)
{
lean_object* v_varMap_2652_; lean_object* v___f_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; uint8_t v_isDefiniteRef_2656_; uint8_t v_persistent_2657_; uint8_t v___y_2659_; 
v_varMap_2652_ = lean_ctor_get(v_a_2643_, 3);
v___f_2653_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_2654_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_fvarId_2640_);
lean_inc(v_varMap_2652_);
v___x_2655_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_2653_, v___x_2654_, v_varMap_2652_, v_fvarId_2640_);
v_isDefiniteRef_2656_ = lean_ctor_get_uint8(v___x_2655_, sizeof(void*)*2 + 1);
v_persistent_2657_ = lean_ctor_get_uint8(v___x_2655_, sizeof(void*)*2 + 2);
lean_dec(v___x_2655_);
if (v_isDefiniteRef_2656_ == 0)
{
uint8_t v___x_2662_; 
v___x_2662_ = 1;
v___y_2659_ = v___x_2662_;
goto v___jp_2658_;
}
else
{
v___y_2659_ = v___x_2651_;
goto v___jp_2658_;
}
v___jp_2658_:
{
lean_object* v___x_2660_; lean_object* v___x_2661_; 
v___x_2660_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_2660_, 0, v_fvarId_2640_);
lean_ctor_set(v___x_2660_, 1, v_n_2642_);
lean_ctor_set(v___x_2660_, 2, v_k_2641_);
lean_ctor_set_uint8(v___x_2660_, sizeof(void*)*3, v___y_2659_);
lean_ctor_set_uint8(v___x_2660_, sizeof(void*)*3 + 1, v_persistent_2657_);
v___x_2661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2661_, 0, v___x_2660_);
return v___x_2661_;
}
}
else
{
lean_object* v___x_2663_; 
lean_dec(v_n_2642_);
lean_dec(v_fvarId_2640_);
v___x_2663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2663_, 0, v_k_2641_);
return v___x_2663_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___boxed(lean_object* v_fvarId_2664_, lean_object* v_k_2665_, lean_object* v_n_2666_, lean_object* v_a_2667_, lean_object* v_a_2668_, lean_object* v_a_2669_, lean_object* v_a_2670_, lean_object* v_a_2671_, lean_object* v_a_2672_, lean_object* v_a_2673_){
_start:
{
lean_object* v_res_2674_; 
v_res_2674_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc(v_fvarId_2664_, v_k_2665_, v_n_2666_, v_a_2667_, v_a_2668_, v_a_2669_, v_a_2670_, v_a_2671_, v_a_2672_);
lean_dec(v_a_2672_);
lean_dec_ref(v_a_2671_);
lean_dec(v_a_2670_);
lean_dec_ref(v_a_2669_);
lean_dec(v_a_2668_);
lean_dec_ref(v_a_2667_);
return v_res_2674_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0_spec__0(lean_object* v_msg_2675_){
_start:
{
lean_object* v___x_2676_; lean_object* v___x_2677_; 
v___x_2676_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
v___x_2677_ = lean_panic_fn_borrowed(v___x_2676_, v_msg_2675_);
return v___x_2677_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(lean_object* v_t_2678_, lean_object* v_k_2679_){
_start:
{
if (!lean_is_scalar(v_t_2678_))
{
lean_object* v_k_2680_; lean_object* v_v_2681_; lean_object* v_l_2682_; lean_object* v_r_2683_; uint8_t v___x_2684_; 
v_k_2680_ = lean_ctor_get(v_t_2678_, 1);
v_v_2681_ = lean_ctor_get(v_t_2678_, 2);
v_l_2682_ = lean_ctor_get(v_t_2678_, 3);
v_r_2683_ = lean_ctor_get(v_t_2678_, 4);
v___x_2684_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2679_, v_k_2680_);
switch(v___x_2684_)
{
case 0:
{
v_t_2678_ = v_l_2682_;
goto _start;
}
case 1:
{
lean_inc(v_v_2681_);
return v_v_2681_;
}
case 2:
{
v_t_2678_ = v_r_2683_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2687_; lean_object* v___x_2688_; 
v___x_2687_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3);
v___x_2688_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0_spec__0(v___x_2687_);
return v___x_2688_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0___boxed(lean_object* v_t_2689_, lean_object* v_k_2690_){
_start:
{
lean_object* v_res_2691_; 
v_res_2691_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_t_2689_, v_k_2690_);
lean_dec(v_k_2690_);
lean_dec(v_t_2689_);
return v_res_2691_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(lean_object* v_fvarId_2692_, lean_object* v_k_2693_, lean_object* v_a_2694_){
_start:
{
lean_object* v_varMap_2696_; lean_object* v___x_2697_; lean_object* v_ctorInfo_2698_; 
v_varMap_2696_ = lean_ctor_get(v_a_2694_, 3);
v___x_2697_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_2696_, v_fvarId_2692_);
v_ctorInfo_2698_ = lean_ctor_get(v___x_2697_, 1);
lean_inc(v_ctorInfo_2698_);
if (!lean_is_scalar(v_ctorInfo_2698_))
{
uint8_t v_persistent_2709_; lean_object* v_val_2710_; lean_object* v___x_2712_; uint8_t v_isShared_2713_; uint8_t v_isSharedCheck_2724_; 
v_persistent_2709_ = lean_ctor_get_uint8(v___x_2697_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_2697_);
v_val_2710_ = lean_ctor_get(v_ctorInfo_2698_, 0);
v_isSharedCheck_2724_ = !lean_is_exclusive(v_ctorInfo_2698_);
if (v_isSharedCheck_2724_ == 0)
{
v___x_2712_ = v_ctorInfo_2698_;
v_isShared_2713_ = v_isSharedCheck_2724_;
goto v_resetjp_2711_;
}
else
{
lean_inc(v_val_2710_);
lean_dec(v_ctorInfo_2698_);
v___x_2712_ = lean_box(0);
v_isShared_2713_ = v_isSharedCheck_2724_;
goto v_resetjp_2711_;
}
v_resetjp_2711_:
{
uint8_t v___x_2714_; 
v___x_2714_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_val_2710_);
if (v___x_2714_ == 0)
{
lean_object* v___x_2715_; 
lean_del_object(v___x_2712_);
lean_dec(v_val_2710_);
lean_dec(v_fvarId_2692_);
v___x_2715_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2715_, 0, v_k_2693_);
return v___x_2715_;
}
else
{
lean_object* v_size_2716_; lean_object* v___x_2717_; uint8_t v___x_2718_; lean_object* v___x_2720_; 
v_size_2716_ = lean_ctor_get(v_val_2710_, 2);
lean_inc(v_size_2716_);
lean_dec(v_val_2710_);
v___x_2717_ = lean_unsigned_to_nat(1u);
v___x_2718_ = 0;
if (v_isShared_2713_ == 0)
{
lean_ctor_set(v___x_2712_, 0, v_size_2716_);
v___x_2720_ = v___x_2712_;
goto v_reusejp_2719_;
}
else
{
lean_object* v_reuseFailAlloc_2723_; 
v_reuseFailAlloc_2723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2723_, 0, v_size_2716_);
v___x_2720_ = v_reuseFailAlloc_2723_;
goto v_reusejp_2719_;
}
v_reusejp_2719_:
{
lean_object* v___x_2721_; lean_object* v___x_2722_; 
v___x_2721_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_2721_, 0, v_fvarId_2692_);
lean_ctor_set(v___x_2721_, 1, v___x_2717_);
lean_ctor_set(v___x_2721_, 2, v___x_2720_);
lean_ctor_set(v___x_2721_, 3, v_k_2693_);
lean_ctor_set_uint8(v___x_2721_, sizeof(void*)*4, v___x_2718_);
lean_ctor_set_uint8(v___x_2721_, sizeof(void*)*4 + 1, v_persistent_2709_);
v___x_2722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2722_, 0, v___x_2721_);
return v___x_2722_;
}
}
}
}
else
{
uint8_t v_isDefiniteRef_2699_; uint8_t v_persistent_2700_; lean_object* v___x_2701_; uint8_t v___y_2703_; 
v_isDefiniteRef_2699_ = lean_ctor_get_uint8(v___x_2697_, sizeof(void*)*2 + 1);
v_persistent_2700_ = lean_ctor_get_uint8(v___x_2697_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_2697_);
v___x_2701_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_2699_ == 0)
{
uint8_t v___x_2707_; 
v___x_2707_ = 1;
v___y_2703_ = v___x_2707_;
goto v___jp_2702_;
}
else
{
uint8_t v___x_2708_; 
v___x_2708_ = 0;
v___y_2703_ = v___x_2708_;
goto v___jp_2702_;
}
v___jp_2702_:
{
lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; 
v___x_2704_ = lean_box(0);
v___x_2705_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_2705_, 0, v_fvarId_2692_);
lean_ctor_set(v___x_2705_, 1, v___x_2701_);
lean_ctor_set(v___x_2705_, 2, v___x_2704_);
lean_ctor_set(v___x_2705_, 3, v_k_2693_);
lean_ctor_set_uint8(v___x_2705_, sizeof(void*)*4, v___y_2703_);
lean_ctor_set_uint8(v___x_2705_, sizeof(void*)*4 + 1, v_persistent_2700_);
v___x_2706_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2706_, 0, v___x_2705_);
return v___x_2706_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg___boxed(lean_object* v_fvarId_2725_, lean_object* v_k_2726_, lean_object* v_a_2727_, lean_object* v_a_2728_){
_start:
{
lean_object* v_res_2729_; 
v_res_2729_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_2725_, v_k_2726_, v_a_2727_);
lean_dec_ref(v_a_2727_);
return v_res_2729_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec(lean_object* v_fvarId_2730_, lean_object* v_k_2731_, lean_object* v_a_2732_, lean_object* v_a_2733_, lean_object* v_a_2734_, lean_object* v_a_2735_, lean_object* v_a_2736_, lean_object* v_a_2737_){
_start:
{
lean_object* v___x_2739_; 
v___x_2739_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_2730_, v_k_2731_, v_a_2732_);
return v___x_2739_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___boxed(lean_object* v_fvarId_2740_, lean_object* v_k_2741_, lean_object* v_a_2742_, lean_object* v_a_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_, lean_object* v_a_2746_, lean_object* v_a_2747_, lean_object* v_a_2748_){
_start:
{
lean_object* v_res_2749_; 
v_res_2749_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec(v_fvarId_2740_, v_k_2741_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_, v_a_2746_, v_a_2747_);
lean_dec(v_a_2747_);
lean_dec_ref(v_a_2746_);
lean_dec(v_a_2745_);
lean_dec_ref(v_a_2744_);
lean_dec(v_a_2743_);
lean_dec_ref(v_a_2742_);
return v_res_2749_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(lean_object* v_x_2750_, lean_object* v_x_2751_){
_start:
{
lean_object* v_snd_2752_; lean_object* v_snd_2753_; uint8_t v___x_2754_; 
v_snd_2752_ = lean_ctor_get(v_x_2750_, 1);
v_snd_2753_ = lean_ctor_get(v_x_2751_, 1);
v___x_2754_ = lean_nat_dec_lt(v_snd_2752_, v_snd_2753_);
return v___x_2754_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0___boxed(lean_object* v_x_2755_, lean_object* v_x_2756_){
_start:
{
uint8_t v_res_2757_; lean_object* v_r_2758_; 
v_res_2757_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(v_x_2755_, v_x_2756_);
lean_dec_ref(v_x_2756_);
lean_dec_ref(v_x_2755_);
v_r_2758_ = lean_box(v_res_2757_);
return v_r_2758_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(lean_object* v_as_2759_, size_t v_lo_2760_, size_t v_hi_2761_, size_t v_i_2762_, size_t v_k_2763_){
_start:
{
uint8_t v___x_2764_; 
v___x_2764_ = lean_usize_dec_lt(v_k_2763_, v_hi_2761_);
if (v___x_2764_ == 0)
{
uint8_t v___x_2765_; 
v___x_2765_ = lean_usize_dec_eq(v_lo_2760_, v_hi_2761_);
if (v___x_2765_ == 0)
{
lean_object* v_as_2766_; uint8_t v___x_2767_; 
v_as_2766_ = lean_array_uswap(v_as_2759_, v_i_2762_, v_hi_2761_);
v___x_2767_ = lean_usize_dec_le(v_hi_2761_, v_i_2762_);
if (v___x_2767_ == 0)
{
lean_object* v___x_2768_; size_t v___x_2769_; size_t v___x_2770_; 
v___x_2768_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_as_2766_, v_lo_2760_, v_i_2762_, v_lo_2760_, v_lo_2760_);
v___x_2769_ = ((size_t)1ULL);
v___x_2770_ = lean_usize_add(v_i_2762_, v___x_2769_);
v_as_2759_ = v___x_2768_;
v_lo_2760_ = v___x_2770_;
v_i_2762_ = v___x_2770_;
v_k_2763_ = v___x_2770_;
goto _start;
}
else
{
return v_as_2766_;
}
}
else
{
return v_as_2759_;
}
}
else
{
lean_object* v___y_2773_; uint8_t v___x_2785_; 
v___x_2785_ = lean_usize_dec_eq(v_k_2763_, v_lo_2760_);
if (v___x_2785_ == 0)
{
v___y_2773_ = v_as_2759_;
goto v___jp_2772_;
}
else
{
size_t v___x_2786_; size_t v___x_2787_; size_t v___x_2788_; size_t v_mid_2789_; lean_object* v___y_2791_; lean_object* v___y_2797_; lean_object* v___x_2802_; lean_object* v___x_2803_; uint8_t v___x_2804_; 
v___x_2786_ = lean_usize_sub(v_hi_2761_, v_lo_2760_);
v___x_2787_ = ((size_t)1ULL);
v___x_2788_ = lean_usize_shift_right(v___x_2786_, v___x_2787_);
v_mid_2789_ = lean_usize_add(v_lo_2760_, v___x_2788_);
v___x_2802_ = lean_array_uget_borrowed(v_as_2759_, v_mid_2789_);
v___x_2803_ = lean_array_uget_borrowed(v_as_2759_, v_lo_2760_);
v___x_2804_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(v___x_2802_, v___x_2803_);
if (v___x_2804_ == 0)
{
v___y_2797_ = v_as_2759_;
goto v___jp_2796_;
}
else
{
lean_object* v___x_2805_; 
v___x_2805_ = lean_array_uswap(v_as_2759_, v_lo_2760_, v_mid_2789_);
v___y_2797_ = v___x_2805_;
goto v___jp_2796_;
}
v___jp_2790_:
{
lean_object* v___x_2792_; lean_object* v___x_2793_; uint8_t v___x_2794_; 
v___x_2792_ = lean_array_uget_borrowed(v___y_2791_, v_mid_2789_);
v___x_2793_ = lean_array_uget_borrowed(v___y_2791_, v_hi_2761_);
v___x_2794_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(v___x_2792_, v___x_2793_);
if (v___x_2794_ == 0)
{
v___y_2773_ = v___y_2791_;
goto v___jp_2772_;
}
else
{
lean_object* v___x_2795_; 
v___x_2795_ = lean_array_uswap(v___y_2791_, v_mid_2789_, v_hi_2761_);
v___y_2773_ = v___x_2795_;
goto v___jp_2772_;
}
}
v___jp_2796_:
{
lean_object* v___x_2798_; lean_object* v___x_2799_; uint8_t v___x_2800_; 
v___x_2798_ = lean_array_uget_borrowed(v___y_2797_, v_hi_2761_);
v___x_2799_ = lean_array_uget_borrowed(v___y_2797_, v_lo_2760_);
v___x_2800_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(v___x_2798_, v___x_2799_);
if (v___x_2800_ == 0)
{
v___y_2791_ = v___y_2797_;
goto v___jp_2790_;
}
else
{
lean_object* v___x_2801_; 
v___x_2801_ = lean_array_uswap(v___y_2797_, v_lo_2760_, v_hi_2761_);
v___y_2791_ = v___x_2801_;
goto v___jp_2790_;
}
}
}
v___jp_2772_:
{
lean_object* v___x_2774_; lean_object* v___x_2775_; uint8_t v___x_2776_; 
v___x_2774_ = lean_array_uget_borrowed(v___y_2773_, v_k_2763_);
v___x_2775_ = lean_array_uget_borrowed(v___y_2773_, v_hi_2761_);
v___x_2776_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___lam__0(v___x_2774_, v___x_2775_);
if (v___x_2776_ == 0)
{
size_t v___x_2777_; size_t v___x_2778_; 
v___x_2777_ = ((size_t)1ULL);
v___x_2778_ = lean_usize_add(v_k_2763_, v___x_2777_);
v_as_2759_ = v___y_2773_;
v_k_2763_ = v___x_2778_;
goto _start;
}
else
{
lean_object* v___x_2780_; size_t v___x_2781_; size_t v___x_2782_; size_t v___x_2783_; 
v___x_2780_ = lean_array_uswap(v___y_2773_, v_i_2762_, v_k_2763_);
v___x_2781_ = ((size_t)1ULL);
v___x_2782_ = lean_usize_add(v_i_2762_, v___x_2781_);
v___x_2783_ = lean_usize_add(v_k_2763_, v___x_2781_);
v_as_2759_ = v___x_2780_;
v_i_2762_ = v___x_2782_;
v_k_2763_ = v___x_2783_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___boxed(lean_object* v_as_2806_, lean_object* v_lo_2807_, lean_object* v_hi_2808_, lean_object* v_i_2809_, lean_object* v_k_2810_){
_start:
{
size_t v_lo_boxed_2811_; size_t v_hi_boxed_2812_; size_t v_i_boxed_2813_; size_t v_k_boxed_2814_; lean_object* v_res_2815_; 
v_lo_boxed_2811_ = lean_unbox_usize(v_lo_2807_);
lean_dec(v_lo_2807_);
v_hi_boxed_2812_ = lean_unbox_usize(v_hi_2808_);
lean_dec(v_hi_2808_);
v_i_boxed_2813_ = lean_unbox_usize(v_i_2809_);
lean_dec(v_i_2809_);
v_k_boxed_2814_ = lean_unbox_usize(v_k_2810_);
lean_dec(v_k_2810_);
v_res_2815_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_as_2806_, v_lo_boxed_2811_, v_hi_boxed_2812_, v_i_boxed_2813_, v_k_boxed_2814_);
return v_res_2815_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(lean_object* v_altLiveVars_2816_, lean_object* v_a_2817_, lean_object* v_a_2818_, lean_object* v___y_2819_, lean_object* v___y_2820_){
_start:
{
if (!lean_is_scalar(v_a_2817_))
{
lean_object* v_key_2824_; lean_object* v_tail_2825_; lean_object* v_fst_2826_; lean_object* v_snd_2827_; lean_object* v___x_2829_; uint8_t v_isShared_2830_; uint8_t v_isSharedCheck_2878_; 
v_key_2824_ = lean_ctor_get(v_a_2817_, 0);
v_tail_2825_ = lean_ctor_get(v_a_2817_, 2);
v_fst_2826_ = lean_ctor_get(v_a_2818_, 0);
v_snd_2827_ = lean_ctor_get(v_a_2818_, 1);
v_isSharedCheck_2878_ = !lean_is_exclusive(v_a_2818_);
if (v_isSharedCheck_2878_ == 0)
{
v___x_2829_ = v_a_2818_;
v_isShared_2830_ = v_isSharedCheck_2878_;
goto v_resetjp_2828_;
}
else
{
lean_inc(v_snd_2827_);
lean_inc(v_fst_2826_);
lean_dec(v_a_2818_);
v___x_2829_ = lean_box(0);
v_isShared_2830_ = v_isSharedCheck_2878_;
goto v_resetjp_2828_;
}
v_resetjp_2828_:
{
lean_object* v_varMap_2831_; lean_object* v_vars_2832_; lean_object* v_borrows_2833_; lean_object* v___x_2834_; uint8_t v___x_2835_; 
v_varMap_2831_ = lean_ctor_get(v___y_2819_, 3);
v_vars_2832_ = lean_ctor_get(v_altLiveVars_2816_, 0);
v_borrows_2833_ = lean_ctor_get(v_altLiveVars_2816_, 1);
v___x_2834_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_2831_, v_key_2824_);
v___x_2835_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2832_, v_key_2824_);
if (v___x_2835_ == 0)
{
lean_object* v___x_2836_; uint8_t v_isPossibleRef_2842_; 
v___x_2836_ = lean_st_ref_get(v___y_2820_);
v_isPossibleRef_2842_ = lean_ctor_get_uint8(v___x_2834_, sizeof(void*)*2);
if (v_isPossibleRef_2842_ == 0)
{
lean_dec(v___x_2836_);
lean_dec_ref(v___x_2834_);
goto v___jp_2837_;
}
else
{
lean_object* v_idx_2843_; lean_object* v_borrows_2844_; lean_object* v___x_2846_; uint8_t v_isShared_2847_; uint8_t v_isSharedCheck_2855_; 
v_idx_2843_ = lean_ctor_get(v___x_2834_, 0);
lean_inc(v_idx_2843_);
lean_dec_ref(v___x_2834_);
v_borrows_2844_ = lean_ctor_get(v___x_2836_, 1);
v_isSharedCheck_2855_ = !lean_is_exclusive(v___x_2836_);
if (v_isSharedCheck_2855_ == 0)
{
lean_object* v_unused_2856_; 
v_unused_2856_ = lean_ctor_get(v___x_2836_, 0);
lean_dec(v_unused_2856_);
v___x_2846_ = v___x_2836_;
v_isShared_2847_ = v_isSharedCheck_2855_;
goto v_resetjp_2845_;
}
else
{
lean_inc(v_borrows_2844_);
lean_dec(v___x_2836_);
v___x_2846_ = lean_box(0);
v_isShared_2847_ = v_isSharedCheck_2855_;
goto v_resetjp_2845_;
}
v_resetjp_2845_:
{
uint8_t v___x_2848_; 
v___x_2848_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_2844_, v_key_2824_);
lean_dec_ref(v_borrows_2844_);
if (v___x_2848_ == 0)
{
lean_object* v___x_2850_; 
lean_del_object(v___x_2829_);
lean_inc(v_key_2824_);
if (v_isShared_2847_ == 0)
{
lean_ctor_set(v___x_2846_, 1, v_idx_2843_);
lean_ctor_set(v___x_2846_, 0, v_key_2824_);
v___x_2850_ = v___x_2846_;
goto v_reusejp_2849_;
}
else
{
lean_object* v_reuseFailAlloc_2854_; 
v_reuseFailAlloc_2854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2854_, 0, v_key_2824_);
lean_ctor_set(v_reuseFailAlloc_2854_, 1, v_idx_2843_);
v___x_2850_ = v_reuseFailAlloc_2854_;
goto v_reusejp_2849_;
}
v_reusejp_2849_:
{
lean_object* v___x_2851_; lean_object* v___x_2852_; 
v___x_2851_ = lean_array_push(v_snd_2827_, v___x_2850_);
v___x_2852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2852_, 0, v_fst_2826_);
lean_ctor_set(v___x_2852_, 1, v___x_2851_);
v_a_2817_ = v_tail_2825_;
v_a_2818_ = v___x_2852_;
goto _start;
}
}
else
{
lean_del_object(v___x_2846_);
lean_dec(v_idx_2843_);
goto v___jp_2837_;
}
}
}
v___jp_2837_:
{
lean_object* v___x_2839_; 
if (v_isShared_2830_ == 0)
{
v___x_2839_ = v___x_2829_;
goto v_reusejp_2838_;
}
else
{
lean_object* v_reuseFailAlloc_2841_; 
v_reuseFailAlloc_2841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2841_, 0, v_fst_2826_);
lean_ctor_set(v_reuseFailAlloc_2841_, 1, v_snd_2827_);
v___x_2839_ = v_reuseFailAlloc_2841_;
goto v_reusejp_2838_;
}
v_reusejp_2838_:
{
v_a_2817_ = v_tail_2825_;
v_a_2818_ = v___x_2839_;
goto _start;
}
}
}
else
{
lean_object* v___x_2857_; lean_object* v_borrows_2863_; lean_object* v___x_2865_; uint8_t v_isShared_2866_; uint8_t v_isSharedCheck_2876_; 
v___x_2857_ = lean_st_ref_get(v___y_2820_);
v_borrows_2863_ = lean_ctor_get(v___x_2857_, 1);
v_isSharedCheck_2876_ = !lean_is_exclusive(v___x_2857_);
if (v_isSharedCheck_2876_ == 0)
{
lean_object* v_unused_2877_; 
v_unused_2877_ = lean_ctor_get(v___x_2857_, 0);
lean_dec(v_unused_2877_);
v___x_2865_ = v___x_2857_;
v_isShared_2866_ = v_isSharedCheck_2876_;
goto v_resetjp_2864_;
}
else
{
lean_inc(v_borrows_2863_);
lean_dec(v___x_2857_);
v___x_2865_ = lean_box(0);
v_isShared_2866_ = v_isSharedCheck_2876_;
goto v_resetjp_2864_;
}
v___jp_2858_:
{
lean_object* v___x_2860_; 
if (v_isShared_2830_ == 0)
{
v___x_2860_ = v___x_2829_;
goto v_reusejp_2859_;
}
else
{
lean_object* v_reuseFailAlloc_2862_; 
v_reuseFailAlloc_2862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2862_, 0, v_fst_2826_);
lean_ctor_set(v_reuseFailAlloc_2862_, 1, v_snd_2827_);
v___x_2860_ = v_reuseFailAlloc_2862_;
goto v_reusejp_2859_;
}
v_reusejp_2859_:
{
v_a_2817_ = v_tail_2825_;
v_a_2818_ = v___x_2860_;
goto _start;
}
}
v_resetjp_2864_:
{
uint8_t v___x_2867_; 
v___x_2867_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_2863_, v_key_2824_);
lean_dec_ref(v_borrows_2863_);
if (v___x_2867_ == 0)
{
lean_del_object(v___x_2865_);
lean_dec_ref(v___x_2834_);
goto v___jp_2858_;
}
else
{
uint8_t v___x_2868_; 
v___x_2868_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_2833_, v_key_2824_);
if (v___x_2868_ == 0)
{
lean_object* v_idx_2869_; lean_object* v___x_2871_; 
lean_del_object(v___x_2829_);
v_idx_2869_ = lean_ctor_get(v___x_2834_, 0);
lean_inc(v_idx_2869_);
lean_dec_ref(v___x_2834_);
lean_inc(v_key_2824_);
if (v_isShared_2866_ == 0)
{
lean_ctor_set(v___x_2865_, 1, v_idx_2869_);
lean_ctor_set(v___x_2865_, 0, v_key_2824_);
v___x_2871_ = v___x_2865_;
goto v_reusejp_2870_;
}
else
{
lean_object* v_reuseFailAlloc_2875_; 
v_reuseFailAlloc_2875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2875_, 0, v_key_2824_);
lean_ctor_set(v_reuseFailAlloc_2875_, 1, v_idx_2869_);
v___x_2871_ = v_reuseFailAlloc_2875_;
goto v_reusejp_2870_;
}
v_reusejp_2870_:
{
lean_object* v___x_2872_; lean_object* v___x_2873_; 
v___x_2872_ = lean_array_push(v_fst_2826_, v___x_2871_);
v___x_2873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2873_, 0, v___x_2872_);
lean_ctor_set(v___x_2873_, 1, v_snd_2827_);
v_a_2817_ = v_tail_2825_;
v_a_2818_ = v___x_2873_;
goto _start;
}
}
else
{
lean_del_object(v___x_2865_);
lean_dec_ref(v___x_2834_);
goto v___jp_2858_;
}
}
}
}
}
}
else
{
lean_object* v___x_2822_; lean_object* v___x_2823_; 
v___x_2822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2822_, 0, v_a_2818_);
v___x_2823_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2823_, 0, v___x_2822_);
return v___x_2823_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg___boxed(lean_object* v_altLiveVars_2879_, lean_object* v_a_2880_, lean_object* v_a_2881_, lean_object* v___y_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_){
_start:
{
lean_object* v_res_2885_; 
v_res_2885_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(v_altLiveVars_2879_, v_a_2880_, v_a_2881_, v___y_2882_, v___y_2883_);
lean_dec(v___y_2883_);
lean_dec_ref(v___y_2882_);
lean_dec(v_a_2880_);
lean_dec_ref(v_altLiveVars_2879_);
return v_res_2885_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(lean_object* v_altLiveVars_2886_, lean_object* v_as_2887_, size_t v_sz_2888_, size_t v_i_2889_, lean_object* v_b_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_){
_start:
{
uint8_t v___x_2898_; 
v___x_2898_ = lean_usize_dec_lt(v_i_2889_, v_sz_2888_);
if (v___x_2898_ == 0)
{
lean_object* v___x_2899_; 
v___x_2899_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2899_, 0, v_b_2890_);
return v___x_2899_;
}
else
{
lean_object* v_a_2900_; lean_object* v___x_2901_; 
v_a_2900_ = lean_array_uget_borrowed(v_as_2887_, v_i_2889_);
v___x_2901_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(v_altLiveVars_2886_, v_a_2900_, v_b_2890_, v___y_2891_, v___y_2892_);
if (lean_ptr_tag(v___x_2901_) == 0)
{
lean_object* v_a_2902_; lean_object* v___x_2904_; uint8_t v_isShared_2905_; uint8_t v_isSharedCheck_2914_; 
v_a_2902_ = lean_ctor_get(v___x_2901_, 0);
v_isSharedCheck_2914_ = !lean_is_exclusive(v___x_2901_);
if (v_isSharedCheck_2914_ == 0)
{
v___x_2904_ = v___x_2901_;
v_isShared_2905_ = v_isSharedCheck_2914_;
goto v_resetjp_2903_;
}
else
{
lean_inc(v_a_2902_);
lean_dec(v___x_2901_);
v___x_2904_ = lean_box(0);
v_isShared_2905_ = v_isSharedCheck_2914_;
goto v_resetjp_2903_;
}
v_resetjp_2903_:
{
if (lean_obj_tag(v_a_2902_) == 0)
{
lean_object* v_a_2906_; lean_object* v___x_2908_; 
v_a_2906_ = lean_ctor_get(v_a_2902_, 0);
lean_inc(v_a_2906_);
lean_dec_ref_known(v_a_2902_, 1);
if (v_isShared_2905_ == 0)
{
lean_ctor_set(v___x_2904_, 0, v_a_2906_);
v___x_2908_ = v___x_2904_;
goto v_reusejp_2907_;
}
else
{
lean_object* v_reuseFailAlloc_2909_; 
v_reuseFailAlloc_2909_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2909_, 0, v_a_2906_);
v___x_2908_ = v_reuseFailAlloc_2909_;
goto v_reusejp_2907_;
}
v_reusejp_2907_:
{
return v___x_2908_;
}
}
else
{
lean_object* v_a_2910_; size_t v___x_2911_; size_t v___x_2912_; 
lean_del_object(v___x_2904_);
v_a_2910_ = lean_ctor_get(v_a_2902_, 0);
lean_inc(v_a_2910_);
lean_dec_ref_known(v_a_2902_, 1);
v___x_2911_ = ((size_t)1ULL);
v___x_2912_ = lean_usize_add(v_i_2889_, v___x_2911_);
v_i_2889_ = v___x_2912_;
v_b_2890_ = v_a_2910_;
goto _start;
}
}
}
else
{
lean_object* v_a_2915_; lean_object* v___x_2917_; uint8_t v_isShared_2918_; uint8_t v_isSharedCheck_2922_; 
v_a_2915_ = lean_ctor_get(v___x_2901_, 0);
v_isSharedCheck_2922_ = !lean_is_exclusive(v___x_2901_);
if (v_isSharedCheck_2922_ == 0)
{
v___x_2917_ = v___x_2901_;
v_isShared_2918_ = v_isSharedCheck_2922_;
goto v_resetjp_2916_;
}
else
{
lean_inc(v_a_2915_);
lean_dec(v___x_2901_);
v___x_2917_ = lean_box(0);
v_isShared_2918_ = v_isSharedCheck_2922_;
goto v_resetjp_2916_;
}
v_resetjp_2916_:
{
lean_object* v___x_2920_; 
if (v_isShared_2918_ == 0)
{
v___x_2920_ = v___x_2917_;
goto v_reusejp_2919_;
}
else
{
lean_object* v_reuseFailAlloc_2921_; 
v_reuseFailAlloc_2921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2921_, 0, v_a_2915_);
v___x_2920_ = v_reuseFailAlloc_2921_;
goto v_reusejp_2919_;
}
v_reusejp_2919_:
{
return v___x_2920_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1___boxed(lean_object* v_altLiveVars_2923_, lean_object* v_as_2924_, lean_object* v_sz_2925_, lean_object* v_i_2926_, lean_object* v_b_2927_, lean_object* v___y_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_){
_start:
{
size_t v_sz_boxed_2935_; size_t v_i_boxed_2936_; lean_object* v_res_2937_; 
v_sz_boxed_2935_ = lean_unbox_usize(v_sz_2925_);
lean_dec(v_sz_2925_);
v_i_boxed_2936_ = lean_unbox_usize(v_i_2926_);
lean_dec(v_i_2926_);
v_res_2937_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(v_altLiveVars_2923_, v_as_2924_, v_sz_boxed_2935_, v_i_boxed_2936_, v_b_2927_, v___y_2928_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_, v___y_2933_);
lean_dec(v___y_2933_);
lean_dec_ref(v___y_2932_);
lean_dec(v___y_2931_);
lean_dec_ref(v___y_2930_);
lean_dec(v___y_2929_);
lean_dec_ref(v___y_2928_);
lean_dec_ref(v_as_2924_);
lean_dec_ref(v_altLiveVars_2923_);
return v_res_2937_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(lean_object* v_as_2938_, size_t v_i_2939_, size_t v_stop_2940_, lean_object* v_b_2941_, lean_object* v___y_2942_){
_start:
{
uint8_t v___x_2944_; 
v___x_2944_ = lean_usize_dec_eq(v_i_2939_, v_stop_2940_);
if (v___x_2944_ == 0)
{
lean_object* v___x_2945_; lean_object* v_fst_2946_; lean_object* v___x_2947_; 
v___x_2945_ = lean_array_uget_borrowed(v_as_2938_, v_i_2939_);
v_fst_2946_ = lean_ctor_get(v___x_2945_, 0);
lean_inc(v_fst_2946_);
v___x_2947_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fst_2946_, v_b_2941_, v___y_2942_);
if (lean_ptr_tag(v___x_2947_) == 0)
{
lean_object* v_a_2948_; size_t v___x_2949_; size_t v___x_2950_; 
v_a_2948_ = lean_ctor_get(v___x_2947_, 0);
lean_inc(v_a_2948_);
lean_dec_ref_known(v___x_2947_, 1);
v___x_2949_ = ((size_t)1ULL);
v___x_2950_ = lean_usize_add(v_i_2939_, v___x_2949_);
v_i_2939_ = v___x_2950_;
v_b_2941_ = v_a_2948_;
goto _start;
}
else
{
return v___x_2947_;
}
}
else
{
lean_object* v___x_2952_; 
v___x_2952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2952_, 0, v_b_2941_);
return v___x_2952_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg___boxed(lean_object* v_as_2953_, lean_object* v_i_2954_, lean_object* v_stop_2955_, lean_object* v_b_2956_, lean_object* v___y_2957_, lean_object* v___y_2958_){
_start:
{
size_t v_i_boxed_2959_; size_t v_stop_boxed_2960_; lean_object* v_res_2961_; 
v_i_boxed_2959_ = lean_unbox_usize(v_i_2954_);
lean_dec(v_i_2954_);
v_stop_boxed_2960_ = lean_unbox_usize(v_stop_2955_);
lean_dec(v_stop_2955_);
v_res_2961_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(v_as_2953_, v_i_boxed_2959_, v_stop_boxed_2960_, v_b_2956_, v___y_2957_);
lean_dec_ref(v___y_2957_);
lean_dec_ref(v_as_2953_);
return v_res_2961_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(lean_object* v_as_2962_, size_t v_i_2963_, size_t v_stop_2964_, lean_object* v_b_2965_, lean_object* v___y_2966_){
_start:
{
uint8_t v___x_2968_; 
v___x_2968_ = lean_usize_dec_eq(v_i_2963_, v_stop_2964_);
if (v___x_2968_ == 0)
{
lean_object* v___x_2969_; lean_object* v_fst_2970_; lean_object* v_varMap_2971_; lean_object* v___x_2972_; uint8_t v_isDefiniteRef_2973_; uint8_t v_persistent_2974_; lean_object* v___x_2975_; uint8_t v___y_2977_; 
v___x_2969_ = lean_array_uget_borrowed(v_as_2962_, v_i_2963_);
v_fst_2970_ = lean_ctor_get(v___x_2969_, 0);
v_varMap_2971_ = lean_ctor_get(v___y_2966_, 3);
v___x_2972_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_2971_, v_fst_2970_);
v_isDefiniteRef_2973_ = lean_ctor_get_uint8(v___x_2972_, sizeof(void*)*2 + 1);
v_persistent_2974_ = lean_ctor_get_uint8(v___x_2972_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_2972_);
v___x_2975_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_2973_ == 0)
{
uint8_t v___x_2982_; 
v___x_2982_ = 1;
v___y_2977_ = v___x_2982_;
goto v___jp_2976_;
}
else
{
v___y_2977_ = v___x_2968_;
goto v___jp_2976_;
}
v___jp_2976_:
{
lean_object* v___x_2978_; size_t v___x_2979_; size_t v___x_2980_; 
lean_inc(v_fst_2970_);
v___x_2978_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_2978_, 0, v_fst_2970_);
lean_ctor_set(v___x_2978_, 1, v___x_2975_);
lean_ctor_set(v___x_2978_, 2, v_b_2965_);
lean_ctor_set_uint8(v___x_2978_, sizeof(void*)*3, v___y_2977_);
lean_ctor_set_uint8(v___x_2978_, sizeof(void*)*3 + 1, v_persistent_2974_);
v___x_2979_ = ((size_t)1ULL);
v___x_2980_ = lean_usize_add(v_i_2963_, v___x_2979_);
v_i_2963_ = v___x_2980_;
v_b_2965_ = v___x_2978_;
goto _start;
}
}
else
{
lean_object* v___x_2983_; 
v___x_2983_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2983_, 0, v_b_2965_);
return v___x_2983_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg___boxed(lean_object* v_as_2984_, lean_object* v_i_2985_, lean_object* v_stop_2986_, lean_object* v_b_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_){
_start:
{
size_t v_i_boxed_2990_; size_t v_stop_boxed_2991_; lean_object* v_res_2992_; 
v_i_boxed_2990_ = lean_unbox_usize(v_i_2985_);
lean_dec(v_i_2985_);
v_stop_boxed_2991_ = lean_unbox_usize(v_stop_2986_);
lean_dec(v_stop_2986_);
v_res_2992_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(v_as_2984_, v_i_boxed_2990_, v_stop_boxed_2991_, v_b_2987_, v___y_2988_);
lean_dec_ref(v___y_2988_);
lean_dec_ref(v_as_2984_);
return v_res_2992_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(lean_object* v_altLiveVars_2998_, lean_object* v_k_2999_, lean_object* v_a_3000_, lean_object* v_a_3001_, lean_object* v_a_3002_, lean_object* v_a_3003_, lean_object* v_a_3004_, lean_object* v_a_3005_){
_start:
{
lean_object* v___f_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v_vars_3010_; lean_object* v___x_3011_; lean_object* v_buckets_3012_; size_t v_sz_3013_; size_t v___x_3014_; lean_object* v___y_3016_; lean_object* v___y_3017_; lean_object* v___y_3018_; lean_object* v___x_3023_; 
v___f_3007_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__0));
v___x_3008_ = lean_unsigned_to_nat(0u);
v___x_3009_ = lean_st_ref_get(v_a_3001_);
v_vars_3010_ = lean_ctor_get(v___x_3009_, 0);
lean_inc_ref(v_vars_3010_);
lean_dec(v___x_3009_);
v___x_3011_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__2));
v_buckets_3012_ = lean_ctor_get(v_vars_3010_, 1);
lean_inc_ref(v_buckets_3012_);
lean_dec_ref(v_vars_3010_);
v_sz_3013_ = lean_array_size(v_buckets_3012_);
v___x_3014_ = ((size_t)0ULL);
v___x_3023_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(v_altLiveVars_2998_, v_buckets_3012_, v_sz_3013_, v___x_3014_, v___x_3011_, v_a_3000_, v_a_3001_, v_a_3002_, v_a_3003_, v_a_3004_, v_a_3005_);
lean_dec_ref(v_buckets_3012_);
if (lean_ptr_tag(v___x_3023_) == 0)
{
lean_object* v_a_3024_; lean_object* v___x_3026_; uint8_t v_isShared_3027_; uint8_t v_isSharedCheck_3085_; 
v_a_3024_ = lean_ctor_get(v___x_3023_, 0);
v_isSharedCheck_3085_ = !lean_is_exclusive(v___x_3023_);
if (v_isSharedCheck_3085_ == 0)
{
v___x_3026_ = v___x_3023_;
v_isShared_3027_ = v_isSharedCheck_3085_;
goto v_resetjp_3025_;
}
else
{
lean_inc(v_a_3024_);
lean_dec(v___x_3023_);
v___x_3026_ = lean_box(0);
v_isShared_3027_ = v_isSharedCheck_3085_;
goto v_resetjp_3025_;
}
v_resetjp_3025_:
{
lean_object* v_fst_3028_; lean_object* v_snd_3029_; lean_object* v___y_3031_; lean_object* v___y_3032_; lean_object* v___y_3033_; lean_object* v___y_3034_; lean_object* v___y_3035_; lean_object* v___y_3044_; lean_object* v___y_3045_; lean_object* v___y_3046_; lean_object* v___y_3047_; lean_object* v___y_3048_; lean_object* v___x_3050_; lean_object* v___y_3052_; lean_object* v_a_3053_; lean_object* v___y_3059_; lean_object* v___x_3068_; lean_object* v___y_3070_; lean_object* v___y_3071_; uint8_t v___x_3079_; 
v_fst_3028_ = lean_ctor_get(v_a_3024_, 0);
lean_inc(v_fst_3028_);
v_snd_3029_ = lean_ctor_get(v_a_3024_, 1);
lean_inc(v_snd_3029_);
lean_dec(v_a_3024_);
v___x_3050_ = lean_unsigned_to_nat(1u);
v___x_3068_ = lean_array_get_size(v_snd_3029_);
v___x_3079_ = lean_nat_dec_eq(v___x_3068_, v___x_3008_);
if (v___x_3079_ == 0)
{
lean_object* v___x_3080_; lean_object* v___y_3082_; uint8_t v___x_3084_; 
v___x_3080_ = lean_nat_sub(v___x_3068_, v___x_3050_);
v___x_3084_ = lean_nat_dec_le(v___x_3008_, v___x_3080_);
if (v___x_3084_ == 0)
{
lean_inc(v___x_3080_);
v___y_3082_ = v___x_3080_;
goto v___jp_3081_;
}
else
{
v___y_3082_ = v___x_3008_;
goto v___jp_3081_;
}
v___jp_3081_:
{
uint8_t v___x_3083_; 
v___x_3083_ = lean_nat_dec_le(v___y_3082_, v___x_3080_);
if (v___x_3083_ == 0)
{
lean_dec(v___x_3080_);
lean_inc(v___y_3082_);
v___y_3070_ = v___y_3082_;
v___y_3071_ = v___y_3082_;
goto v___jp_3069_;
}
else
{
v___y_3070_ = v___y_3082_;
v___y_3071_ = v___x_3080_;
goto v___jp_3069_;
}
}
}
else
{
v___y_3059_ = v_snd_3029_;
goto v___jp_3058_;
}
v___jp_3030_:
{
size_t v___x_3036_; lean_object* v___x_3037_; uint8_t v___x_3038_; 
v___x_3036_ = lean_usize_of_nat(v___y_3034_);
v___x_3037_ = lean_usize_to_nat(v___x_3036_);
v___x_3038_ = lean_nat_dec_eq(v___x_3037_, v___y_3034_);
lean_dec(v___x_3037_);
if (v___x_3038_ == 0)
{
lean_object* v___x_3039_; 
v___x_3039_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_3007_, v___y_3034_, v_fst_3028_, v___y_3031_, v___y_3035_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3035_);
lean_dec(v___y_3034_);
v___y_3016_ = v___y_3032_;
v___y_3017_ = v___y_3033_;
v___y_3018_ = v___x_3039_;
goto v___jp_3015_;
}
else
{
size_t v_lo_3040_; size_t v_hi_3041_; lean_object* v___x_3042_; 
lean_dec(v___y_3034_);
v_lo_3040_ = lean_usize_of_nat(v___y_3031_);
lean_dec(v___y_3031_);
v_hi_3041_ = lean_usize_of_nat(v___y_3035_);
lean_dec(v___y_3035_);
v___x_3042_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_fst_3028_, v_lo_3040_, v_hi_3041_, v_lo_3040_, v_lo_3040_);
v___y_3016_ = v___y_3032_;
v___y_3017_ = v___y_3033_;
v___y_3018_ = v___x_3042_;
goto v___jp_3015_;
}
}
v___jp_3043_:
{
uint8_t v___x_3049_; 
v___x_3049_ = lean_nat_dec_le(v___y_3048_, v___y_3044_);
if (v___x_3049_ == 0)
{
lean_dec(v___y_3044_);
lean_inc(v___y_3048_);
v___y_3031_ = v___y_3048_;
v___y_3032_ = v___y_3045_;
v___y_3033_ = v___y_3047_;
v___y_3034_ = v___y_3046_;
v___y_3035_ = v___y_3048_;
goto v___jp_3030_;
}
else
{
v___y_3031_ = v___y_3048_;
v___y_3032_ = v___y_3045_;
v___y_3033_ = v___y_3047_;
v___y_3034_ = v___y_3046_;
v___y_3035_ = v___y_3044_;
goto v___jp_3030_;
}
}
v___jp_3051_:
{
lean_object* v___x_3054_; uint8_t v___x_3055_; 
v___x_3054_ = lean_array_get_size(v_fst_3028_);
v___x_3055_ = lean_nat_dec_eq(v___x_3054_, v___x_3008_);
if (v___x_3055_ == 0)
{
lean_object* v___x_3056_; uint8_t v___x_3057_; 
v___x_3056_ = lean_nat_sub(v___x_3054_, v___x_3050_);
v___x_3057_ = lean_nat_dec_le(v___x_3008_, v___x_3056_);
if (v___x_3057_ == 0)
{
lean_inc(v___x_3056_);
v___y_3044_ = v___x_3056_;
v___y_3045_ = v___y_3052_;
v___y_3046_ = v___x_3054_;
v___y_3047_ = v_a_3053_;
v___y_3048_ = v___x_3056_;
goto v___jp_3043_;
}
else
{
v___y_3044_ = v___x_3056_;
v___y_3045_ = v___y_3052_;
v___y_3046_ = v___x_3054_;
v___y_3047_ = v_a_3053_;
v___y_3048_ = v___x_3008_;
goto v___jp_3043_;
}
}
else
{
v___y_3016_ = v___y_3052_;
v___y_3017_ = v_a_3053_;
v___y_3018_ = v_fst_3028_;
goto v___jp_3015_;
}
}
v___jp_3058_:
{
lean_object* v___x_3060_; uint8_t v___x_3061_; 
v___x_3060_ = lean_array_get_size(v___y_3059_);
v___x_3061_ = lean_nat_dec_lt(v___x_3008_, v___x_3060_);
if (v___x_3061_ == 0)
{
lean_object* v___x_3063_; 
lean_dec_ref(v___y_3059_);
lean_inc_ref(v_k_2999_);
if (v_isShared_3027_ == 0)
{
lean_ctor_set(v___x_3026_, 0, v_k_2999_);
v___x_3063_ = v___x_3026_;
goto v_reusejp_3062_;
}
else
{
lean_object* v_reuseFailAlloc_3064_; 
v_reuseFailAlloc_3064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3064_, 0, v_k_2999_);
v___x_3063_ = v_reuseFailAlloc_3064_;
goto v_reusejp_3062_;
}
v_reusejp_3062_:
{
v___y_3052_ = v___x_3063_;
v_a_3053_ = v_k_2999_;
goto v___jp_3051_;
}
}
else
{
size_t v___x_3065_; lean_object* v___x_3066_; 
lean_del_object(v___x_3026_);
v___x_3065_ = lean_usize_of_nat(v___x_3060_);
v___x_3066_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(v___y_3059_, v___x_3014_, v___x_3065_, v_k_2999_, v_a_3000_);
lean_dec_ref(v___y_3059_);
if (lean_ptr_tag(v___x_3066_) == 0)
{
lean_object* v_a_3067_; 
v_a_3067_ = lean_ctor_get(v___x_3066_, 0);
lean_inc(v_a_3067_);
v___y_3052_ = v___x_3066_;
v_a_3053_ = v_a_3067_;
goto v___jp_3051_;
}
else
{
lean_dec(v_fst_3028_);
return v___x_3066_;
}
}
}
v___jp_3069_:
{
size_t v___x_3072_; lean_object* v___x_3073_; uint8_t v___x_3074_; 
v___x_3072_ = lean_usize_of_nat(v___x_3068_);
v___x_3073_ = lean_usize_to_nat(v___x_3072_);
v___x_3074_ = lean_nat_dec_eq(v___x_3073_, v___x_3068_);
lean_dec(v___x_3073_);
if (v___x_3074_ == 0)
{
lean_object* v___x_3075_; 
v___x_3075_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_3007_, v___x_3068_, v_snd_3029_, v___y_3070_, v___y_3071_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3071_);
v___y_3059_ = v___x_3075_;
goto v___jp_3058_;
}
else
{
size_t v_lo_3076_; size_t v_hi_3077_; lean_object* v___x_3078_; 
v_lo_3076_ = lean_usize_of_nat(v___y_3070_);
lean_dec(v___y_3070_);
v_hi_3077_ = lean_usize_of_nat(v___y_3071_);
lean_dec(v___y_3071_);
v___x_3078_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_snd_3029_, v_lo_3076_, v_hi_3077_, v_lo_3076_, v_lo_3076_);
v___y_3059_ = v___x_3078_;
goto v___jp_3058_;
}
}
}
}
else
{
lean_object* v_a_3086_; lean_object* v___x_3088_; uint8_t v_isShared_3089_; uint8_t v_isSharedCheck_3093_; 
lean_dec_ref(v_k_2999_);
v_a_3086_ = lean_ctor_get(v___x_3023_, 0);
v_isSharedCheck_3093_ = !lean_is_exclusive(v___x_3023_);
if (v_isSharedCheck_3093_ == 0)
{
v___x_3088_ = v___x_3023_;
v_isShared_3089_ = v_isSharedCheck_3093_;
goto v_resetjp_3087_;
}
else
{
lean_inc(v_a_3086_);
lean_dec(v___x_3023_);
v___x_3088_ = lean_box(0);
v_isShared_3089_ = v_isSharedCheck_3093_;
goto v_resetjp_3087_;
}
v_resetjp_3087_:
{
lean_object* v___x_3091_; 
if (v_isShared_3089_ == 0)
{
v___x_3091_ = v___x_3088_;
goto v_reusejp_3090_;
}
else
{
lean_object* v_reuseFailAlloc_3092_; 
v_reuseFailAlloc_3092_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3092_, 0, v_a_3086_);
v___x_3091_ = v_reuseFailAlloc_3092_;
goto v_reusejp_3090_;
}
v_reusejp_3090_:
{
return v___x_3091_;
}
}
}
v___jp_3015_:
{
lean_object* v___x_3019_; uint8_t v___x_3020_; 
v___x_3019_ = lean_array_get_size(v___y_3018_);
v___x_3020_ = lean_nat_dec_lt(v___x_3008_, v___x_3019_);
if (v___x_3020_ == 0)
{
lean_dec_ref(v___y_3018_);
lean_dec_ref(v___y_3017_);
return v___y_3016_;
}
else
{
size_t v___x_3021_; lean_object* v___x_3022_; 
lean_dec_ref(v___y_3016_);
v___x_3021_ = lean_usize_of_nat(v___x_3019_);
v___x_3022_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(v___y_3018_, v___x_3014_, v___x_3021_, v___y_3017_, v_a_3000_);
lean_dec_ref(v___y_3018_);
return v___x_3022_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___boxed(lean_object* v_altLiveVars_3094_, lean_object* v_k_3095_, lean_object* v_a_3096_, lean_object* v_a_3097_, lean_object* v_a_3098_, lean_object* v_a_3099_, lean_object* v_a_3100_, lean_object* v_a_3101_, lean_object* v_a_3102_){
_start:
{
lean_object* v_res_3103_; 
v_res_3103_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(v_altLiveVars_3094_, v_k_3095_, v_a_3096_, v_a_3097_, v_a_3098_, v_a_3099_, v_a_3100_, v_a_3101_);
lean_dec(v_a_3101_);
lean_dec_ref(v_a_3100_);
lean_dec(v_a_3099_);
lean_dec_ref(v_a_3098_);
lean_dec(v_a_3097_);
lean_dec_ref(v_a_3096_);
lean_dec_ref(v_altLiveVars_3094_);
return v_res_3103_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0(lean_object* v_altLiveVars_3104_, lean_object* v_a_3105_, lean_object* v_a_3106_, lean_object* v___y_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_, lean_object* v___y_3110_, lean_object* v___y_3111_, lean_object* v___y_3112_){
_start:
{
lean_object* v___x_3114_; 
v___x_3114_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(v_altLiveVars_3104_, v_a_3105_, v_a_3106_, v___y_3107_, v___y_3108_);
return v___x_3114_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___boxed(lean_object* v_altLiveVars_3115_, lean_object* v_a_3116_, lean_object* v_a_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_){
_start:
{
lean_object* v_res_3125_; 
v_res_3125_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0(v_altLiveVars_3115_, v_a_3116_, v_a_3117_, v___y_3118_, v___y_3119_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_);
lean_dec(v___y_3123_);
lean_dec_ref(v___y_3122_);
lean_dec(v___y_3121_);
lean_dec_ref(v___y_3120_);
lean_dec(v___y_3119_);
lean_dec_ref(v___y_3118_);
lean_dec(v_a_3116_);
lean_dec_ref(v_altLiveVars_3115_);
return v_res_3125_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2(lean_object* v_as_3126_, size_t v_i_3127_, size_t v_stop_3128_, lean_object* v_b_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_, lean_object* v___y_3132_, lean_object* v___y_3133_, lean_object* v___y_3134_, lean_object* v___y_3135_){
_start:
{
lean_object* v___x_3137_; 
v___x_3137_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(v_as_3126_, v_i_3127_, v_stop_3128_, v_b_3129_, v___y_3130_);
return v___x_3137_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___boxed(lean_object* v_as_3138_, lean_object* v_i_3139_, lean_object* v_stop_3140_, lean_object* v_b_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_, lean_object* v___y_3144_, lean_object* v___y_3145_, lean_object* v___y_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_){
_start:
{
size_t v_i_boxed_3149_; size_t v_stop_boxed_3150_; lean_object* v_res_3151_; 
v_i_boxed_3149_ = lean_unbox_usize(v_i_3139_);
lean_dec(v_i_3139_);
v_stop_boxed_3150_ = lean_unbox_usize(v_stop_3140_);
lean_dec(v_stop_3140_);
v_res_3151_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2(v_as_3138_, v_i_boxed_3149_, v_stop_boxed_3150_, v_b_3141_, v___y_3142_, v___y_3143_, v___y_3144_, v___y_3145_, v___y_3146_, v___y_3147_);
lean_dec(v___y_3147_);
lean_dec_ref(v___y_3146_);
lean_dec(v___y_3145_);
lean_dec_ref(v___y_3144_);
lean_dec(v___y_3143_);
lean_dec_ref(v___y_3142_);
lean_dec_ref(v_as_3138_);
return v_res_3151_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3(lean_object* v_n_3152_, lean_object* v_as_3153_, size_t v_lo_3154_, size_t v_hi_3155_, size_t v_i_3156_, size_t v_k_3157_, lean_object* v_hli_3158_, lean_object* v_hik_3159_, lean_object* v_hkh_3160_, lean_object* v_hhn_3161_){
_start:
{
lean_object* v___x_3162_; 
v___x_3162_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_as_3153_, v_lo_3154_, v_hi_3155_, v_i_3156_, v_k_3157_);
return v___x_3162_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___boxed(lean_object* v_n_3163_, lean_object* v_as_3164_, lean_object* v_lo_3165_, lean_object* v_hi_3166_, lean_object* v_i_3167_, lean_object* v_k_3168_, lean_object* v_hli_3169_, lean_object* v_hik_3170_, lean_object* v_hkh_3171_, lean_object* v_hhn_3172_){
_start:
{
size_t v_lo_boxed_3173_; size_t v_hi_boxed_3174_; size_t v_i_boxed_3175_; size_t v_k_boxed_3176_; lean_object* v_res_3177_; 
v_lo_boxed_3173_ = lean_unbox_usize(v_lo_3165_);
lean_dec(v_lo_3165_);
v_hi_boxed_3174_ = lean_unbox_usize(v_hi_3166_);
lean_dec(v_hi_3166_);
v_i_boxed_3175_ = lean_unbox_usize(v_i_3167_);
lean_dec(v_i_3167_);
v_k_boxed_3176_ = lean_unbox_usize(v_k_3168_);
lean_dec(v_k_3168_);
v_res_3177_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3(v_n_3163_, v_as_3164_, v_lo_boxed_3173_, v_hi_boxed_3174_, v_i_boxed_3175_, v_k_boxed_3176_, v_hli_3169_, v_hik_3170_, v_hkh_3171_, v_hhn_3172_);
lean_dec(v_n_3163_);
return v_res_3177_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4(lean_object* v_as_3178_, size_t v_i_3179_, size_t v_stop_3180_, lean_object* v_b_3181_, lean_object* v___y_3182_, lean_object* v___y_3183_, lean_object* v___y_3184_, lean_object* v___y_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_){
_start:
{
lean_object* v___x_3189_; 
v___x_3189_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(v_as_3178_, v_i_3179_, v_stop_3180_, v_b_3181_, v___y_3182_);
return v___x_3189_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___boxed(lean_object* v_as_3190_, lean_object* v_i_3191_, lean_object* v_stop_3192_, lean_object* v_b_3193_, lean_object* v___y_3194_, lean_object* v___y_3195_, lean_object* v___y_3196_, lean_object* v___y_3197_, lean_object* v___y_3198_, lean_object* v___y_3199_, lean_object* v___y_3200_){
_start:
{
size_t v_i_boxed_3201_; size_t v_stop_boxed_3202_; lean_object* v_res_3203_; 
v_i_boxed_3201_ = lean_unbox_usize(v_i_3191_);
lean_dec(v_i_3191_);
v_stop_boxed_3202_ = lean_unbox_usize(v_stop_3192_);
lean_dec(v_stop_3192_);
v_res_3203_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4(v_as_3190_, v_i_boxed_3201_, v_stop_boxed_3202_, v_b_3193_, v___y_3194_, v___y_3195_, v___y_3196_, v___y_3197_, v___y_3198_, v___y_3199_);
lean_dec(v___y_3199_);
lean_dec_ref(v___y_3198_);
lean_dec(v___y_3197_);
lean_dec_ref(v___y_3196_);
lean_dec(v___y_3195_);
lean_dec_ref(v___y_3194_);
lean_dec_ref(v_as_3190_);
return v_res_3203_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(lean_object* v_args_3204_, lean_object* v_x_3205_, lean_object* v_n_3206_, lean_object* v_i_3207_){
_start:
{
lean_object* v_zero_3208_; uint8_t v_isZero_3209_; 
v_zero_3208_ = lean_unsigned_to_nat(0u);
v_isZero_3209_ = lean_nat_dec_eq(v_i_3207_, v_zero_3208_);
if (v_isZero_3209_ == 1)
{
lean_dec(v_i_3207_);
return v_isZero_3209_;
}
else
{
lean_object* v___x_3210_; lean_object* v___x_3211_; lean_object* v___x_3212_; uint8_t v___x_3213_; 
v___x_3210_ = lean_box(0);
v___x_3211_ = lean_nat_sub(v_n_3206_, v_i_3207_);
v___x_3212_ = lean_array_get_borrowed(v___x_3210_, v_args_3204_, v___x_3211_);
lean_dec(v___x_3211_);
v___x_3213_ = l_Lean_Compiler_LCNF_instBEqArg_beq___redArg(v___x_3212_, v_x_3205_);
if (v___x_3213_ == 0)
{
lean_object* v_one_3214_; lean_object* v_n_3215_; 
v_one_3214_ = lean_unsigned_to_nat(1u);
v_n_3215_ = lean_nat_sub(v_i_3207_, v_one_3214_);
lean_dec(v_i_3207_);
v_i_3207_ = v_n_3215_;
goto _start;
}
else
{
lean_dec(v_i_3207_);
return v_isZero_3209_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg___boxed(lean_object* v_args_3217_, lean_object* v_x_3218_, lean_object* v_n_3219_, lean_object* v_i_3220_){
_start:
{
uint8_t v_res_3221_; lean_object* v_r_3222_; 
v_res_3221_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(v_args_3217_, v_x_3218_, v_n_3219_, v_i_3220_);
lean_dec(v_n_3219_);
lean_dec(v_x_3218_);
lean_dec_ref(v_args_3217_);
v_r_3222_ = lean_box(v_res_3221_);
return v_r_3222_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(lean_object* v_args_3223_, lean_object* v_i_3224_){
_start:
{
lean_object* v___x_3225_; lean_object* v_x_3226_; uint8_t v___x_3227_; 
v___x_3225_ = lean_box(0);
v_x_3226_ = lean_array_get_borrowed(v___x_3225_, v_args_3223_, v_i_3224_);
lean_inc(v_i_3224_);
v___x_3227_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(v_args_3223_, v_x_3226_, v_i_3224_, v_i_3224_);
lean_dec(v_i_3224_);
return v___x_3227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc___boxed(lean_object* v_args_3228_, lean_object* v_i_3229_){
_start:
{
uint8_t v_res_3230_; lean_object* v_r_3231_; 
v_res_3230_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(v_args_3228_, v_i_3229_);
lean_dec_ref(v_args_3228_);
v_r_3231_ = lean_box(v_res_3230_);
return v_r_3231_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0(lean_object* v_args_3232_, lean_object* v_x_3233_, lean_object* v_n_3234_, lean_object* v_i_3235_, lean_object* v_a_3236_){
_start:
{
uint8_t v___x_3237_; 
v___x_3237_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(v_args_3232_, v_x_3233_, v_n_3234_, v_i_3235_);
return v___x_3237_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___boxed(lean_object* v_args_3238_, lean_object* v_x_3239_, lean_object* v_n_3240_, lean_object* v_i_3241_, lean_object* v_a_3242_){
_start:
{
uint8_t v_res_3243_; lean_object* v_r_3244_; 
v_res_3243_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0(v_args_3238_, v_x_3239_, v_n_3240_, v_i_3241_, v_a_3242_);
lean_dec(v_n_3240_);
lean_dec(v_x_3239_);
lean_dec_ref(v_args_3238_);
v_r_3244_ = lean_box(v_res_3243_);
return v_r_3244_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(lean_object* v_args_3245_, lean_object* v_arg_3246_, lean_object* v_consumeParamPred_3247_, lean_object* v_n_3248_, lean_object* v_i_3249_){
_start:
{
lean_object* v_zero_3250_; uint8_t v_isZero_3251_; 
v_zero_3250_ = lean_unsigned_to_nat(0u);
v_isZero_3251_ = lean_nat_dec_eq(v_i_3249_, v_zero_3250_);
if (v_isZero_3251_ == 1)
{
uint8_t v___x_3252_; 
lean_dec(v_i_3249_);
lean_dec_ref(v_consumeParamPred_3247_);
v___x_3252_ = 0;
return v___x_3252_;
}
else
{
lean_object* v_one_3253_; lean_object* v_n_3254_; lean_object* v___x_3255_; lean_object* v_arg_x27_3256_; 
v_one_3253_ = lean_unsigned_to_nat(1u);
v_n_3254_ = lean_nat_sub(v_i_3249_, v_one_3253_);
v___x_3255_ = lean_nat_sub(v_n_3248_, v_i_3249_);
lean_dec(v_i_3249_);
v_arg_x27_3256_ = lean_array_fget_borrowed(v_args_3245_, v___x_3255_);
if (!lean_is_scalar(v_arg_x27_3256_))
{
lean_object* v_fvarId_3258_; uint8_t v___x_3259_; 
v_fvarId_3258_ = lean_ctor_get(v_arg_x27_3256_, 0);
v___x_3259_ = l_Lean_instBEqFVarId_beq(v_arg_3246_, v_fvarId_3258_);
if (v___x_3259_ == 0)
{
lean_dec(v___x_3255_);
v_i_3249_ = v_n_3254_;
goto _start;
}
else
{
lean_object* v___x_3261_; uint8_t v___x_3262_; 
lean_inc_ref(v_consumeParamPred_3247_);
v___x_3261_ = lean_apply_1(v_consumeParamPred_3247_, v___x_3255_);
v___x_3262_ = lean_unbox(v___x_3261_);
if (v___x_3262_ == 0)
{
lean_dec(v_n_3254_);
lean_dec_ref(v_consumeParamPred_3247_);
return v___x_3259_;
}
else
{
v_i_3249_ = v_n_3254_;
goto _start;
}
}
}
else
{
lean_dec(v___x_3255_);
v_i_3249_ = v_n_3254_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg___boxed(lean_object* v_args_3264_, lean_object* v_arg_3265_, lean_object* v_consumeParamPred_3266_, lean_object* v_n_3267_, lean_object* v_i_3268_){
_start:
{
uint8_t v_res_3269_; lean_object* v_r_3270_; 
v_res_3269_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(v_args_3264_, v_arg_3265_, v_consumeParamPred_3266_, v_n_3267_, v_i_3268_);
lean_dec(v_n_3267_);
lean_dec(v_arg_3265_);
lean_dec_ref(v_args_3264_);
v_r_3270_ = lean_box(v_res_3269_);
return v_r_3270_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(lean_object* v_arg_3271_, lean_object* v_args_3272_, lean_object* v_consumeParamPred_3273_){
_start:
{
lean_object* v___x_3274_; uint8_t v___x_3275_; 
v___x_3274_ = lean_array_get_size(v_args_3272_);
v___x_3275_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(v_args_3272_, v_arg_3271_, v_consumeParamPred_3273_, v___x_3274_, v___x_3274_);
return v___x_3275_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux___boxed(lean_object* v_arg_3276_, lean_object* v_args_3277_, lean_object* v_consumeParamPred_3278_){
_start:
{
uint8_t v_res_3279_; lean_object* v_r_3280_; 
v_res_3279_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(v_arg_3276_, v_args_3277_, v_consumeParamPred_3278_);
lean_dec_ref(v_args_3277_);
lean_dec(v_arg_3276_);
v_r_3280_ = lean_box(v_res_3279_);
return v_r_3280_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0(lean_object* v_args_3281_, lean_object* v_arg_3282_, lean_object* v_consumeParamPred_3283_, lean_object* v_n_3284_, lean_object* v_i_3285_, lean_object* v_a_3286_){
_start:
{
uint8_t v___x_3287_; 
v___x_3287_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(v_args_3281_, v_arg_3282_, v_consumeParamPred_3283_, v_n_3284_, v_i_3285_);
return v___x_3287_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___boxed(lean_object* v_args_3288_, lean_object* v_arg_3289_, lean_object* v_consumeParamPred_3290_, lean_object* v_n_3291_, lean_object* v_i_3292_, lean_object* v_a_3293_){
_start:
{
uint8_t v_res_3294_; lean_object* v_r_3295_; 
v_res_3294_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0(v_args_3288_, v_arg_3289_, v_consumeParamPred_3290_, v_n_3291_, v_i_3292_, v_a_3293_);
lean_dec(v_n_3291_);
lean_dec(v_arg_3289_);
lean_dec_ref(v_args_3288_);
v_r_3295_ = lean_box(v_res_3294_);
return v_r_3295_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3296_; 
v___x_3296_ = l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
return v___x_3296_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0(lean_object* v_ps_3297_, lean_object* v_i_3298_){
_start:
{
lean_object* v___x_3299_; lean_object* v___x_3300_; uint8_t v_borrow_3301_; 
v___x_3299_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0);
v___x_3300_ = lean_array_get_borrowed(v___x_3299_, v_ps_3297_, v_i_3298_);
v_borrow_3301_ = lean_ctor_get_uint8(v___x_3300_, sizeof(void*)*3);
if (v_borrow_3301_ == 0)
{
uint8_t v___x_3302_; 
v___x_3302_ = 1;
return v___x_3302_;
}
else
{
uint8_t v___x_3303_; 
v___x_3303_ = 0;
return v___x_3303_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed(lean_object* v_ps_3304_, lean_object* v_i_3305_){
_start:
{
uint8_t v_res_3306_; lean_object* v_r_3307_; 
v_res_3306_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0(v_ps_3304_, v_i_3305_);
lean_dec(v_i_3305_);
lean_dec_ref(v_ps_3304_);
v_r_3307_ = lean_box(v_res_3306_);
return v_r_3307_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(lean_object* v_arg_3308_, lean_object* v_args_3309_, lean_object* v_ps_3310_){
_start:
{
lean_object* v___f_3311_; uint8_t v___x_3312_; 
v___f_3311_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3311_, 0, v_ps_3310_);
v___x_3312_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(v_arg_3308_, v_args_3309_, v___f_3311_);
return v___x_3312_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___boxed(lean_object* v_arg_3313_, lean_object* v_args_3314_, lean_object* v_ps_3315_){
_start:
{
uint8_t v_res_3316_; lean_object* v_r_3317_; 
v_res_3316_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(v_arg_3313_, v_args_3314_, v_ps_3315_);
lean_dec_ref(v_args_3314_);
lean_dec(v_arg_3313_);
v_r_3317_ = lean_box(v_res_3316_);
return v_r_3317_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(lean_object* v_upperBound_3318_, lean_object* v_args_3319_, lean_object* v_arg_3320_, lean_object* v_consumeParamPred_3321_, lean_object* v_a_3322_, lean_object* v_b_3323_){
_start:
{
lean_object* v_a_3325_; uint8_t v___x_3329_; 
v___x_3329_ = lean_nat_dec_lt(v_a_3322_, v_upperBound_3318_);
if (v___x_3329_ == 0)
{
lean_dec(v_a_3322_);
lean_dec_ref(v_consumeParamPred_3321_);
return v_b_3323_;
}
else
{
lean_object* v___x_3330_; 
v___x_3330_ = lean_array_fget_borrowed(v_args_3319_, v_a_3322_);
if (lean_obj_tag(v___x_3330_) == 1)
{
lean_object* v_fvarId_3331_; uint8_t v___x_3332_; 
v_fvarId_3331_ = lean_ctor_get(v___x_3330_, 0);
v___x_3332_ = l_Lean_instBEqFVarId_beq(v_arg_3320_, v_fvarId_3331_);
if (v___x_3332_ == 0)
{
v_a_3325_ = v_b_3323_;
goto v___jp_3324_;
}
else
{
lean_object* v___x_3333_; uint8_t v___x_3334_; 
lean_inc_ref(v_consumeParamPred_3321_);
lean_inc(v_a_3322_);
v___x_3333_ = lean_apply_1(v_consumeParamPred_3321_, v_a_3322_);
v___x_3334_ = lean_unbox(v___x_3333_);
if (v___x_3334_ == 0)
{
v_a_3325_ = v_b_3323_;
goto v___jp_3324_;
}
else
{
lean_object* v___x_3335_; lean_object* v___x_3336_; 
v___x_3335_ = lean_unsigned_to_nat(1u);
v___x_3336_ = lean_nat_add(v_b_3323_, v___x_3335_);
lean_dec(v_b_3323_);
v_a_3325_ = v___x_3336_;
goto v___jp_3324_;
}
}
}
else
{
v_a_3325_ = v_b_3323_;
goto v___jp_3324_;
}
}
v___jp_3324_:
{
lean_object* v___x_3326_; lean_object* v___x_3327_; 
v___x_3326_ = lean_unsigned_to_nat(1u);
v___x_3327_ = lean_nat_add(v_a_3322_, v___x_3326_);
lean_dec(v_a_3322_);
v_a_3322_ = v___x_3327_;
v_b_3323_ = v_a_3325_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg___boxed(lean_object* v_upperBound_3337_, lean_object* v_args_3338_, lean_object* v_arg_3339_, lean_object* v_consumeParamPred_3340_, lean_object* v_a_3341_, lean_object* v_b_3342_){
_start:
{
lean_object* v_res_3343_; 
v_res_3343_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(v_upperBound_3337_, v_args_3338_, v_arg_3339_, v_consumeParamPred_3340_, v_a_3341_, v_b_3342_);
lean_dec(v_arg_3339_);
lean_dec_ref(v_args_3338_);
lean_dec(v_upperBound_3337_);
return v_res_3343_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(lean_object* v_arg_3344_, lean_object* v_args_3345_, lean_object* v_consumeParamPred_3346_){
_start:
{
lean_object* v_num_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; 
v_num_3347_ = lean_unsigned_to_nat(0u);
v___x_3348_ = lean_array_get_size(v_args_3345_);
v___x_3349_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(v___x_3348_, v_args_3345_, v_arg_3344_, v_consumeParamPred_3346_, v_num_3347_, v_num_3347_);
return v___x_3349_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions___boxed(lean_object* v_arg_3350_, lean_object* v_args_3351_, lean_object* v_consumeParamPred_3352_){
_start:
{
lean_object* v_res_3353_; 
v_res_3353_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(v_arg_3350_, v_args_3351_, v_consumeParamPred_3352_);
lean_dec_ref(v_args_3351_);
lean_dec(v_arg_3350_);
return v_res_3353_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0(lean_object* v_upperBound_3354_, lean_object* v_args_3355_, lean_object* v_arg_3356_, lean_object* v_consumeParamPred_3357_, lean_object* v_inst_3358_, lean_object* v_R_3359_, lean_object* v_a_3360_, lean_object* v_b_3361_, lean_object* v_c_3362_){
_start:
{
lean_object* v___x_3363_; 
v___x_3363_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(v_upperBound_3354_, v_args_3355_, v_arg_3356_, v_consumeParamPred_3357_, v_a_3360_, v_b_3361_);
return v___x_3363_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___boxed(lean_object* v_upperBound_3364_, lean_object* v_args_3365_, lean_object* v_arg_3366_, lean_object* v_consumeParamPred_3367_, lean_object* v_inst_3368_, lean_object* v_R_3369_, lean_object* v_a_3370_, lean_object* v_b_3371_, lean_object* v_c_3372_){
_start:
{
lean_object* v_res_3373_; 
v_res_3373_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0(v_upperBound_3364_, v_args_3365_, v_arg_3366_, v_consumeParamPred_3367_, v_inst_3368_, v_R_3369_, v_a_3370_, v_b_3371_, v_c_3372_);
lean_dec(v_arg_3366_);
lean_dec_ref(v_args_3365_);
lean_dec(v_upperBound_3364_);
return v_res_3373_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(lean_object* v_fvarId_3374_, lean_object* v_b_3375_, uint8_t v___x_3376_, lean_object* v_numIncs_3377_, lean_object* v___y_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_){
_start:
{
lean_object* v_a_3386_; lean_object* v___x_3389_; uint8_t v___x_3390_; 
v___x_3389_ = lean_unsigned_to_nat(0u);
v___x_3390_ = lean_nat_dec_eq(v_numIncs_3377_, v___x_3389_);
if (v___x_3390_ == 0)
{
lean_object* v_varMap_3391_; lean_object* v___x_3392_; uint8_t v_isDefiniteRef_3393_; uint8_t v_persistent_3394_; uint8_t v___y_3396_; 
v_varMap_3391_ = lean_ctor_get(v___y_3378_, 3);
v___x_3392_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3391_, v_fvarId_3374_);
v_isDefiniteRef_3393_ = lean_ctor_get_uint8(v___x_3392_, sizeof(void*)*2 + 1);
v_persistent_3394_ = lean_ctor_get_uint8(v___x_3392_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_3392_);
if (v_isDefiniteRef_3393_ == 0)
{
v___y_3396_ = v___x_3376_;
goto v___jp_3395_;
}
else
{
v___y_3396_ = v___x_3390_;
goto v___jp_3395_;
}
v___jp_3395_:
{
lean_object* v___x_3397_; 
v___x_3397_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_3397_, 0, v_fvarId_3374_);
lean_ctor_set(v___x_3397_, 1, v_numIncs_3377_);
lean_ctor_set(v___x_3397_, 2, v_b_3375_);
lean_ctor_set_uint8(v___x_3397_, sizeof(void*)*3, v___y_3396_);
lean_ctor_set_uint8(v___x_3397_, sizeof(void*)*3 + 1, v_persistent_3394_);
v_a_3386_ = v___x_3397_;
goto v___jp_3385_;
}
}
else
{
lean_dec(v_numIncs_3377_);
lean_dec(v_fvarId_3374_);
v_a_3386_ = v_b_3375_;
goto v___jp_3385_;
}
v___jp_3385_:
{
lean_object* v___x_3387_; lean_object* v___x_3388_; 
v___x_3387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3387_, 0, v_a_3386_);
v___x_3388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3388_, 0, v___x_3387_);
return v___x_3388_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0___boxed(lean_object* v_fvarId_3398_, lean_object* v_b_3399_, lean_object* v___x_3400_, lean_object* v_numIncs_3401_, lean_object* v___y_3402_, lean_object* v___y_3403_, lean_object* v___y_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_){
_start:
{
uint8_t v___x_6142__boxed_3409_; lean_object* v_res_3410_; 
v___x_6142__boxed_3409_ = lean_unbox(v___x_3400_);
v_res_3410_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(v_fvarId_3398_, v_b_3399_, v___x_6142__boxed_3409_, v_numIncs_3401_, v___y_3402_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
lean_dec(v___y_3407_);
lean_dec_ref(v___y_3406_);
lean_dec(v___y_3405_);
lean_dec_ref(v___y_3404_);
lean_dec(v___y_3403_);
lean_dec_ref(v___y_3402_);
return v_res_3410_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(lean_object* v_upperBound_3411_, lean_object* v_args_3412_, lean_object* v_consumeParamPred_3413_, lean_object* v_a_3414_, lean_object* v_b_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_, lean_object* v___y_3421_){
_start:
{
lean_object* v_a_3424_; lean_object* v___y_3429_; uint8_t v___x_3448_; 
v___x_3448_ = lean_nat_dec_lt(v_a_3414_, v_upperBound_3411_);
if (v___x_3448_ == 0)
{
lean_object* v___x_3449_; 
lean_dec(v_a_3414_);
lean_dec_ref(v_consumeParamPred_3413_);
v___x_3449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3449_, 0, v_b_3415_);
return v___x_3449_;
}
else
{
lean_object* v___x_3450_; 
v___x_3450_ = lean_array_fget_borrowed(v_args_3412_, v_a_3414_);
if (lean_obj_tag(v___x_3450_) == 1)
{
lean_object* v_fvarId_3451_; lean_object* v_varMap_3452_; lean_object* v___x_3453_; uint8_t v_isPossibleRef_3454_; 
v_fvarId_3451_ = lean_ctor_get(v___x_3450_, 0);
v_varMap_3452_ = lean_ctor_get(v___y_3416_, 3);
v___x_3453_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3452_, v_fvarId_3451_);
v_isPossibleRef_3454_ = lean_ctor_get_uint8(v___x_3453_, sizeof(void*)*2);
lean_dec_ref(v___x_3453_);
if (v_isPossibleRef_3454_ == 0)
{
v_a_3424_ = v_b_3415_;
goto v___jp_3423_;
}
else
{
uint8_t v___x_3455_; 
lean_inc(v_a_3414_);
v___x_3455_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(v_args_3412_, v_a_3414_);
if (v___x_3455_ == 0)
{
v_a_3424_ = v_b_3415_;
goto v___jp_3423_;
}
else
{
lean_object* v___x_3456_; lean_object* v___x_3457_; lean_object* v_vars_3458_; uint8_t v___x_3459_; lean_object* v___x_3460_; 
lean_inc_ref(v_consumeParamPred_3413_);
v___x_3456_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(v_fvarId_3451_, v_args_3412_, v_consumeParamPred_3413_);
v___x_3457_ = lean_st_ref_get(v___y_3417_);
v_vars_3458_ = lean_ctor_get(v___x_3457_, 0);
lean_inc_ref(v_vars_3458_);
lean_dec(v___x_3457_);
v___x_3459_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_3458_, v_fvarId_3451_);
lean_dec_ref(v_vars_3458_);
v___x_3460_ = lean_st_ref_get(v___y_3417_);
if (v___x_3459_ == 0)
{
lean_object* v_borrows_3463_; uint8_t v___x_3464_; 
v_borrows_3463_ = lean_ctor_get(v___x_3460_, 1);
lean_inc_ref(v_borrows_3463_);
lean_dec(v___x_3460_);
v___x_3464_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_3463_, v_fvarId_3451_);
lean_dec_ref(v_borrows_3463_);
if (v___x_3464_ == 0)
{
uint8_t v___x_3465_; 
lean_inc_ref(v_consumeParamPred_3413_);
v___x_3465_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(v_fvarId_3451_, v_args_3412_, v_consumeParamPred_3413_);
if (v___x_3465_ == 0)
{
lean_object* v___x_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; 
v___x_3466_ = lean_unsigned_to_nat(1u);
v___x_3467_ = lean_nat_sub(v___x_3456_, v___x_3466_);
lean_dec(v___x_3456_);
lean_inc(v_fvarId_3451_);
v___x_3468_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(v_fvarId_3451_, v_b_3415_, v___x_3448_, v___x_3467_, v___y_3416_, v___y_3417_, v___y_3418_, v___y_3419_, v___y_3420_, v___y_3421_);
v___y_3429_ = v___x_3468_;
goto v___jp_3428_;
}
else
{
goto v___jp_3461_;
}
}
else
{
goto v___jp_3461_;
}
}
else
{
lean_dec(v___x_3460_);
goto v___jp_3461_;
}
v___jp_3461_:
{
lean_object* v___x_3462_; 
lean_inc(v_fvarId_3451_);
v___x_3462_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(v_fvarId_3451_, v_b_3415_, v___x_3448_, v___x_3456_, v___y_3416_, v___y_3417_, v___y_3418_, v___y_3419_, v___y_3420_, v___y_3421_);
v___y_3429_ = v___x_3462_;
goto v___jp_3428_;
}
}
}
}
else
{
v_a_3424_ = v_b_3415_;
goto v___jp_3423_;
}
}
v___jp_3423_:
{
lean_object* v___x_3425_; lean_object* v___x_3426_; 
v___x_3425_ = lean_unsigned_to_nat(1u);
v___x_3426_ = lean_nat_add(v_a_3414_, v___x_3425_);
lean_dec(v_a_3414_);
v_a_3414_ = v___x_3426_;
v_b_3415_ = v_a_3424_;
goto _start;
}
v___jp_3428_:
{
if (lean_ptr_tag(v___y_3429_) == 0)
{
lean_object* v_a_3430_; lean_object* v___x_3432_; uint8_t v_isShared_3433_; uint8_t v_isSharedCheck_3439_; 
v_a_3430_ = lean_ctor_get(v___y_3429_, 0);
v_isSharedCheck_3439_ = !lean_is_exclusive(v___y_3429_);
if (v_isSharedCheck_3439_ == 0)
{
v___x_3432_ = v___y_3429_;
v_isShared_3433_ = v_isSharedCheck_3439_;
goto v_resetjp_3431_;
}
else
{
lean_inc(v_a_3430_);
lean_dec(v___y_3429_);
v___x_3432_ = lean_box(0);
v_isShared_3433_ = v_isSharedCheck_3439_;
goto v_resetjp_3431_;
}
v_resetjp_3431_:
{
if (lean_obj_tag(v_a_3430_) == 0)
{
lean_object* v_a_3434_; lean_object* v___x_3436_; 
lean_dec(v_a_3414_);
lean_dec_ref(v_consumeParamPred_3413_);
v_a_3434_ = lean_ctor_get(v_a_3430_, 0);
lean_inc(v_a_3434_);
lean_dec_ref_known(v_a_3430_, 1);
if (v_isShared_3433_ == 0)
{
lean_ctor_set(v___x_3432_, 0, v_a_3434_);
v___x_3436_ = v___x_3432_;
goto v_reusejp_3435_;
}
else
{
lean_object* v_reuseFailAlloc_3437_; 
v_reuseFailAlloc_3437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3437_, 0, v_a_3434_);
v___x_3436_ = v_reuseFailAlloc_3437_;
goto v_reusejp_3435_;
}
v_reusejp_3435_:
{
return v___x_3436_;
}
}
else
{
lean_object* v_a_3438_; 
lean_del_object(v___x_3432_);
v_a_3438_ = lean_ctor_get(v_a_3430_, 0);
lean_inc(v_a_3438_);
lean_dec_ref_known(v_a_3430_, 1);
v_a_3424_ = v_a_3438_;
goto v___jp_3423_;
}
}
}
else
{
lean_object* v_a_3440_; lean_object* v___x_3442_; uint8_t v_isShared_3443_; uint8_t v_isSharedCheck_3447_; 
lean_dec(v_a_3414_);
lean_dec_ref(v_consumeParamPred_3413_);
v_a_3440_ = lean_ctor_get(v___y_3429_, 0);
v_isSharedCheck_3447_ = !lean_is_exclusive(v___y_3429_);
if (v_isSharedCheck_3447_ == 0)
{
v___x_3442_ = v___y_3429_;
v_isShared_3443_ = v_isSharedCheck_3447_;
goto v_resetjp_3441_;
}
else
{
lean_inc(v_a_3440_);
lean_dec(v___y_3429_);
v___x_3442_ = lean_box(0);
v_isShared_3443_ = v_isSharedCheck_3447_;
goto v_resetjp_3441_;
}
v_resetjp_3441_:
{
lean_object* v___x_3445_; 
if (v_isShared_3443_ == 0)
{
v___x_3445_ = v___x_3442_;
goto v_reusejp_3444_;
}
else
{
lean_object* v_reuseFailAlloc_3446_; 
v_reuseFailAlloc_3446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3446_, 0, v_a_3440_);
v___x_3445_ = v_reuseFailAlloc_3446_;
goto v_reusejp_3444_;
}
v_reusejp_3444_:
{
return v___x_3445_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___boxed(lean_object* v_upperBound_3469_, lean_object* v_args_3470_, lean_object* v_consumeParamPred_3471_, lean_object* v_a_3472_, lean_object* v_b_3473_, lean_object* v___y_3474_, lean_object* v___y_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_, lean_object* v___y_3480_){
_start:
{
lean_object* v_res_3481_; 
v_res_3481_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(v_upperBound_3469_, v_args_3470_, v_consumeParamPred_3471_, v_a_3472_, v_b_3473_, v___y_3474_, v___y_3475_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_);
lean_dec(v___y_3479_);
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3477_);
lean_dec_ref(v___y_3476_);
lean_dec(v___y_3475_);
lean_dec_ref(v___y_3474_);
lean_dec_ref(v_args_3470_);
lean_dec(v_upperBound_3469_);
return v_res_3481_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(lean_object* v_args_3482_, lean_object* v_consumeParamPred_3483_, lean_object* v_k_3484_, lean_object* v_a_3485_, lean_object* v_a_3486_, lean_object* v_a_3487_, lean_object* v_a_3488_, lean_object* v_a_3489_, lean_object* v_a_3490_){
_start:
{
lean_object* v___x_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; 
v___x_3492_ = lean_unsigned_to_nat(0u);
v___x_3493_ = lean_array_get_size(v_args_3482_);
v___x_3494_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(v___x_3493_, v_args_3482_, v_consumeParamPred_3483_, v___x_3492_, v_k_3484_, v_a_3485_, v_a_3486_, v_a_3487_, v_a_3488_, v_a_3489_, v_a_3490_);
return v___x_3494_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux___boxed(lean_object* v_args_3495_, lean_object* v_consumeParamPred_3496_, lean_object* v_k_3497_, lean_object* v_a_3498_, lean_object* v_a_3499_, lean_object* v_a_3500_, lean_object* v_a_3501_, lean_object* v_a_3502_, lean_object* v_a_3503_, lean_object* v_a_3504_){
_start:
{
lean_object* v_res_3505_; 
v_res_3505_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(v_args_3495_, v_consumeParamPred_3496_, v_k_3497_, v_a_3498_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_, v_a_3503_);
lean_dec(v_a_3503_);
lean_dec_ref(v_a_3502_);
lean_dec(v_a_3501_);
lean_dec_ref(v_a_3500_);
lean_dec(v_a_3499_);
lean_dec_ref(v_a_3498_);
lean_dec_ref(v_args_3495_);
return v_res_3505_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0(lean_object* v_upperBound_3506_, lean_object* v_args_3507_, lean_object* v_consumeParamPred_3508_, lean_object* v_inst_3509_, lean_object* v_R_3510_, lean_object* v_a_3511_, lean_object* v_b_3512_, lean_object* v_c_3513_, lean_object* v___y_3514_, lean_object* v___y_3515_, lean_object* v___y_3516_, lean_object* v___y_3517_, lean_object* v___y_3518_, lean_object* v___y_3519_){
_start:
{
lean_object* v___x_3521_; 
v___x_3521_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(v_upperBound_3506_, v_args_3507_, v_consumeParamPred_3508_, v_a_3511_, v_b_3512_, v___y_3514_, v___y_3515_, v___y_3516_, v___y_3517_, v___y_3518_, v___y_3519_);
return v___x_3521_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___boxed(lean_object* v_upperBound_3522_, lean_object* v_args_3523_, lean_object* v_consumeParamPred_3524_, lean_object* v_inst_3525_, lean_object* v_R_3526_, lean_object* v_a_3527_, lean_object* v_b_3528_, lean_object* v_c_3529_, lean_object* v___y_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_, lean_object* v___y_3535_, lean_object* v___y_3536_){
_start:
{
lean_object* v_res_3537_; 
v_res_3537_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0(v_upperBound_3522_, v_args_3523_, v_consumeParamPred_3524_, v_inst_3525_, v_R_3526_, v_a_3527_, v_b_3528_, v_c_3529_, v___y_3530_, v___y_3531_, v___y_3532_, v___y_3533_, v___y_3534_, v___y_3535_);
lean_dec(v___y_3535_);
lean_dec_ref(v___y_3534_);
lean_dec(v___y_3533_);
lean_dec_ref(v___y_3532_);
lean_dec(v___y_3531_);
lean_dec_ref(v___y_3530_);
lean_dec_ref(v_args_3523_);
lean_dec(v_upperBound_3522_);
return v_res_3537_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(lean_object* v_args_3538_, lean_object* v_ps_3539_, lean_object* v_k_3540_, lean_object* v_a_3541_, lean_object* v_a_3542_, lean_object* v_a_3543_, lean_object* v_a_3544_, lean_object* v_a_3545_, lean_object* v_a_3546_){
_start:
{
lean_object* v___f_3548_; lean_object* v___x_3549_; 
v___f_3548_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3548_, 0, v_ps_3539_);
v___x_3549_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(v_args_3538_, v___f_3548_, v_k_3540_, v_a_3541_, v_a_3542_, v_a_3543_, v_a_3544_, v_a_3545_, v_a_3546_);
return v___x_3549_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore___boxed(lean_object* v_args_3550_, lean_object* v_ps_3551_, lean_object* v_k_3552_, lean_object* v_a_3553_, lean_object* v_a_3554_, lean_object* v_a_3555_, lean_object* v_a_3556_, lean_object* v_a_3557_, lean_object* v_a_3558_, lean_object* v_a_3559_){
_start:
{
lean_object* v_res_3560_; 
v_res_3560_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_3550_, v_ps_3551_, v_k_3552_, v_a_3553_, v_a_3554_, v_a_3555_, v_a_3556_, v_a_3557_, v_a_3558_);
lean_dec(v_a_3558_);
lean_dec_ref(v_a_3557_);
lean_dec(v_a_3556_);
lean_dec_ref(v_a_3555_);
lean_dec(v_a_3554_);
lean_dec_ref(v_a_3553_);
lean_dec_ref(v_args_3550_);
return v_res_3560_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0(lean_object* v_x_3561_){
_start:
{
uint8_t v___x_3562_; 
v___x_3562_ = 1;
return v___x_3562_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0___boxed(lean_object* v_x_3563_){
_start:
{
uint8_t v_res_3564_; lean_object* v_r_3565_; 
v_res_3564_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0(v_x_3563_);
lean_dec(v_x_3563_);
v_r_3565_ = lean_box(v_res_3564_);
return v_r_3565_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(lean_object* v_args_3567_, lean_object* v_k_3568_, lean_object* v_a_3569_, lean_object* v_a_3570_, lean_object* v_a_3571_, lean_object* v_a_3572_, lean_object* v_a_3573_, lean_object* v_a_3574_){
_start:
{
lean_object* v___f_3576_; lean_object* v___x_3577_; 
v___f_3576_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___closed__0));
v___x_3577_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(v_args_3567_, v___f_3576_, v_k_3568_, v_a_3569_, v_a_3570_, v_a_3571_, v_a_3572_, v_a_3573_, v_a_3574_);
return v___x_3577_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___boxed(lean_object* v_args_3578_, lean_object* v_k_3579_, lean_object* v_a_3580_, lean_object* v_a_3581_, lean_object* v_a_3582_, lean_object* v_a_3583_, lean_object* v_a_3584_, lean_object* v_a_3585_, lean_object* v_a_3586_){
_start:
{
lean_object* v_res_3587_; 
v_res_3587_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_3578_, v_k_3579_, v_a_3580_, v_a_3581_, v_a_3582_, v_a_3583_, v_a_3584_, v_a_3585_);
lean_dec(v_a_3585_);
lean_dec_ref(v_a_3584_);
lean_dec(v_a_3583_);
lean_dec_ref(v_a_3582_);
lean_dec(v_a_3581_);
lean_dec_ref(v_a_3580_);
lean_dec_ref(v_args_3578_);
return v_res_3587_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(lean_object* v_upperBound_3588_, lean_object* v_args_3589_, lean_object* v_ps_3590_, lean_object* v_a_3591_, lean_object* v_b_3592_, lean_object* v___y_3593_, lean_object* v___y_3594_){
_start:
{
lean_object* v_a_3597_; uint8_t v___x_3601_; 
v___x_3601_ = lean_nat_dec_lt(v_a_3591_, v_upperBound_3588_);
if (v___x_3601_ == 0)
{
lean_object* v___x_3602_; 
lean_dec(v_a_3591_);
lean_dec_ref(v_ps_3590_);
v___x_3602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3602_, 0, v_b_3592_);
return v___x_3602_;
}
else
{
lean_object* v___x_3603_; 
v___x_3603_ = lean_array_fget_borrowed(v_args_3589_, v_a_3591_);
if (!lean_is_scalar(v___x_3603_))
{
lean_object* v_fvarId_3604_; lean_object* v_varMap_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; lean_object* v_vars_3608_; uint8_t v___x_3609_; lean_object* v___x_3610_; uint8_t v_isPossibleRef_3611_; 
v_fvarId_3604_ = lean_ctor_get(v___x_3603_, 0);
v_varMap_3605_ = lean_ctor_get(v___y_3593_, 3);
v___x_3606_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3605_, v_fvarId_3604_);
v___x_3607_ = lean_st_ref_get(v___y_3594_);
v_vars_3608_ = lean_ctor_get(v___x_3607_, 0);
lean_inc_ref(v_vars_3608_);
lean_dec(v___x_3607_);
v___x_3609_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_3608_, v_fvarId_3604_);
lean_dec_ref(v_vars_3608_);
v___x_3610_ = lean_st_ref_get(v___y_3594_);
v_isPossibleRef_3611_ = lean_ctor_get_uint8(v___x_3606_, sizeof(void*)*2);
lean_dec_ref(v___x_3606_);
if (v_isPossibleRef_3611_ == 0)
{
lean_dec(v___x_3610_);
v_a_3597_ = v_b_3592_;
goto v___jp_3596_;
}
else
{
uint8_t v___x_3612_; 
lean_inc(v_a_3591_);
v___x_3612_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(v_args_3589_, v_a_3591_);
if (v___x_3612_ == 0)
{
lean_dec(v___x_3610_);
v_a_3597_ = v_b_3592_;
goto v___jp_3596_;
}
else
{
uint8_t v___x_3613_; 
lean_inc_ref(v_ps_3590_);
v___x_3613_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(v_fvarId_3604_, v_args_3589_, v_ps_3590_);
if (v___x_3613_ == 0)
{
lean_dec(v___x_3610_);
v_a_3597_ = v_b_3592_;
goto v___jp_3596_;
}
else
{
if (v___x_3609_ == 0)
{
lean_object* v_borrows_3614_; uint8_t v___x_3615_; 
v_borrows_3614_ = lean_ctor_get(v___x_3610_, 1);
lean_inc_ref(v_borrows_3614_);
lean_dec(v___x_3610_);
v___x_3615_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_3614_, v_fvarId_3604_);
lean_dec_ref(v_borrows_3614_);
if (v___x_3615_ == 0)
{
lean_object* v___x_3616_; 
lean_inc(v_fvarId_3604_);
v___x_3616_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_3604_, v_b_3592_, v___y_3593_);
if (lean_ptr_tag(v___x_3616_) == 0)
{
lean_object* v_a_3617_; 
v_a_3617_ = lean_ctor_get(v___x_3616_, 0);
lean_inc(v_a_3617_);
lean_dec_ref_known(v___x_3616_, 1);
v_a_3597_ = v_a_3617_;
goto v___jp_3596_;
}
else
{
lean_dec(v_a_3591_);
lean_dec_ref(v_ps_3590_);
return v___x_3616_;
}
}
else
{
v_a_3597_ = v_b_3592_;
goto v___jp_3596_;
}
}
else
{
lean_dec(v___x_3610_);
v_a_3597_ = v_b_3592_;
goto v___jp_3596_;
}
}
}
}
}
else
{
v_a_3597_ = v_b_3592_;
goto v___jp_3596_;
}
}
v___jp_3596_:
{
lean_object* v___x_3598_; lean_object* v___x_3599_; 
v___x_3598_ = lean_unsigned_to_nat(1u);
v___x_3599_ = lean_nat_add(v_a_3591_, v___x_3598_);
lean_dec(v_a_3591_);
v_a_3591_ = v___x_3599_;
v_b_3592_ = v_a_3597_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg___boxed(lean_object* v_upperBound_3618_, lean_object* v_args_3619_, lean_object* v_ps_3620_, lean_object* v_a_3621_, lean_object* v_b_3622_, lean_object* v___y_3623_, lean_object* v___y_3624_, lean_object* v___y_3625_){
_start:
{
lean_object* v_res_3626_; 
v_res_3626_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(v_upperBound_3618_, v_args_3619_, v_ps_3620_, v_a_3621_, v_b_3622_, v___y_3623_, v___y_3624_);
lean_dec(v___y_3624_);
lean_dec_ref(v___y_3623_);
lean_dec_ref(v_args_3619_);
lean_dec(v_upperBound_3618_);
return v_res_3626_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(lean_object* v_args_3627_, lean_object* v_ps_3628_, lean_object* v_k_3629_, lean_object* v_a_3630_, lean_object* v_a_3631_, lean_object* v_a_3632_, lean_object* v_a_3633_, lean_object* v_a_3634_, lean_object* v_a_3635_){
_start:
{
lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3639_; 
v___x_3637_ = lean_unsigned_to_nat(0u);
v___x_3638_ = lean_array_get_size(v_args_3627_);
v___x_3639_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(v___x_3638_, v_args_3627_, v_ps_3628_, v___x_3637_, v_k_3629_, v_a_3630_, v_a_3631_);
return v___x_3639_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp___boxed(lean_object* v_args_3640_, lean_object* v_ps_3641_, lean_object* v_k_3642_, lean_object* v_a_3643_, lean_object* v_a_3644_, lean_object* v_a_3645_, lean_object* v_a_3646_, lean_object* v_a_3647_, lean_object* v_a_3648_, lean_object* v_a_3649_){
_start:
{
lean_object* v_res_3650_; 
v_res_3650_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(v_args_3640_, v_ps_3641_, v_k_3642_, v_a_3643_, v_a_3644_, v_a_3645_, v_a_3646_, v_a_3647_, v_a_3648_);
lean_dec(v_a_3648_);
lean_dec_ref(v_a_3647_);
lean_dec(v_a_3646_);
lean_dec_ref(v_a_3645_);
lean_dec(v_a_3644_);
lean_dec_ref(v_a_3643_);
lean_dec_ref(v_args_3640_);
return v_res_3650_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0(lean_object* v_upperBound_3651_, lean_object* v_args_3652_, lean_object* v_ps_3653_, lean_object* v_inst_3654_, lean_object* v_R_3655_, lean_object* v_a_3656_, lean_object* v_b_3657_, lean_object* v_c_3658_, lean_object* v___y_3659_, lean_object* v___y_3660_, lean_object* v___y_3661_, lean_object* v___y_3662_, lean_object* v___y_3663_, lean_object* v___y_3664_){
_start:
{
lean_object* v___x_3666_; 
v___x_3666_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(v_upperBound_3651_, v_args_3652_, v_ps_3653_, v_a_3656_, v_b_3657_, v___y_3659_, v___y_3660_);
return v___x_3666_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___boxed(lean_object* v_upperBound_3667_, lean_object* v_args_3668_, lean_object* v_ps_3669_, lean_object* v_inst_3670_, lean_object* v_R_3671_, lean_object* v_a_3672_, lean_object* v_b_3673_, lean_object* v_c_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_, lean_object* v___y_3681_){
_start:
{
lean_object* v_res_3682_; 
v_res_3682_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0(v_upperBound_3667_, v_args_3668_, v_ps_3669_, v_inst_3670_, v_R_3671_, v_a_3672_, v_b_3673_, v_c_3674_, v___y_3675_, v___y_3676_, v___y_3677_, v___y_3678_, v___y_3679_, v___y_3680_);
lean_dec(v___y_3680_);
lean_dec_ref(v___y_3679_);
lean_dec(v___y_3678_);
lean_dec_ref(v___y_3677_);
lean_dec(v___y_3676_);
lean_dec_ref(v___y_3675_);
lean_dec_ref(v_args_3668_);
lean_dec(v_upperBound_3667_);
return v_res_3682_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(lean_object* v_fvarId_3683_, lean_object* v_k_3684_, lean_object* v_a_3685_, lean_object* v_a_3686_){
_start:
{
lean_object* v_varMap_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; lean_object* v_borrows_3691_; uint8_t v___x_3692_; lean_object* v___x_3693_; uint8_t v_isPossibleRef_3694_; 
v_varMap_3688_ = lean_ctor_get(v_a_3685_, 3);
v___x_3689_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3688_, v_fvarId_3683_);
v___x_3690_ = lean_st_ref_get(v_a_3686_);
v_borrows_3691_ = lean_ctor_get(v___x_3690_, 1);
lean_inc_ref(v_borrows_3691_);
lean_dec(v___x_3690_);
v___x_3692_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_3691_, v_fvarId_3683_);
lean_dec_ref(v_borrows_3691_);
v___x_3693_ = lean_st_ref_get(v_a_3686_);
v_isPossibleRef_3694_ = lean_ctor_get_uint8(v___x_3689_, sizeof(void*)*2);
lean_dec_ref(v___x_3689_);
if (v_isPossibleRef_3694_ == 0)
{
lean_object* v___x_3695_; 
lean_dec(v___x_3693_);
lean_dec(v_fvarId_3683_);
v___x_3695_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3695_, 0, v_k_3684_);
return v___x_3695_;
}
else
{
if (v___x_3692_ == 0)
{
lean_object* v_vars_3696_; uint8_t v___x_3697_; 
v_vars_3696_ = lean_ctor_get(v___x_3693_, 0);
lean_inc_ref(v_vars_3696_);
lean_dec(v___x_3693_);
v___x_3697_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_3696_, v_fvarId_3683_);
lean_dec_ref(v_vars_3696_);
if (v___x_3697_ == 0)
{
lean_object* v___x_3698_; 
v___x_3698_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_3683_, v_k_3684_, v_a_3685_);
return v___x_3698_;
}
else
{
lean_object* v___x_3699_; 
lean_dec(v_fvarId_3683_);
v___x_3699_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3699_, 0, v_k_3684_);
return v___x_3699_;
}
}
else
{
lean_object* v___x_3700_; 
lean_dec(v___x_3693_);
lean_dec(v_fvarId_3683_);
v___x_3700_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3700_, 0, v_k_3684_);
return v___x_3700_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg___boxed(lean_object* v_fvarId_3701_, lean_object* v_k_3702_, lean_object* v_a_3703_, lean_object* v_a_3704_, lean_object* v_a_3705_){
_start:
{
lean_object* v_res_3706_; 
v_res_3706_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3701_, v_k_3702_, v_a_3703_, v_a_3704_);
lean_dec(v_a_3704_);
lean_dec_ref(v_a_3703_);
return v_res_3706_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded(lean_object* v_fvarId_3707_, lean_object* v_k_3708_, lean_object* v_a_3709_, lean_object* v_a_3710_, lean_object* v_a_3711_, lean_object* v_a_3712_, lean_object* v_a_3713_, lean_object* v_a_3714_){
_start:
{
lean_object* v___x_3716_; 
v___x_3716_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3707_, v_k_3708_, v_a_3709_, v_a_3710_);
return v___x_3716_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___boxed(lean_object* v_fvarId_3717_, lean_object* v_k_3718_, lean_object* v_a_3719_, lean_object* v_a_3720_, lean_object* v_a_3721_, lean_object* v_a_3722_, lean_object* v_a_3723_, lean_object* v_a_3724_, lean_object* v_a_3725_){
_start:
{
lean_object* v_res_3726_; 
v_res_3726_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded(v_fvarId_3717_, v_k_3718_, v_a_3719_, v_a_3720_, v_a_3721_, v_a_3722_, v_a_3723_, v_a_3724_);
lean_dec(v_a_3724_);
lean_dec_ref(v_a_3723_);
lean_dec(v_a_3722_);
lean_dec_ref(v_a_3721_);
lean_dec(v_a_3720_);
lean_dec_ref(v_a_3719_);
return v_res_3726_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(lean_object* v_a_3727_, lean_object* v_x_3728_){
_start:
{
if (!lean_is_scalar(v_x_3728_))
{
lean_object* v_key_3729_; lean_object* v_value_3730_; lean_object* v_tail_3731_; lean_object* v___x_3733_; uint8_t v_isShared_3734_; uint8_t v_isSharedCheck_3740_; 
v_key_3729_ = lean_ctor_get(v_x_3728_, 0);
v_value_3730_ = lean_ctor_get(v_x_3728_, 1);
v_tail_3731_ = lean_ctor_get(v_x_3728_, 2);
v_isSharedCheck_3740_ = !lean_is_exclusive(v_x_3728_);
if (v_isSharedCheck_3740_ == 0)
{
v___x_3733_ = v_x_3728_;
v_isShared_3734_ = v_isSharedCheck_3740_;
goto v_resetjp_3732_;
}
else
{
lean_inc(v_tail_3731_);
lean_inc(v_value_3730_);
lean_inc(v_key_3729_);
lean_dec(v_x_3728_);
v___x_3733_ = lean_box(0);
v_isShared_3734_ = v_isSharedCheck_3740_;
goto v_resetjp_3732_;
}
v_resetjp_3732_:
{
uint8_t v___x_3735_; 
v___x_3735_ = l_Lean_instBEqFVarId_beq(v_key_3729_, v_a_3727_);
if (v___x_3735_ == 0)
{
lean_object* v___x_3736_; lean_object* v___x_3738_; 
v___x_3736_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3727_, v_tail_3731_);
if (v_isShared_3734_ == 0)
{
lean_ctor_set(v___x_3733_, 2, v___x_3736_);
v___x_3738_ = v___x_3733_;
goto v_reusejp_3737_;
}
else
{
lean_object* v_reuseFailAlloc_3739_; 
v_reuseFailAlloc_3739_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3739_, 0, v_key_3729_);
lean_ctor_set(v_reuseFailAlloc_3739_, 1, v_value_3730_);
lean_ctor_set(v_reuseFailAlloc_3739_, 2, v___x_3736_);
v___x_3738_ = v_reuseFailAlloc_3739_;
goto v_reusejp_3737_;
}
v_reusejp_3737_:
{
return v___x_3738_;
}
}
else
{
lean_del_object(v___x_3733_);
lean_dec(v_value_3730_);
lean_dec(v_key_3729_);
return v_tail_3731_;
}
}
}
else
{
return v_x_3728_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg___boxed(lean_object* v_a_3741_, lean_object* v_x_3742_){
_start:
{
lean_object* v_res_3743_; 
v_res_3743_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3741_, v_x_3742_);
lean_dec(v_a_3741_);
return v_res_3743_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(lean_object* v_m_3744_, lean_object* v_a_3745_){
_start:
{
lean_object* v_size_3746_; lean_object* v_buckets_3747_; lean_object* v___x_3748_; uint64_t v___x_3749_; uint64_t v___x_3750_; uint64_t v___x_3751_; uint64_t v_fold_3752_; uint64_t v___x_3753_; uint64_t v___x_3754_; uint64_t v___x_3755_; size_t v___x_3756_; size_t v___x_3757_; size_t v___x_3758_; size_t v___x_3759_; size_t v___x_3760_; lean_object* v_bkt_3761_; uint8_t v___x_3762_; 
v_size_3746_ = lean_ctor_get(v_m_3744_, 0);
v_buckets_3747_ = lean_ctor_get(v_m_3744_, 1);
v___x_3748_ = lean_array_get_size(v_buckets_3747_);
v___x_3749_ = l_Lean_instHashableFVarId_hash(v_a_3745_);
v___x_3750_ = 32ULL;
v___x_3751_ = lean_uint64_shift_right(v___x_3749_, v___x_3750_);
v_fold_3752_ = lean_uint64_xor(v___x_3749_, v___x_3751_);
v___x_3753_ = 16ULL;
v___x_3754_ = lean_uint64_shift_right(v_fold_3752_, v___x_3753_);
v___x_3755_ = lean_uint64_xor(v_fold_3752_, v___x_3754_);
v___x_3756_ = lean_uint64_to_usize(v___x_3755_);
v___x_3757_ = lean_usize_of_nat(v___x_3748_);
v___x_3758_ = ((size_t)1ULL);
v___x_3759_ = lean_usize_sub(v___x_3757_, v___x_3758_);
v___x_3760_ = lean_usize_land(v___x_3756_, v___x_3759_);
v_bkt_3761_ = lean_array_uget_borrowed(v_buckets_3747_, v___x_3760_);
v___x_3762_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_3745_, v_bkt_3761_);
if (v___x_3762_ == 0)
{
return v_m_3744_;
}
else
{
lean_object* v___x_3764_; uint8_t v_isShared_3765_; uint8_t v_isSharedCheck_3775_; 
lean_inc(v_bkt_3761_);
lean_inc_ref(v_buckets_3747_);
lean_inc(v_size_3746_);
v_isSharedCheck_3775_ = !lean_is_exclusive(v_m_3744_);
if (v_isSharedCheck_3775_ == 0)
{
lean_object* v_unused_3776_; lean_object* v_unused_3777_; 
v_unused_3776_ = lean_ctor_get(v_m_3744_, 1);
lean_dec(v_unused_3776_);
v_unused_3777_ = lean_ctor_get(v_m_3744_, 0);
lean_dec(v_unused_3777_);
v___x_3764_ = v_m_3744_;
v_isShared_3765_ = v_isSharedCheck_3775_;
goto v_resetjp_3763_;
}
else
{
lean_dec(v_m_3744_);
v___x_3764_ = lean_box(0);
v_isShared_3765_ = v_isSharedCheck_3775_;
goto v_resetjp_3763_;
}
v_resetjp_3763_:
{
lean_object* v___x_3766_; lean_object* v_buckets_x27_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; lean_object* v___x_3770_; lean_object* v___x_3771_; lean_object* v___x_3773_; 
v___x_3766_ = lean_box(0);
v_buckets_x27_3767_ = lean_array_uset(v_buckets_3747_, v___x_3760_, v___x_3766_);
v___x_3768_ = lean_unsigned_to_nat(1u);
v___x_3769_ = lean_nat_sub(v_size_3746_, v___x_3768_);
lean_dec(v_size_3746_);
v___x_3770_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3745_, v_bkt_3761_);
v___x_3771_ = lean_array_uset(v_buckets_x27_3767_, v___x_3760_, v___x_3770_);
if (v_isShared_3765_ == 0)
{
lean_ctor_set(v___x_3764_, 1, v___x_3771_);
lean_ctor_set(v___x_3764_, 0, v___x_3769_);
v___x_3773_ = v___x_3764_;
goto v_reusejp_3772_;
}
else
{
lean_object* v_reuseFailAlloc_3774_; 
v_reuseFailAlloc_3774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3774_, 0, v___x_3769_);
lean_ctor_set(v_reuseFailAlloc_3774_, 1, v___x_3771_);
v___x_3773_ = v_reuseFailAlloc_3774_;
goto v_reusejp_3772_;
}
v_reusejp_3772_:
{
return v___x_3773_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg___boxed(lean_object* v_m_3778_, lean_object* v_a_3779_){
_start:
{
lean_object* v_res_3780_; 
v_res_3780_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_m_3778_, v_a_3779_);
lean_dec(v_a_3779_);
return v_res_3780_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(lean_object* v_as_3781_, size_t v_i_3782_, size_t v_stop_3783_, lean_object* v_b_3784_, lean_object* v___y_3785_, lean_object* v___y_3786_){
_start:
{
uint8_t v___x_3788_; 
v___x_3788_ = lean_usize_dec_eq(v_i_3782_, v_stop_3783_);
if (v___x_3788_ == 0)
{
lean_object* v___x_3789_; lean_object* v_fvarId_3790_; lean_object* v___x_3791_; 
v___x_3789_ = lean_array_uget_borrowed(v_as_3781_, v_i_3782_);
v_fvarId_3790_ = lean_ctor_get(v___x_3789_, 0);
lean_inc(v_fvarId_3790_);
v___x_3791_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3790_, v_b_3784_, v___y_3785_, v___y_3786_);
if (lean_ptr_tag(v___x_3791_) == 0)
{
lean_object* v_a_3792_; lean_object* v___x_3793_; lean_object* v_vars_3794_; lean_object* v_borrows_3795_; lean_object* v___x_3797_; uint8_t v_isShared_3798_; uint8_t v_isSharedCheck_3808_; 
v_a_3792_ = lean_ctor_get(v___x_3791_, 0);
lean_inc(v_a_3792_);
lean_dec_ref_known(v___x_3791_, 1);
v___x_3793_ = lean_st_ref_take(v___y_3786_);
v_vars_3794_ = lean_ctor_get(v___x_3793_, 0);
v_borrows_3795_ = lean_ctor_get(v___x_3793_, 1);
v_isSharedCheck_3808_ = !lean_is_exclusive(v___x_3793_);
if (v_isSharedCheck_3808_ == 0)
{
v___x_3797_ = v___x_3793_;
v_isShared_3798_ = v_isSharedCheck_3808_;
goto v_resetjp_3796_;
}
else
{
lean_inc(v_borrows_3795_);
lean_inc(v_vars_3794_);
lean_dec(v___x_3793_);
v___x_3797_ = lean_box(0);
v_isShared_3798_ = v_isSharedCheck_3808_;
goto v_resetjp_3796_;
}
v_resetjp_3796_:
{
lean_object* v_vars_3799_; lean_object* v_borrows_3800_; lean_object* v___x_3802_; 
v_vars_3799_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_vars_3794_, v_fvarId_3790_);
v_borrows_3800_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_borrows_3795_, v_fvarId_3790_);
if (v_isShared_3798_ == 0)
{
lean_ctor_set(v___x_3797_, 1, v_borrows_3800_);
lean_ctor_set(v___x_3797_, 0, v_vars_3799_);
v___x_3802_ = v___x_3797_;
goto v_reusejp_3801_;
}
else
{
lean_object* v_reuseFailAlloc_3807_; 
v_reuseFailAlloc_3807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3807_, 0, v_vars_3799_);
lean_ctor_set(v_reuseFailAlloc_3807_, 1, v_borrows_3800_);
v___x_3802_ = v_reuseFailAlloc_3807_;
goto v_reusejp_3801_;
}
v_reusejp_3801_:
{
lean_object* v___x_3803_; size_t v___x_3804_; size_t v___x_3805_; 
v___x_3803_ = lean_st_ref_put(v___y_3786_, v___x_3802_);
v___x_3804_ = ((size_t)1ULL);
v___x_3805_ = lean_usize_add(v_i_3782_, v___x_3804_);
v_i_3782_ = v___x_3805_;
v_b_3784_ = v_a_3792_;
goto _start;
}
}
}
else
{
return v___x_3791_;
}
}
else
{
lean_object* v___x_3809_; 
v___x_3809_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3809_, 0, v_b_3784_);
return v___x_3809_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg___boxed(lean_object* v_as_3810_, lean_object* v_i_3811_, lean_object* v_stop_3812_, lean_object* v_b_3813_, lean_object* v___y_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_){
_start:
{
size_t v_i_boxed_3817_; size_t v_stop_boxed_3818_; lean_object* v_res_3819_; 
v_i_boxed_3817_ = lean_unbox_usize(v_i_3811_);
lean_dec(v_i_3811_);
v_stop_boxed_3818_ = lean_unbox_usize(v_stop_3812_);
lean_dec(v_stop_3812_);
v_res_3819_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(v_as_3810_, v_i_boxed_3817_, v_stop_boxed_3818_, v_b_3813_, v___y_3814_, v___y_3815_);
lean_dec(v___y_3815_);
lean_dec_ref(v___y_3814_);
lean_dec_ref(v_as_3810_);
return v_res_3819_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(lean_object* v_ps_3820_, lean_object* v_k_3821_, lean_object* v_a_3822_, lean_object* v_a_3823_, lean_object* v_a_3824_, lean_object* v_a_3825_, lean_object* v_a_3826_, lean_object* v_a_3827_){
_start:
{
lean_object* v___x_3829_; lean_object* v___x_3830_; uint8_t v___x_3831_; 
v___x_3829_ = lean_unsigned_to_nat(0u);
v___x_3830_ = lean_array_get_size(v_ps_3820_);
v___x_3831_ = lean_nat_dec_lt(v___x_3829_, v___x_3830_);
if (v___x_3831_ == 0)
{
lean_object* v___x_3832_; 
v___x_3832_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3832_, 0, v_k_3821_);
return v___x_3832_;
}
else
{
size_t v___x_3833_; size_t v___x_3834_; lean_object* v___x_3835_; 
v___x_3833_ = ((size_t)0ULL);
v___x_3834_ = lean_usize_of_nat(v___x_3830_);
v___x_3835_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(v_ps_3820_, v___x_3833_, v___x_3834_, v_k_3821_, v_a_3822_, v_a_3823_);
return v___x_3835_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams___boxed(lean_object* v_ps_3836_, lean_object* v_k_3837_, lean_object* v_a_3838_, lean_object* v_a_3839_, lean_object* v_a_3840_, lean_object* v_a_3841_, lean_object* v_a_3842_, lean_object* v_a_3843_, lean_object* v_a_3844_){
_start:
{
lean_object* v_res_3845_; 
v_res_3845_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_ps_3836_, v_k_3837_, v_a_3838_, v_a_3839_, v_a_3840_, v_a_3841_, v_a_3842_, v_a_3843_);
lean_dec(v_a_3843_);
lean_dec_ref(v_a_3842_);
lean_dec(v_a_3841_);
lean_dec_ref(v_a_3840_);
lean_dec(v_a_3839_);
lean_dec_ref(v_a_3838_);
lean_dec_ref(v_ps_3836_);
return v_res_3845_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0(lean_object* v_00_u03b2_3846_, lean_object* v_m_3847_, lean_object* v_a_3848_){
_start:
{
lean_object* v___x_3849_; 
v___x_3849_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_m_3847_, v_a_3848_);
return v___x_3849_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___boxed(lean_object* v_00_u03b2_3850_, lean_object* v_m_3851_, lean_object* v_a_3852_){
_start:
{
lean_object* v_res_3853_; 
v_res_3853_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0(v_00_u03b2_3850_, v_m_3851_, v_a_3852_);
lean_dec(v_a_3852_);
return v_res_3853_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1(lean_object* v_as_3854_, size_t v_i_3855_, size_t v_stop_3856_, lean_object* v_b_3857_, lean_object* v___y_3858_, lean_object* v___y_3859_, lean_object* v___y_3860_, lean_object* v___y_3861_, lean_object* v___y_3862_, lean_object* v___y_3863_){
_start:
{
lean_object* v___x_3865_; 
v___x_3865_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(v_as_3854_, v_i_3855_, v_stop_3856_, v_b_3857_, v___y_3858_, v___y_3859_);
return v___x_3865_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___boxed(lean_object* v_as_3866_, lean_object* v_i_3867_, lean_object* v_stop_3868_, lean_object* v_b_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_, lean_object* v___y_3872_, lean_object* v___y_3873_, lean_object* v___y_3874_, lean_object* v___y_3875_, lean_object* v___y_3876_){
_start:
{
size_t v_i_boxed_3877_; size_t v_stop_boxed_3878_; lean_object* v_res_3879_; 
v_i_boxed_3877_ = lean_unbox_usize(v_i_3867_);
lean_dec(v_i_3867_);
v_stop_boxed_3878_ = lean_unbox_usize(v_stop_3868_);
lean_dec(v_stop_3868_);
v_res_3879_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1(v_as_3866_, v_i_boxed_3877_, v_stop_boxed_3878_, v_b_3869_, v___y_3870_, v___y_3871_, v___y_3872_, v___y_3873_, v___y_3874_, v___y_3875_);
lean_dec(v___y_3875_);
lean_dec_ref(v___y_3874_);
lean_dec(v___y_3873_);
lean_dec_ref(v___y_3872_);
lean_dec(v___y_3871_);
lean_dec_ref(v___y_3870_);
lean_dec_ref(v_as_3866_);
return v_res_3879_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0(lean_object* v_00_u03b2_3880_, lean_object* v_a_3881_, lean_object* v_x_3882_){
_start:
{
lean_object* v___x_3883_; 
v___x_3883_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3881_, v_x_3882_);
return v___x_3883_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3884_, lean_object* v_a_3885_, lean_object* v_x_3886_){
_start:
{
lean_object* v_res_3887_; 
v_res_3887_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0(v_00_u03b2_3884_, v_a_3885_, v_x_3886_);
lean_dec(v_a_3885_);
return v_res_3887_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3888_; 
v___x_3888_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_3888_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(lean_object* v_msg_3889_){
_start:
{
lean_object* v___x_3890_; lean_object* v___x_3891_; 
v___x_3890_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0);
v___x_3891_ = lean_panic_fn_borrowed(v___x_3890_, v_msg_3889_);
return v___x_3891_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0(void){
_start:
{
lean_object* v___x_3892_; 
v___x_3892_ = l_Lean_Compiler_LCNF_instInhabitedSignature_default___redArg();
return v___x_3892_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1(lean_object* v_msg_3893_){
_start:
{
lean_object* v___x_3894_; lean_object* v___x_3895_; 
v___x_3894_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0);
v___x_3895_ = lean_panic_fn_borrowed(v___x_3894_, v_msg_3893_);
return v___x_3895_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(lean_object* v_msg_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_, lean_object* v___y_3900_, lean_object* v___y_3901_, lean_object* v___y_3902_){
_start:
{
lean_object* v___x_3904_; lean_object* v___x_3905_; lean_object* v_toApplicative_3906_; lean_object* v___x_3908_; uint8_t v_isShared_3909_; uint8_t v_isSharedCheck_3969_; 
v___x_3904_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0);
v___x_3905_ = l_StateRefT_x27_instMonad___redArg(v___x_3904_);
v_toApplicative_3906_ = lean_ctor_get(v___x_3905_, 0);
v_isSharedCheck_3969_ = !lean_is_exclusive(v___x_3905_);
if (v_isSharedCheck_3969_ == 0)
{
lean_object* v_unused_3970_; 
v_unused_3970_ = lean_ctor_get(v___x_3905_, 1);
lean_dec(v_unused_3970_);
v___x_3908_ = v___x_3905_;
v_isShared_3909_ = v_isSharedCheck_3969_;
goto v_resetjp_3907_;
}
else
{
lean_inc(v_toApplicative_3906_);
lean_dec(v___x_3905_);
v___x_3908_ = lean_box(0);
v_isShared_3909_ = v_isSharedCheck_3969_;
goto v_resetjp_3907_;
}
v_resetjp_3907_:
{
lean_object* v_toFunctor_3910_; lean_object* v_toSeq_3911_; lean_object* v_toSeqLeft_3912_; lean_object* v_toSeqRight_3913_; lean_object* v___x_3915_; uint8_t v_isShared_3916_; uint8_t v_isSharedCheck_3967_; 
v_toFunctor_3910_ = lean_ctor_get(v_toApplicative_3906_, 0);
v_toSeq_3911_ = lean_ctor_get(v_toApplicative_3906_, 2);
v_toSeqLeft_3912_ = lean_ctor_get(v_toApplicative_3906_, 3);
v_toSeqRight_3913_ = lean_ctor_get(v_toApplicative_3906_, 4);
v_isSharedCheck_3967_ = !lean_is_exclusive(v_toApplicative_3906_);
if (v_isSharedCheck_3967_ == 0)
{
lean_object* v_unused_3968_; 
v_unused_3968_ = lean_ctor_get(v_toApplicative_3906_, 1);
lean_dec(v_unused_3968_);
v___x_3915_ = v_toApplicative_3906_;
v_isShared_3916_ = v_isSharedCheck_3967_;
goto v_resetjp_3914_;
}
else
{
lean_inc(v_toSeqRight_3913_);
lean_inc(v_toSeqLeft_3912_);
lean_inc(v_toSeq_3911_);
lean_inc(v_toFunctor_3910_);
lean_dec(v_toApplicative_3906_);
v___x_3915_ = lean_box(0);
v_isShared_3916_ = v_isSharedCheck_3967_;
goto v_resetjp_3914_;
}
v_resetjp_3914_:
{
lean_object* v___f_3917_; lean_object* v___f_3918_; lean_object* v___f_3919_; lean_object* v___f_3920_; lean_object* v___x_3921_; lean_object* v___f_3922_; lean_object* v___f_3923_; lean_object* v___f_3924_; lean_object* v___x_3926_; 
v___f_3917_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__1));
v___f_3918_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__2));
lean_inc_ref(v_toFunctor_3910_);
v___f_3919_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3919_, 0, v_toFunctor_3910_);
v___f_3920_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3920_, 0, v_toFunctor_3910_);
v___x_3921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3921_, 0, v___f_3919_);
lean_ctor_set(v___x_3921_, 1, v___f_3920_);
v___f_3922_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3922_, 0, v_toSeqRight_3913_);
v___f_3923_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3923_, 0, v_toSeqLeft_3912_);
v___f_3924_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3924_, 0, v_toSeq_3911_);
if (v_isShared_3916_ == 0)
{
lean_ctor_set(v___x_3915_, 4, v___f_3922_);
lean_ctor_set(v___x_3915_, 3, v___f_3923_);
lean_ctor_set(v___x_3915_, 2, v___f_3924_);
lean_ctor_set(v___x_3915_, 1, v___f_3917_);
lean_ctor_set(v___x_3915_, 0, v___x_3921_);
v___x_3926_ = v___x_3915_;
goto v_reusejp_3925_;
}
else
{
lean_object* v_reuseFailAlloc_3966_; 
v_reuseFailAlloc_3966_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3966_, 0, v___x_3921_);
lean_ctor_set(v_reuseFailAlloc_3966_, 1, v___f_3917_);
lean_ctor_set(v_reuseFailAlloc_3966_, 2, v___f_3924_);
lean_ctor_set(v_reuseFailAlloc_3966_, 3, v___f_3923_);
lean_ctor_set(v_reuseFailAlloc_3966_, 4, v___f_3922_);
v___x_3926_ = v_reuseFailAlloc_3966_;
goto v_reusejp_3925_;
}
v_reusejp_3925_:
{
lean_object* v___x_3928_; 
if (v_isShared_3909_ == 0)
{
lean_ctor_set(v___x_3908_, 1, v___f_3918_);
lean_ctor_set(v___x_3908_, 0, v___x_3926_);
v___x_3928_ = v___x_3908_;
goto v_reusejp_3927_;
}
else
{
lean_object* v_reuseFailAlloc_3965_; 
v_reuseFailAlloc_3965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3965_, 0, v___x_3926_);
lean_ctor_set(v_reuseFailAlloc_3965_, 1, v___f_3918_);
v___x_3928_ = v_reuseFailAlloc_3965_;
goto v_reusejp_3927_;
}
v_reusejp_3927_:
{
lean_object* v___x_3929_; lean_object* v_toApplicative_3930_; lean_object* v___x_3932_; uint8_t v_isShared_3933_; uint8_t v_isSharedCheck_3963_; 
v___x_3929_ = l_StateRefT_x27_instMonad___redArg(v___x_3928_);
v_toApplicative_3930_ = lean_ctor_get(v___x_3929_, 0);
v_isSharedCheck_3963_ = !lean_is_exclusive(v___x_3929_);
if (v_isSharedCheck_3963_ == 0)
{
lean_object* v_unused_3964_; 
v_unused_3964_ = lean_ctor_get(v___x_3929_, 1);
lean_dec(v_unused_3964_);
v___x_3932_ = v___x_3929_;
v_isShared_3933_ = v_isSharedCheck_3963_;
goto v_resetjp_3931_;
}
else
{
lean_inc(v_toApplicative_3930_);
lean_dec(v___x_3929_);
v___x_3932_ = lean_box(0);
v_isShared_3933_ = v_isSharedCheck_3963_;
goto v_resetjp_3931_;
}
v_resetjp_3931_:
{
lean_object* v_toFunctor_3934_; lean_object* v_toSeq_3935_; lean_object* v_toSeqLeft_3936_; lean_object* v_toSeqRight_3937_; lean_object* v___x_3939_; uint8_t v_isShared_3940_; uint8_t v_isSharedCheck_3961_; 
v_toFunctor_3934_ = lean_ctor_get(v_toApplicative_3930_, 0);
v_toSeq_3935_ = lean_ctor_get(v_toApplicative_3930_, 2);
v_toSeqLeft_3936_ = lean_ctor_get(v_toApplicative_3930_, 3);
v_toSeqRight_3937_ = lean_ctor_get(v_toApplicative_3930_, 4);
v_isSharedCheck_3961_ = !lean_is_exclusive(v_toApplicative_3930_);
if (v_isSharedCheck_3961_ == 0)
{
lean_object* v_unused_3962_; 
v_unused_3962_ = lean_ctor_get(v_toApplicative_3930_, 1);
lean_dec(v_unused_3962_);
v___x_3939_ = v_toApplicative_3930_;
v_isShared_3940_ = v_isSharedCheck_3961_;
goto v_resetjp_3938_;
}
else
{
lean_inc(v_toSeqRight_3937_);
lean_inc(v_toSeqLeft_3936_);
lean_inc(v_toSeq_3935_);
lean_inc(v_toFunctor_3934_);
lean_dec(v_toApplicative_3930_);
v___x_3939_ = lean_box(0);
v_isShared_3940_ = v_isSharedCheck_3961_;
goto v_resetjp_3938_;
}
v_resetjp_3938_:
{
lean_object* v___f_3941_; lean_object* v___f_3942_; lean_object* v___f_3943_; lean_object* v___f_3944_; lean_object* v___x_3945_; lean_object* v___f_3946_; lean_object* v___f_3947_; lean_object* v___f_3948_; lean_object* v___x_3950_; 
v___f_3941_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__3));
v___f_3942_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__4));
lean_inc_ref(v_toFunctor_3934_);
v___f_3943_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3943_, 0, v_toFunctor_3934_);
v___f_3944_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3944_, 0, v_toFunctor_3934_);
v___x_3945_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3945_, 0, v___f_3943_);
lean_ctor_set(v___x_3945_, 1, v___f_3944_);
v___f_3946_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3946_, 0, v_toSeqRight_3937_);
v___f_3947_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3947_, 0, v_toSeqLeft_3936_);
v___f_3948_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3948_, 0, v_toSeq_3935_);
if (v_isShared_3940_ == 0)
{
lean_ctor_set(v___x_3939_, 4, v___f_3946_);
lean_ctor_set(v___x_3939_, 3, v___f_3947_);
lean_ctor_set(v___x_3939_, 2, v___f_3948_);
lean_ctor_set(v___x_3939_, 1, v___f_3941_);
lean_ctor_set(v___x_3939_, 0, v___x_3945_);
v___x_3950_ = v___x_3939_;
goto v_reusejp_3949_;
}
else
{
lean_object* v_reuseFailAlloc_3960_; 
v_reuseFailAlloc_3960_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3960_, 0, v___x_3945_);
lean_ctor_set(v_reuseFailAlloc_3960_, 1, v___f_3941_);
lean_ctor_set(v_reuseFailAlloc_3960_, 2, v___f_3948_);
lean_ctor_set(v_reuseFailAlloc_3960_, 3, v___f_3947_);
lean_ctor_set(v_reuseFailAlloc_3960_, 4, v___f_3946_);
v___x_3950_ = v_reuseFailAlloc_3960_;
goto v_reusejp_3949_;
}
v_reusejp_3949_:
{
lean_object* v___x_3952_; 
if (v_isShared_3933_ == 0)
{
lean_ctor_set(v___x_3932_, 1, v___f_3942_);
lean_ctor_set(v___x_3932_, 0, v___x_3950_);
v___x_3952_ = v___x_3932_;
goto v_reusejp_3951_;
}
else
{
lean_object* v_reuseFailAlloc_3959_; 
v_reuseFailAlloc_3959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3959_, 0, v___x_3950_);
lean_ctor_set(v_reuseFailAlloc_3959_, 1, v___f_3942_);
v___x_3952_ = v_reuseFailAlloc_3959_;
goto v_reusejp_3951_;
}
v_reusejp_3951_:
{
lean_object* v___x_3953_; lean_object* v___x_3954_; lean_object* v___x_3955_; lean_object* v___f_3956_; lean_object* v___x_13511__overap_3957_; lean_object* v___x_3958_; 
v___x_3953_ = l_StateRefT_x27_instMonad___redArg(v___x_3952_);
v___x_3954_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0);
v___x_3955_ = l_instInhabitedOfMonad___redArg(v___x_3953_, v___x_3954_);
v___f_3956_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3956_, 0, v___x_3955_);
v___x_13511__overap_3957_ = lean_panic_fn_borrowed(v___f_3956_, v_msg_3896_);
lean_dec_ref(v___f_3956_);
lean_inc(v___y_3902_);
lean_inc_ref(v___y_3901_);
lean_inc(v___y_3900_);
lean_inc_ref(v___y_3899_);
lean_inc(v___y_3898_);
lean_inc_ref(v___y_3897_);
v___x_3958_ = lean_apply_7(v___x_13511__overap_3957_, v___y_3897_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_, v___y_3902_, lean_box(0));
return v___x_3958_;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2___boxed(lean_object* v_msg_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_, lean_object* v___y_3974_, lean_object* v___y_3975_, lean_object* v___y_3976_, lean_object* v___y_3977_, lean_object* v___y_3978_){
_start:
{
lean_object* v_res_3979_; 
v_res_3979_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(v_msg_3971_, v___y_3972_, v___y_3973_, v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_);
lean_dec(v___y_3977_);
lean_dec_ref(v___y_3976_);
lean_dec(v___y_3975_);
lean_dec_ref(v___y_3974_);
lean_dec(v___y_3973_);
lean_dec_ref(v___y_3972_);
return v_res_3979_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2(void){
_start:
{
lean_object* v___x_3982_; lean_object* v___x_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; lean_object* v___x_3986_; lean_object* v___x_3987_; 
v___x_3982_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_3983_ = lean_unsigned_to_nat(9u);
v___x_3984_ = lean_unsigned_to_nat(649u);
v___x_3985_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__1));
v___x_3986_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__0));
v___x_3987_ = l_mkPanicMessageWithDecl(v___x_3986_, v___x_3985_, v___x_3984_, v___x_3983_, v___x_3982_);
return v___x_3987_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11(void){
_start:
{
lean_object* v___x_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4005_; 
v___x_4000_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__10));
v___x_4001_ = lean_unsigned_to_nat(14u);
v___x_4002_ = lean_unsigned_to_nat(22u);
v___x_4003_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__9));
v___x_4004_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__8));
v___x_4005_ = l_mkPanicMessageWithDecl(v___x_4004_, v___x_4003_, v___x_4002_, v___x_4001_, v___x_4000_);
return v___x_4005_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13(void){
_start:
{
lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___x_4009_; lean_object* v___x_4010_; lean_object* v___x_4011_; lean_object* v___x_4012_; 
v___x_4007_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_4008_ = lean_unsigned_to_nat(22u);
v___x_4009_ = lean_unsigned_to_nat(575u);
v___x_4010_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__12));
v___x_4011_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_4012_ = l_mkPanicMessageWithDecl(v___x_4011_, v___x_4010_, v___x_4009_, v___x_4008_, v___x_4007_);
return v___x_4012_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(lean_object* v_code_4013_, lean_object* v_decl_4014_, lean_object* v_k_4015_, lean_object* v_a_4016_, lean_object* v_a_4017_, lean_object* v_a_4018_, lean_object* v_a_4019_, lean_object* v_a_4020_, lean_object* v_a_4021_){
_start:
{
lean_object* v_fvarId_4023_; lean_object* v_value_4024_; lean_object* v_k_4026_; lean_object* v___y_4027_; lean_object* v___y_4028_; lean_object* v___y_4029_; lean_object* v___y_4030_; lean_object* v___y_4031_; lean_object* v___y_4032_; lean_object* v_k_4064_; lean_object* v___y_4065_; lean_object* v___y_4066_; lean_object* v___y_4067_; lean_object* v___y_4068_; lean_object* v___y_4069_; lean_object* v___y_4070_; lean_object* v___x_4099_; 
v_fvarId_4023_ = lean_ctor_get(v_decl_4014_, 0);
lean_inc_n(v_fvarId_4023_, 2);
v_value_4024_ = lean_ctor_get(v_decl_4014_, 3);
lean_inc(v_value_4024_);
v___x_4099_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_4023_, v_k_4015_, v_a_4016_, v_a_4017_);
switch(lean_obj_tag(v_value_4024_))
{
case 4:
{
lean_object* v_a_4100_; lean_object* v___x_4102_; uint8_t v_isShared_4103_; uint8_t v_isSharedCheck_4142_; 
v_a_4100_ = lean_ctor_get(v___x_4099_, 0);
v_isSharedCheck_4142_ = !lean_is_exclusive(v___x_4099_);
if (v_isSharedCheck_4142_ == 0)
{
v___x_4102_ = v___x_4099_;
v_isShared_4103_ = v_isSharedCheck_4142_;
goto v_resetjp_4101_;
}
else
{
lean_inc(v_a_4100_);
lean_dec(v___x_4099_);
v___x_4102_ = lean_box(0);
v_isShared_4103_ = v_isSharedCheck_4142_;
goto v_resetjp_4101_;
}
v_resetjp_4101_:
{
lean_object* v_fvarId_4104_; lean_object* v_args_4105_; lean_object* v___x_4107_; 
v_fvarId_4104_ = lean_ctor_get(v_value_4024_, 0);
v_args_4105_ = lean_ctor_get(v_value_4024_, 1);
lean_inc(v_fvarId_4104_);
if (v_isShared_4103_ == 0)
{
lean_ctor_set_tag(v___x_4102_, 1);
lean_ctor_set(v___x_4102_, 0, v_fvarId_4104_);
v___x_4107_ = v___x_4102_;
goto v_reusejp_4106_;
}
else
{
lean_object* v_reuseFailAlloc_4141_; 
v_reuseFailAlloc_4141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4141_, 0, v_fvarId_4104_);
v___x_4107_ = v_reuseFailAlloc_4141_;
goto v_reusejp_4106_;
}
v_reusejp_4106_:
{
lean_object* v___x_4108_; lean_object* v___y_4110_; 
lean_inc_ref(v_args_4105_);
v___x_4108_ = lean_array_push(v_args_4105_, v___x_4107_);
if (lean_ptr_tag(v_code_4013_) == 0)
{
lean_object* v_decl_4113_; lean_object* v_k_4114_; size_t v___x_4115_; size_t v___x_4116_; uint8_t v___x_4117_; 
v_decl_4113_ = lean_ctor_get(v_code_4013_, 0);
v_k_4114_ = lean_ctor_get(v_code_4013_, 1);
v___x_4115_ = lean_ptr_addr(v_k_4114_);
v___x_4116_ = lean_ptr_addr(v_a_4100_);
v___x_4117_ = lean_usize_dec_eq(v___x_4115_, v___x_4116_);
if (v___x_4117_ == 0)
{
lean_object* v___x_4119_; uint8_t v_isShared_4120_; uint8_t v_isSharedCheck_4124_; 
v_isSharedCheck_4124_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4124_ == 0)
{
lean_object* v_unused_4125_; lean_object* v_unused_4126_; 
v_unused_4125_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4125_);
v_unused_4126_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4126_);
v___x_4119_ = v_code_4013_;
v_isShared_4120_ = v_isSharedCheck_4124_;
goto v_resetjp_4118_;
}
else
{
lean_dec(v_code_4013_);
v___x_4119_ = lean_box(0);
v_isShared_4120_ = v_isSharedCheck_4124_;
goto v_resetjp_4118_;
}
v_resetjp_4118_:
{
lean_object* v___x_4122_; 
if (v_isShared_4120_ == 0)
{
lean_ctor_set(v___x_4119_, 1, v_a_4100_);
lean_ctor_set(v___x_4119_, 0, v_decl_4014_);
v___x_4122_ = v___x_4119_;
goto v_reusejp_4121_;
}
else
{
lean_object* v_reuseFailAlloc_4123_; 
v_reuseFailAlloc_4123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4123_, 0, v_decl_4014_);
lean_ctor_set(v_reuseFailAlloc_4123_, 1, v_a_4100_);
v___x_4122_ = v_reuseFailAlloc_4123_;
goto v_reusejp_4121_;
}
v_reusejp_4121_:
{
v___y_4110_ = v___x_4122_;
goto v___jp_4109_;
}
}
}
else
{
size_t v___x_4127_; size_t v___x_4128_; uint8_t v___x_4129_; 
v___x_4127_ = lean_ptr_addr(v_decl_4113_);
v___x_4128_ = lean_ptr_addr(v_decl_4014_);
v___x_4129_ = lean_usize_dec_eq(v___x_4127_, v___x_4128_);
if (v___x_4129_ == 0)
{
lean_object* v___x_4131_; uint8_t v_isShared_4132_; uint8_t v_isSharedCheck_4136_; 
v_isSharedCheck_4136_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4136_ == 0)
{
lean_object* v_unused_4137_; lean_object* v_unused_4138_; 
v_unused_4137_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4137_);
v_unused_4138_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4138_);
v___x_4131_ = v_code_4013_;
v_isShared_4132_ = v_isSharedCheck_4136_;
goto v_resetjp_4130_;
}
else
{
lean_dec(v_code_4013_);
v___x_4131_ = lean_box(0);
v_isShared_4132_ = v_isSharedCheck_4136_;
goto v_resetjp_4130_;
}
v_resetjp_4130_:
{
lean_object* v___x_4134_; 
if (v_isShared_4132_ == 0)
{
lean_ctor_set(v___x_4131_, 1, v_a_4100_);
lean_ctor_set(v___x_4131_, 0, v_decl_4014_);
v___x_4134_ = v___x_4131_;
goto v_reusejp_4133_;
}
else
{
lean_object* v_reuseFailAlloc_4135_; 
v_reuseFailAlloc_4135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4135_, 0, v_decl_4014_);
lean_ctor_set(v_reuseFailAlloc_4135_, 1, v_a_4100_);
v___x_4134_ = v_reuseFailAlloc_4135_;
goto v_reusejp_4133_;
}
v_reusejp_4133_:
{
v___y_4110_ = v___x_4134_;
goto v___jp_4109_;
}
}
}
else
{
lean_dec(v_a_4100_);
lean_dec_ref(v_decl_4014_);
v___y_4110_ = v_code_4013_;
goto v___jp_4109_;
}
}
}
else
{
lean_object* v___x_4139_; lean_object* v___x_4140_; 
lean_dec(v_a_4100_);
lean_dec_ref(v_decl_4014_);
lean_dec_ref(v_code_4013_);
v___x_4139_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4140_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4139_);
v___y_4110_ = v___x_4140_;
goto v___jp_4109_;
}
v___jp_4109_:
{
lean_object* v___x_4111_; 
v___x_4111_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v___x_4108_, v___y_4110_, v_a_4016_, v_a_4017_, v_a_4018_, v_a_4019_, v_a_4020_, v_a_4021_);
lean_dec_ref(v___x_4108_);
if (lean_ptr_tag(v___x_4111_) == 0)
{
lean_object* v_a_4112_; 
v_a_4112_ = lean_ctor_get(v___x_4111_, 0);
lean_inc(v_a_4112_);
lean_dec_ref_known(v___x_4111_, 1);
v_k_4026_ = v_a_4112_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
else
{
lean_dec_ref_known(v_value_4024_, 2);
lean_dec(v_fvarId_4023_);
return v___x_4111_;
}
}
}
}
}
case 5:
{
lean_object* v_a_4143_; lean_object* v_args_4144_; lean_object* v___y_4146_; 
v_a_4143_ = lean_ctor_get(v___x_4099_, 0);
lean_inc(v_a_4143_);
lean_dec_ref(v___x_4099_);
v_args_4144_ = lean_ctor_get(v_value_4024_, 1);
if (lean_ptr_tag(v_code_4013_) == 0)
{
lean_object* v_decl_4149_; lean_object* v_k_4150_; size_t v___x_4151_; size_t v___x_4152_; uint8_t v___x_4153_; 
v_decl_4149_ = lean_ctor_get(v_code_4013_, 0);
v_k_4150_ = lean_ctor_get(v_code_4013_, 1);
v___x_4151_ = lean_ptr_addr(v_k_4150_);
v___x_4152_ = lean_ptr_addr(v_a_4143_);
v___x_4153_ = lean_usize_dec_eq(v___x_4151_, v___x_4152_);
if (v___x_4153_ == 0)
{
lean_object* v___x_4155_; uint8_t v_isShared_4156_; uint8_t v_isSharedCheck_4160_; 
v_isSharedCheck_4160_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4160_ == 0)
{
lean_object* v_unused_4161_; lean_object* v_unused_4162_; 
v_unused_4161_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4161_);
v_unused_4162_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4162_);
v___x_4155_ = v_code_4013_;
v_isShared_4156_ = v_isSharedCheck_4160_;
goto v_resetjp_4154_;
}
else
{
lean_dec(v_code_4013_);
v___x_4155_ = lean_box(0);
v_isShared_4156_ = v_isSharedCheck_4160_;
goto v_resetjp_4154_;
}
v_resetjp_4154_:
{
lean_object* v___x_4158_; 
if (v_isShared_4156_ == 0)
{
lean_ctor_set(v___x_4155_, 1, v_a_4143_);
lean_ctor_set(v___x_4155_, 0, v_decl_4014_);
v___x_4158_ = v___x_4155_;
goto v_reusejp_4157_;
}
else
{
lean_object* v_reuseFailAlloc_4159_; 
v_reuseFailAlloc_4159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4159_, 0, v_decl_4014_);
lean_ctor_set(v_reuseFailAlloc_4159_, 1, v_a_4143_);
v___x_4158_ = v_reuseFailAlloc_4159_;
goto v_reusejp_4157_;
}
v_reusejp_4157_:
{
v___y_4146_ = v___x_4158_;
goto v___jp_4145_;
}
}
}
else
{
size_t v___x_4163_; size_t v___x_4164_; uint8_t v___x_4165_; 
v___x_4163_ = lean_ptr_addr(v_decl_4149_);
v___x_4164_ = lean_ptr_addr(v_decl_4014_);
v___x_4165_ = lean_usize_dec_eq(v___x_4163_, v___x_4164_);
if (v___x_4165_ == 0)
{
lean_object* v___x_4167_; uint8_t v_isShared_4168_; uint8_t v_isSharedCheck_4172_; 
v_isSharedCheck_4172_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4172_ == 0)
{
lean_object* v_unused_4173_; lean_object* v_unused_4174_; 
v_unused_4173_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4173_);
v_unused_4174_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4174_);
v___x_4167_ = v_code_4013_;
v_isShared_4168_ = v_isSharedCheck_4172_;
goto v_resetjp_4166_;
}
else
{
lean_dec(v_code_4013_);
v___x_4167_ = lean_box(0);
v_isShared_4168_ = v_isSharedCheck_4172_;
goto v_resetjp_4166_;
}
v_resetjp_4166_:
{
lean_object* v___x_4170_; 
if (v_isShared_4168_ == 0)
{
lean_ctor_set(v___x_4167_, 1, v_a_4143_);
lean_ctor_set(v___x_4167_, 0, v_decl_4014_);
v___x_4170_ = v___x_4167_;
goto v_reusejp_4169_;
}
else
{
lean_object* v_reuseFailAlloc_4171_; 
v_reuseFailAlloc_4171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4171_, 0, v_decl_4014_);
lean_ctor_set(v_reuseFailAlloc_4171_, 1, v_a_4143_);
v___x_4170_ = v_reuseFailAlloc_4171_;
goto v_reusejp_4169_;
}
v_reusejp_4169_:
{
v___y_4146_ = v___x_4170_;
goto v___jp_4145_;
}
}
}
else
{
lean_dec(v_a_4143_);
lean_dec_ref(v_decl_4014_);
v___y_4146_ = v_code_4013_;
goto v___jp_4145_;
}
}
}
else
{
lean_object* v___x_4175_; lean_object* v___x_4176_; 
lean_dec(v_a_4143_);
lean_dec_ref(v_decl_4014_);
lean_dec_ref(v_code_4013_);
v___x_4175_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4176_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4175_);
v___y_4146_ = v___x_4176_;
goto v___jp_4145_;
}
v___jp_4145_:
{
lean_object* v___x_4147_; 
v___x_4147_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_4144_, v___y_4146_, v_a_4016_, v_a_4017_, v_a_4018_, v_a_4019_, v_a_4020_, v_a_4021_);
if (lean_ptr_tag(v___x_4147_) == 0)
{
lean_object* v_a_4148_; 
v_a_4148_ = lean_ctor_get(v___x_4147_, 0);
lean_inc(v_a_4148_);
lean_dec_ref_known(v___x_4147_, 1);
v_k_4026_ = v_a_4148_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
else
{
lean_dec_ref_known(v_value_4024_, 2);
lean_dec(v_fvarId_4023_);
return v___x_4147_;
}
}
}
case 6:
{
lean_object* v_a_4177_; lean_object* v_var_4178_; lean_object* v___x_4179_; lean_object* v_a_4180_; lean_object* v___x_4181_; lean_object* v_borrows_4182_; uint8_t v___x_4183_; 
v_a_4177_ = lean_ctor_get(v___x_4099_, 0);
lean_inc(v_a_4177_);
lean_dec_ref(v___x_4099_);
v_var_4178_ = lean_ctor_get(v_value_4024_, 1);
lean_inc(v_var_4178_);
v___x_4179_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_var_4178_, v_a_4177_, v_a_4016_, v_a_4017_);
v_a_4180_ = lean_ctor_get(v___x_4179_, 0);
lean_inc(v_a_4180_);
lean_dec_ref(v___x_4179_);
v___x_4181_ = lean_st_ref_get(v_a_4017_);
v_borrows_4182_ = lean_ctor_get(v___x_4181_, 1);
lean_inc_ref(v_borrows_4182_);
lean_dec(v___x_4181_);
v___x_4183_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4182_, v_fvarId_4023_);
lean_dec_ref(v_borrows_4182_);
if (v___x_4183_ == 0)
{
lean_object* v_varMap_4184_; lean_object* v___x_4185_; uint8_t v_isDefiniteRef_4186_; uint8_t v_persistent_4187_; lean_object* v___x_4188_; uint8_t v___y_4190_; 
v_varMap_4184_ = lean_ctor_get(v_a_4016_, 3);
v___x_4185_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_4184_, v_fvarId_4023_);
v_isDefiniteRef_4186_ = lean_ctor_get_uint8(v___x_4185_, sizeof(void*)*2 + 1);
v_persistent_4187_ = lean_ctor_get_uint8(v___x_4185_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_4185_);
v___x_4188_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_4186_ == 0)
{
uint8_t v___x_4192_; 
v___x_4192_ = 1;
v___y_4190_ = v___x_4192_;
goto v___jp_4189_;
}
else
{
v___y_4190_ = v___x_4183_;
goto v___jp_4189_;
}
v___jp_4189_:
{
lean_object* v___x_4191_; 
lean_inc(v_fvarId_4023_);
v___x_4191_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_4191_, 0, v_fvarId_4023_);
lean_ctor_set(v___x_4191_, 1, v___x_4188_);
lean_ctor_set(v___x_4191_, 2, v_a_4180_);
lean_ctor_set_uint8(v___x_4191_, sizeof(void*)*3, v___y_4190_);
lean_ctor_set_uint8(v___x_4191_, sizeof(void*)*3 + 1, v_persistent_4187_);
v_k_4064_ = v___x_4191_;
v___y_4065_ = v_a_4016_;
v___y_4066_ = v_a_4017_;
v___y_4067_ = v_a_4018_;
v___y_4068_ = v_a_4019_;
v___y_4069_ = v_a_4020_;
v___y_4070_ = v_a_4021_;
goto v___jp_4063_;
}
}
else
{
v_k_4064_ = v_a_4180_;
v___y_4065_ = v_a_4016_;
v___y_4066_ = v_a_4017_;
v___y_4067_ = v_a_4018_;
v___y_4068_ = v_a_4019_;
v___y_4069_ = v_a_4020_;
v___y_4070_ = v_a_4021_;
goto v___jp_4063_;
}
}
case 7:
{
lean_object* v_a_4193_; lean_object* v_var_4194_; lean_object* v___x_4195_; 
v_a_4193_ = lean_ctor_get(v___x_4099_, 0);
lean_inc(v_a_4193_);
lean_dec_ref(v___x_4099_);
v_var_4194_ = lean_ctor_get(v_value_4024_, 1);
lean_inc(v_var_4194_);
v___x_4195_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_var_4194_, v_a_4193_, v_a_4016_, v_a_4017_);
if (lean_ptr_tag(v_code_4013_) == 0)
{
lean_object* v_a_4196_; lean_object* v_decl_4197_; lean_object* v_k_4198_; size_t v___x_4199_; size_t v___x_4200_; uint8_t v___x_4201_; 
v_a_4196_ = lean_ctor_get(v___x_4195_, 0);
lean_inc(v_a_4196_);
lean_dec_ref(v___x_4195_);
v_decl_4197_ = lean_ctor_get(v_code_4013_, 0);
v_k_4198_ = lean_ctor_get(v_code_4013_, 1);
v___x_4199_ = lean_ptr_addr(v_k_4198_);
v___x_4200_ = lean_ptr_addr(v_a_4196_);
v___x_4201_ = lean_usize_dec_eq(v___x_4199_, v___x_4200_);
if (v___x_4201_ == 0)
{
lean_object* v___x_4203_; uint8_t v_isShared_4204_; uint8_t v_isSharedCheck_4208_; 
v_isSharedCheck_4208_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4208_ == 0)
{
lean_object* v_unused_4209_; lean_object* v_unused_4210_; 
v_unused_4209_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4209_);
v_unused_4210_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4210_);
v___x_4203_ = v_code_4013_;
v_isShared_4204_ = v_isSharedCheck_4208_;
goto v_resetjp_4202_;
}
else
{
lean_dec(v_code_4013_);
v___x_4203_ = lean_box(0);
v_isShared_4204_ = v_isSharedCheck_4208_;
goto v_resetjp_4202_;
}
v_resetjp_4202_:
{
lean_object* v___x_4206_; 
if (v_isShared_4204_ == 0)
{
lean_ctor_set(v___x_4203_, 1, v_a_4196_);
lean_ctor_set(v___x_4203_, 0, v_decl_4014_);
v___x_4206_ = v___x_4203_;
goto v_reusejp_4205_;
}
else
{
lean_object* v_reuseFailAlloc_4207_; 
v_reuseFailAlloc_4207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4207_, 0, v_decl_4014_);
lean_ctor_set(v_reuseFailAlloc_4207_, 1, v_a_4196_);
v___x_4206_ = v_reuseFailAlloc_4207_;
goto v_reusejp_4205_;
}
v_reusejp_4205_:
{
v_k_4026_ = v___x_4206_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
}
}
else
{
size_t v___x_4211_; size_t v___x_4212_; uint8_t v___x_4213_; 
v___x_4211_ = lean_ptr_addr(v_decl_4197_);
v___x_4212_ = lean_ptr_addr(v_decl_4014_);
v___x_4213_ = lean_usize_dec_eq(v___x_4211_, v___x_4212_);
if (v___x_4213_ == 0)
{
lean_object* v___x_4215_; uint8_t v_isShared_4216_; uint8_t v_isSharedCheck_4220_; 
v_isSharedCheck_4220_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4220_ == 0)
{
lean_object* v_unused_4221_; lean_object* v_unused_4222_; 
v_unused_4221_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4221_);
v_unused_4222_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4222_);
v___x_4215_ = v_code_4013_;
v_isShared_4216_ = v_isSharedCheck_4220_;
goto v_resetjp_4214_;
}
else
{
lean_dec(v_code_4013_);
v___x_4215_ = lean_box(0);
v_isShared_4216_ = v_isSharedCheck_4220_;
goto v_resetjp_4214_;
}
v_resetjp_4214_:
{
lean_object* v___x_4218_; 
if (v_isShared_4216_ == 0)
{
lean_ctor_set(v___x_4215_, 1, v_a_4196_);
lean_ctor_set(v___x_4215_, 0, v_decl_4014_);
v___x_4218_ = v___x_4215_;
goto v_reusejp_4217_;
}
else
{
lean_object* v_reuseFailAlloc_4219_; 
v_reuseFailAlloc_4219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4219_, 0, v_decl_4014_);
lean_ctor_set(v_reuseFailAlloc_4219_, 1, v_a_4196_);
v___x_4218_ = v_reuseFailAlloc_4219_;
goto v_reusejp_4217_;
}
v_reusejp_4217_:
{
v_k_4026_ = v___x_4218_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
}
}
else
{
lean_dec(v_a_4196_);
lean_dec_ref(v_decl_4014_);
v_k_4026_ = v_code_4013_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
}
}
else
{
lean_object* v___x_4223_; lean_object* v___x_4224_; 
lean_dec_ref(v___x_4195_);
lean_dec_ref(v_decl_4014_);
lean_dec_ref(v_code_4013_);
v___x_4223_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4224_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4223_);
v_k_4026_ = v___x_4224_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
}
case 8:
{
lean_object* v_a_4225_; lean_object* v_var_4226_; lean_object* v___x_4227_; 
v_a_4225_ = lean_ctor_get(v___x_4099_, 0);
lean_inc(v_a_4225_);
lean_dec_ref(v___x_4099_);
v_var_4226_ = lean_ctor_get(v_value_4024_, 2);
lean_inc(v_var_4226_);
v___x_4227_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_var_4226_, v_a_4225_, v_a_4016_, v_a_4017_);
if (lean_ptr_tag(v_code_4013_) == 0)
{
lean_object* v_a_4228_; lean_object* v_decl_4229_; lean_object* v_k_4230_; size_t v___x_4231_; size_t v___x_4232_; uint8_t v___x_4233_; 
v_a_4228_ = lean_ctor_get(v___x_4227_, 0);
lean_inc(v_a_4228_);
lean_dec_ref(v___x_4227_);
v_decl_4229_ = lean_ctor_get(v_code_4013_, 0);
v_k_4230_ = lean_ctor_get(v_code_4013_, 1);
v___x_4231_ = lean_ptr_addr(v_k_4230_);
v___x_4232_ = lean_ptr_addr(v_a_4228_);
v___x_4233_ = lean_usize_dec_eq(v___x_4231_, v___x_4232_);
if (v___x_4233_ == 0)
{
lean_object* v___x_4235_; uint8_t v_isShared_4236_; uint8_t v_isSharedCheck_4240_; 
v_isSharedCheck_4240_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4240_ == 0)
{
lean_object* v_unused_4241_; lean_object* v_unused_4242_; 
v_unused_4241_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4241_);
v_unused_4242_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4242_);
v___x_4235_ = v_code_4013_;
v_isShared_4236_ = v_isSharedCheck_4240_;
goto v_resetjp_4234_;
}
else
{
lean_dec(v_code_4013_);
v___x_4235_ = lean_box(0);
v_isShared_4236_ = v_isSharedCheck_4240_;
goto v_resetjp_4234_;
}
v_resetjp_4234_:
{
lean_object* v___x_4238_; 
if (v_isShared_4236_ == 0)
{
lean_ctor_set(v___x_4235_, 1, v_a_4228_);
lean_ctor_set(v___x_4235_, 0, v_decl_4014_);
v___x_4238_ = v___x_4235_;
goto v_reusejp_4237_;
}
else
{
lean_object* v_reuseFailAlloc_4239_; 
v_reuseFailAlloc_4239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4239_, 0, v_decl_4014_);
lean_ctor_set(v_reuseFailAlloc_4239_, 1, v_a_4228_);
v___x_4238_ = v_reuseFailAlloc_4239_;
goto v_reusejp_4237_;
}
v_reusejp_4237_:
{
v_k_4026_ = v___x_4238_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
}
}
else
{
size_t v___x_4243_; size_t v___x_4244_; uint8_t v___x_4245_; 
v___x_4243_ = lean_ptr_addr(v_decl_4229_);
v___x_4244_ = lean_ptr_addr(v_decl_4014_);
v___x_4245_ = lean_usize_dec_eq(v___x_4243_, v___x_4244_);
if (v___x_4245_ == 0)
{
lean_object* v___x_4247_; uint8_t v_isShared_4248_; uint8_t v_isSharedCheck_4252_; 
v_isSharedCheck_4252_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4252_ == 0)
{
lean_object* v_unused_4253_; lean_object* v_unused_4254_; 
v_unused_4253_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4253_);
v_unused_4254_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4254_);
v___x_4247_ = v_code_4013_;
v_isShared_4248_ = v_isSharedCheck_4252_;
goto v_resetjp_4246_;
}
else
{
lean_dec(v_code_4013_);
v___x_4247_ = lean_box(0);
v_isShared_4248_ = v_isSharedCheck_4252_;
goto v_resetjp_4246_;
}
v_resetjp_4246_:
{
lean_object* v___x_4250_; 
if (v_isShared_4248_ == 0)
{
lean_ctor_set(v___x_4247_, 1, v_a_4228_);
lean_ctor_set(v___x_4247_, 0, v_decl_4014_);
v___x_4250_ = v___x_4247_;
goto v_reusejp_4249_;
}
else
{
lean_object* v_reuseFailAlloc_4251_; 
v_reuseFailAlloc_4251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4251_, 0, v_decl_4014_);
lean_ctor_set(v_reuseFailAlloc_4251_, 1, v_a_4228_);
v___x_4250_ = v_reuseFailAlloc_4251_;
goto v_reusejp_4249_;
}
v_reusejp_4249_:
{
v_k_4026_ = v___x_4250_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
}
}
else
{
lean_dec(v_a_4228_);
lean_dec_ref(v_decl_4014_);
v_k_4026_ = v_code_4013_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
}
}
else
{
lean_object* v___x_4255_; lean_object* v___x_4256_; 
lean_dec_ref(v___x_4227_);
lean_dec_ref(v_decl_4014_);
lean_dec_ref(v_code_4013_);
v___x_4255_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4256_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4255_);
v_k_4026_ = v___x_4256_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
}
case 9:
{
lean_object* v_a_4257_; lean_object* v_fn_4258_; lean_object* v_args_4259_; lean_object* v___y_4261_; lean_object* v___y_4262_; lean_object* v___y_4263_; lean_object* v___y_4264_; lean_object* v___y_4265_; lean_object* v___y_4266_; lean_object* v___y_4267_; lean_object* v___y_4268_; lean_object* v___x_4271_; 
v_a_4257_ = lean_ctor_get(v___x_4099_, 0);
lean_inc(v_a_4257_);
lean_dec_ref(v___x_4099_);
v_fn_4258_ = lean_ctor_get(v_value_4024_, 0);
v_args_4259_ = lean_ctor_get(v_value_4024_, 1);
lean_inc(v_fn_4258_);
v___x_4271_ = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_4258_, v_a_4021_);
if (lean_ptr_tag(v___x_4271_) == 0)
{
lean_object* v_a_4272_; uint8_t v___x_4273_; lean_object* v___y_4275_; lean_object* v___y_4276_; lean_object* v_value_4277_; lean_object* v___y_4278_; lean_object* v___y_4279_; lean_object* v___y_4280_; lean_object* v___y_4281_; lean_object* v___y_4282_; lean_object* v___y_4283_; lean_object* v___y_4323_; lean_object* v___y_4324_; uint8_t v___y_4325_; lean_object* v___y_4326_; lean_object* v___y_4334_; lean_object* v___y_4335_; uint8_t v___y_4336_; uint8_t v___y_4337_; lean_object* v___y_4338_; lean_object* v___y_4346_; 
v_a_4272_ = lean_ctor_get(v___x_4271_, 0);
lean_inc(v_a_4272_);
lean_dec_ref_known(v___x_4271_, 1);
v___x_4273_ = 1;
if (!lean_is_scalar(v_a_4272_))
{
lean_object* v_val_4373_; 
v_val_4373_ = lean_ctor_get(v_a_4272_, 0);
lean_inc(v_val_4373_);
lean_dec_ref_known(v_a_4272_, 1);
v___y_4346_ = v_val_4373_;
goto v___jp_4345_;
}
else
{
lean_object* v___x_4371_; lean_object* v___x_4372_; 
v___x_4371_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11);
v___x_4372_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1(v___x_4371_);
v___y_4346_ = v___x_4372_;
goto v___jp_4345_;
}
v___jp_4274_:
{
lean_object* v___x_4284_; 
v___x_4284_ = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_4273_, v_decl_4014_, v_value_4277_, v___y_4281_);
if (lean_ptr_tag(v___x_4284_) == 0)
{
if (lean_ptr_tag(v_code_4013_) == 0)
{
lean_object* v_a_4285_; lean_object* v_decl_4286_; lean_object* v_k_4287_; size_t v___x_4288_; size_t v___x_4289_; uint8_t v___x_4290_; 
v_a_4285_ = lean_ctor_get(v___x_4284_, 0);
lean_inc(v_a_4285_);
lean_dec_ref_known(v___x_4284_, 1);
v_decl_4286_ = lean_ctor_get(v_code_4013_, 0);
v_k_4287_ = lean_ctor_get(v_code_4013_, 1);
v___x_4288_ = lean_ptr_addr(v_k_4287_);
v___x_4289_ = lean_ptr_addr(v___y_4276_);
v___x_4290_ = lean_usize_dec_eq(v___x_4288_, v___x_4289_);
if (v___x_4290_ == 0)
{
lean_object* v___x_4292_; uint8_t v_isShared_4293_; uint8_t v_isSharedCheck_4297_; 
v_isSharedCheck_4297_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4297_ == 0)
{
lean_object* v_unused_4298_; lean_object* v_unused_4299_; 
v_unused_4298_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4298_);
v_unused_4299_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4299_);
v___x_4292_ = v_code_4013_;
v_isShared_4293_ = v_isSharedCheck_4297_;
goto v_resetjp_4291_;
}
else
{
lean_dec(v_code_4013_);
v___x_4292_ = lean_box(0);
v_isShared_4293_ = v_isSharedCheck_4297_;
goto v_resetjp_4291_;
}
v_resetjp_4291_:
{
lean_object* v___x_4295_; 
if (v_isShared_4293_ == 0)
{
lean_ctor_set(v___x_4292_, 1, v___y_4276_);
lean_ctor_set(v___x_4292_, 0, v_a_4285_);
v___x_4295_ = v___x_4292_;
goto v_reusejp_4294_;
}
else
{
lean_object* v_reuseFailAlloc_4296_; 
v_reuseFailAlloc_4296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4296_, 0, v_a_4285_);
lean_ctor_set(v_reuseFailAlloc_4296_, 1, v___y_4276_);
v___x_4295_ = v_reuseFailAlloc_4296_;
goto v_reusejp_4294_;
}
v_reusejp_4294_:
{
v___y_4261_ = v___y_4282_;
v___y_4262_ = v___y_4278_;
v___y_4263_ = v___y_4279_;
v___y_4264_ = v___y_4275_;
v___y_4265_ = v___y_4280_;
v___y_4266_ = v___y_4281_;
v___y_4267_ = v___y_4283_;
v___y_4268_ = v___x_4295_;
goto v___jp_4260_;
}
}
}
else
{
size_t v___x_4300_; size_t v___x_4301_; uint8_t v___x_4302_; 
v___x_4300_ = lean_ptr_addr(v_decl_4286_);
v___x_4301_ = lean_ptr_addr(v_a_4285_);
v___x_4302_ = lean_usize_dec_eq(v___x_4300_, v___x_4301_);
if (v___x_4302_ == 0)
{
lean_object* v___x_4304_; uint8_t v_isShared_4305_; uint8_t v_isSharedCheck_4309_; 
v_isSharedCheck_4309_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4309_ == 0)
{
lean_object* v_unused_4310_; lean_object* v_unused_4311_; 
v_unused_4310_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4310_);
v_unused_4311_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4311_);
v___x_4304_ = v_code_4013_;
v_isShared_4305_ = v_isSharedCheck_4309_;
goto v_resetjp_4303_;
}
else
{
lean_dec(v_code_4013_);
v___x_4304_ = lean_box(0);
v_isShared_4305_ = v_isSharedCheck_4309_;
goto v_resetjp_4303_;
}
v_resetjp_4303_:
{
lean_object* v___x_4307_; 
if (v_isShared_4305_ == 0)
{
lean_ctor_set(v___x_4304_, 1, v___y_4276_);
lean_ctor_set(v___x_4304_, 0, v_a_4285_);
v___x_4307_ = v___x_4304_;
goto v_reusejp_4306_;
}
else
{
lean_object* v_reuseFailAlloc_4308_; 
v_reuseFailAlloc_4308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4308_, 0, v_a_4285_);
lean_ctor_set(v_reuseFailAlloc_4308_, 1, v___y_4276_);
v___x_4307_ = v_reuseFailAlloc_4308_;
goto v_reusejp_4306_;
}
v_reusejp_4306_:
{
v___y_4261_ = v___y_4282_;
v___y_4262_ = v___y_4278_;
v___y_4263_ = v___y_4279_;
v___y_4264_ = v___y_4275_;
v___y_4265_ = v___y_4280_;
v___y_4266_ = v___y_4281_;
v___y_4267_ = v___y_4283_;
v___y_4268_ = v___x_4307_;
goto v___jp_4260_;
}
}
}
else
{
lean_dec(v_a_4285_);
lean_dec_ref(v___y_4276_);
v___y_4261_ = v___y_4282_;
v___y_4262_ = v___y_4278_;
v___y_4263_ = v___y_4279_;
v___y_4264_ = v___y_4275_;
v___y_4265_ = v___y_4280_;
v___y_4266_ = v___y_4281_;
v___y_4267_ = v___y_4283_;
v___y_4268_ = v_code_4013_;
goto v___jp_4260_;
}
}
}
else
{
lean_object* v___x_4312_; lean_object* v___x_4313_; 
lean_dec_ref_known(v___x_4284_, 1);
lean_dec_ref(v___y_4276_);
lean_dec_ref(v_code_4013_);
v___x_4312_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4313_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4312_);
v___y_4261_ = v___y_4282_;
v___y_4262_ = v___y_4278_;
v___y_4263_ = v___y_4279_;
v___y_4264_ = v___y_4275_;
v___y_4265_ = v___y_4280_;
v___y_4266_ = v___y_4281_;
v___y_4267_ = v___y_4283_;
v___y_4268_ = v___x_4313_;
goto v___jp_4260_;
}
}
else
{
lean_object* v_a_4314_; lean_object* v___x_4316_; uint8_t v_isShared_4317_; uint8_t v_isSharedCheck_4321_; 
lean_dec_ref(v___y_4276_);
lean_dec_ref(v___y_4275_);
lean_dec_ref_known(v_value_4024_, 2);
lean_dec(v_fvarId_4023_);
lean_dec_ref(v_code_4013_);
v_a_4314_ = lean_ctor_get(v___x_4284_, 0);
v_isSharedCheck_4321_ = !lean_is_exclusive(v___x_4284_);
if (v_isSharedCheck_4321_ == 0)
{
v___x_4316_ = v___x_4284_;
v_isShared_4317_ = v_isSharedCheck_4321_;
goto v_resetjp_4315_;
}
else
{
lean_inc(v_a_4314_);
lean_dec(v___x_4284_);
v___x_4316_ = lean_box(0);
v_isShared_4317_ = v_isSharedCheck_4321_;
goto v_resetjp_4315_;
}
v_resetjp_4315_:
{
lean_object* v___x_4319_; 
if (v_isShared_4317_ == 0)
{
v___x_4319_ = v___x_4316_;
goto v_reusejp_4318_;
}
else
{
lean_object* v_reuseFailAlloc_4320_; 
v_reuseFailAlloc_4320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4320_, 0, v_a_4314_);
v___x_4319_ = v_reuseFailAlloc_4320_;
goto v_reusejp_4318_;
}
v_reusejp_4318_:
{
return v___x_4319_;
}
}
}
}
v___jp_4322_:
{
lean_object* v___x_4327_; lean_object* v___x_4328_; uint8_t v___x_4329_; 
v___x_4327_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__3));
lean_inc_ref(v___y_4323_);
v___x_4328_ = l_Lean_Name_mkStr2(v___y_4323_, v___x_4327_);
v___x_4329_ = lean_name_eq(v_fn_4258_, v___x_4328_);
lean_dec(v___x_4328_);
if (v___x_4329_ == 0)
{
lean_inc_ref(v_value_4024_);
v___y_4275_ = v___y_4324_;
v___y_4276_ = v___y_4326_;
v_value_4277_ = v_value_4024_;
v___y_4278_ = v_a_4016_;
v___y_4279_ = v_a_4017_;
v___y_4280_ = v_a_4018_;
v___y_4281_ = v_a_4019_;
v___y_4282_ = v_a_4020_;
v___y_4283_ = v_a_4021_;
goto v___jp_4274_;
}
else
{
if (v___y_4325_ == 0)
{
lean_inc_ref(v_value_4024_);
v___y_4275_ = v___y_4324_;
v___y_4276_ = v___y_4326_;
v_value_4277_ = v_value_4024_;
v___y_4278_ = v_a_4016_;
v___y_4279_ = v_a_4017_;
v___y_4280_ = v_a_4018_;
v___y_4281_ = v_a_4019_;
v___y_4282_ = v_a_4020_;
v___y_4283_ = v_a_4021_;
goto v___jp_4274_;
}
else
{
lean_object* v___x_4330_; lean_object* v___x_4331_; lean_object* v___x_4332_; 
v___x_4330_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__3));
lean_inc_ref(v___y_4323_);
v___x_4331_ = l_Lean_Name_mkStr2(v___y_4323_, v___x_4330_);
lean_inc_ref(v_args_4259_);
v___x_4332_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_4332_, 0, v___x_4331_);
lean_ctor_set(v___x_4332_, 1, v_args_4259_);
v___y_4275_ = v___y_4324_;
v___y_4276_ = v___y_4326_;
v_value_4277_ = v___x_4332_;
v___y_4278_ = v_a_4016_;
v___y_4279_ = v_a_4017_;
v___y_4280_ = v_a_4018_;
v___y_4281_ = v_a_4019_;
v___y_4282_ = v_a_4020_;
v___y_4283_ = v_a_4021_;
goto v___jp_4274_;
}
}
}
v___jp_4333_:
{
lean_object* v___x_4339_; lean_object* v___x_4340_; uint8_t v___x_4341_; 
v___x_4339_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__2));
lean_inc_ref(v___y_4334_);
v___x_4340_ = l_Lean_Name_mkStr2(v___y_4334_, v___x_4339_);
v___x_4341_ = lean_name_eq(v_fn_4258_, v___x_4340_);
lean_dec(v___x_4340_);
if (v___x_4341_ == 0)
{
v___y_4323_ = v___y_4334_;
v___y_4324_ = v___y_4335_;
v___y_4325_ = v___y_4337_;
v___y_4326_ = v___y_4338_;
goto v___jp_4322_;
}
else
{
if (v___y_4336_ == 0)
{
v___y_4323_ = v___y_4334_;
v___y_4324_ = v___y_4335_;
v___y_4325_ = v___y_4337_;
v___y_4326_ = v___y_4338_;
goto v___jp_4322_;
}
else
{
lean_object* v___x_4342_; lean_object* v___x_4343_; lean_object* v___x_4344_; 
v___x_4342_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__4));
lean_inc_ref(v___y_4334_);
v___x_4343_ = l_Lean_Name_mkStr2(v___y_4334_, v___x_4342_);
lean_inc_ref(v_args_4259_);
v___x_4344_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_4344_, 0, v___x_4343_);
lean_ctor_set(v___x_4344_, 1, v_args_4259_);
v___y_4275_ = v___y_4335_;
v___y_4276_ = v___y_4338_;
v_value_4277_ = v___x_4344_;
v___y_4278_ = v_a_4016_;
v___y_4279_ = v_a_4017_;
v___y_4280_ = v_a_4018_;
v___y_4281_ = v_a_4019_;
v___y_4282_ = v_a_4020_;
v___y_4283_ = v_a_4021_;
goto v___jp_4274_;
}
}
}
v___jp_4345_:
{
lean_object* v_params_4347_; lean_object* v___x_4348_; 
v_params_4347_ = lean_ctor_get(v___y_4346_, 3);
lean_inc_ref_n(v_params_4347_, 2);
lean_dec_ref(v___y_4346_);
v___x_4348_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(v_args_4259_, v_params_4347_, v_a_4257_, v_a_4016_, v_a_4017_, v_a_4018_, v_a_4019_, v_a_4020_, v_a_4021_);
if (lean_ptr_tag(v___x_4348_) == 0)
{
lean_object* v_a_4349_; lean_object* v___x_4350_; lean_object* v_borrows_4351_; uint8_t v___x_4352_; lean_object* v___x_4353_; lean_object* v_borrows_4354_; uint8_t v___x_4355_; lean_object* v___x_4356_; lean_object* v_borrows_4357_; lean_object* v___x_4359_; uint8_t v_isShared_4360_; uint8_t v_isSharedCheck_4369_; 
v_a_4349_ = lean_ctor_get(v___x_4348_, 0);
lean_inc(v_a_4349_);
lean_dec_ref_known(v___x_4348_, 1);
v___x_4350_ = lean_st_ref_get(v_a_4017_);
v_borrows_4351_ = lean_ctor_get(v___x_4350_, 1);
lean_inc_ref(v_borrows_4351_);
lean_dec(v___x_4350_);
v___x_4352_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4351_, v_fvarId_4023_);
lean_dec_ref(v_borrows_4351_);
v___x_4353_ = lean_st_ref_get(v_a_4017_);
v_borrows_4354_ = lean_ctor_get(v___x_4353_, 1);
lean_inc_ref(v_borrows_4354_);
lean_dec(v___x_4353_);
v___x_4355_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4354_, v_fvarId_4023_);
lean_dec_ref(v_borrows_4354_);
v___x_4356_ = lean_st_ref_get(v_a_4017_);
v_borrows_4357_ = lean_ctor_get(v___x_4356_, 1);
v_isSharedCheck_4369_ = !lean_is_exclusive(v___x_4356_);
if (v_isSharedCheck_4369_ == 0)
{
lean_object* v_unused_4370_; 
v_unused_4370_ = lean_ctor_get(v___x_4356_, 0);
lean_dec(v_unused_4370_);
v___x_4359_ = v___x_4356_;
v_isShared_4360_ = v_isSharedCheck_4369_;
goto v_resetjp_4358_;
}
else
{
lean_inc(v_borrows_4357_);
lean_dec(v___x_4356_);
v___x_4359_ = lean_box(0);
v_isShared_4360_ = v_isSharedCheck_4369_;
goto v_resetjp_4358_;
}
v_resetjp_4358_:
{
uint8_t v___x_4361_; lean_object* v___x_4362_; lean_object* v___x_4363_; uint8_t v___x_4364_; 
v___x_4361_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4357_, v_fvarId_4023_);
lean_dec_ref(v_borrows_4357_);
v___x_4362_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__0));
v___x_4363_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__5));
v___x_4364_ = lean_name_eq(v_fn_4258_, v___x_4363_);
if (v___x_4364_ == 0)
{
lean_del_object(v___x_4359_);
v___y_4334_ = v___x_4362_;
v___y_4335_ = v_params_4347_;
v___y_4336_ = v___x_4355_;
v___y_4337_ = v___x_4361_;
v___y_4338_ = v_a_4349_;
goto v___jp_4333_;
}
else
{
if (v___x_4352_ == 0)
{
lean_del_object(v___x_4359_);
v___y_4334_ = v___x_4362_;
v___y_4335_ = v_params_4347_;
v___y_4336_ = v___x_4355_;
v___y_4337_ = v___x_4361_;
v___y_4338_ = v_a_4349_;
goto v___jp_4333_;
}
else
{
lean_object* v___x_4365_; lean_object* v___x_4367_; 
v___x_4365_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__7));
lean_inc_ref(v_args_4259_);
if (v_isShared_4360_ == 0)
{
lean_ctor_set_tag(v___x_4359_, 9);
lean_ctor_set(v___x_4359_, 1, v_args_4259_);
lean_ctor_set(v___x_4359_, 0, v___x_4365_);
v___x_4367_ = v___x_4359_;
goto v_reusejp_4366_;
}
else
{
lean_object* v_reuseFailAlloc_4368_; 
v_reuseFailAlloc_4368_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4368_, 0, v___x_4365_);
lean_ctor_set(v_reuseFailAlloc_4368_, 1, v_args_4259_);
v___x_4367_ = v_reuseFailAlloc_4368_;
goto v_reusejp_4366_;
}
v_reusejp_4366_:
{
v___y_4275_ = v_params_4347_;
v___y_4276_ = v_a_4349_;
v_value_4277_ = v___x_4367_;
v___y_4278_ = v_a_4016_;
v___y_4279_ = v_a_4017_;
v___y_4280_ = v_a_4018_;
v___y_4281_ = v_a_4019_;
v___y_4282_ = v_a_4020_;
v___y_4283_ = v_a_4021_;
goto v___jp_4274_;
}
}
}
}
}
else
{
lean_dec_ref(v_params_4347_);
lean_dec_ref_known(v_value_4024_, 2);
lean_dec(v_fvarId_4023_);
lean_dec_ref(v_decl_4014_);
lean_dec_ref(v_code_4013_);
return v___x_4348_;
}
}
}
else
{
lean_object* v_a_4374_; lean_object* v___x_4376_; uint8_t v_isShared_4377_; uint8_t v_isSharedCheck_4381_; 
lean_dec_ref_known(v_value_4024_, 2);
lean_dec(v_a_4257_);
lean_dec(v_fvarId_4023_);
lean_dec_ref(v_decl_4014_);
lean_dec_ref(v_code_4013_);
v_a_4374_ = lean_ctor_get(v___x_4271_, 0);
v_isSharedCheck_4381_ = !lean_is_exclusive(v___x_4271_);
if (v_isSharedCheck_4381_ == 0)
{
v___x_4376_ = v___x_4271_;
v_isShared_4377_ = v_isSharedCheck_4381_;
goto v_resetjp_4375_;
}
else
{
lean_inc(v_a_4374_);
lean_dec(v___x_4271_);
v___x_4376_ = lean_box(0);
v_isShared_4377_ = v_isSharedCheck_4381_;
goto v_resetjp_4375_;
}
v_resetjp_4375_:
{
lean_object* v___x_4379_; 
if (v_isShared_4377_ == 0)
{
v___x_4379_ = v___x_4376_;
goto v_reusejp_4378_;
}
else
{
lean_object* v_reuseFailAlloc_4380_; 
v_reuseFailAlloc_4380_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4380_, 0, v_a_4374_);
v___x_4379_ = v_reuseFailAlloc_4380_;
goto v_reusejp_4378_;
}
v_reusejp_4378_:
{
return v___x_4379_;
}
}
}
v___jp_4260_:
{
lean_object* v___x_4269_; 
v___x_4269_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_4259_, v___y_4264_, v___y_4268_, v___y_4262_, v___y_4263_, v___y_4265_, v___y_4266_, v___y_4261_, v___y_4267_);
if (lean_ptr_tag(v___x_4269_) == 0)
{
lean_object* v_a_4270_; 
v_a_4270_ = lean_ctor_get(v___x_4269_, 0);
lean_inc(v_a_4270_);
lean_dec_ref_known(v___x_4269_, 1);
v_k_4026_ = v_a_4270_;
v___y_4027_ = v___y_4262_;
v___y_4028_ = v___y_4263_;
v___y_4029_ = v___y_4265_;
v___y_4030_ = v___y_4266_;
v___y_4031_ = v___y_4261_;
v___y_4032_ = v___y_4267_;
goto v___jp_4025_;
}
else
{
lean_dec_ref_known(v_value_4024_, 2);
lean_dec(v_fvarId_4023_);
return v___x_4269_;
}
}
}
case 10:
{
lean_object* v_a_4382_; lean_object* v_args_4383_; lean_object* v___y_4385_; 
v_a_4382_ = lean_ctor_get(v___x_4099_, 0);
lean_inc(v_a_4382_);
lean_dec_ref(v___x_4099_);
v_args_4383_ = lean_ctor_get(v_value_4024_, 1);
if (lean_ptr_tag(v_code_4013_) == 0)
{
lean_object* v_decl_4388_; lean_object* v_k_4389_; size_t v___x_4390_; size_t v___x_4391_; uint8_t v___x_4392_; 
v_decl_4388_ = lean_ctor_get(v_code_4013_, 0);
v_k_4389_ = lean_ctor_get(v_code_4013_, 1);
v___x_4390_ = lean_ptr_addr(v_k_4389_);
v___x_4391_ = lean_ptr_addr(v_a_4382_);
v___x_4392_ = lean_usize_dec_eq(v___x_4390_, v___x_4391_);
if (v___x_4392_ == 0)
{
lean_object* v___x_4394_; uint8_t v_isShared_4395_; uint8_t v_isSharedCheck_4399_; 
v_isSharedCheck_4399_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4399_ == 0)
{
lean_object* v_unused_4400_; lean_object* v_unused_4401_; 
v_unused_4400_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4400_);
v_unused_4401_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4401_);
v___x_4394_ = v_code_4013_;
v_isShared_4395_ = v_isSharedCheck_4399_;
goto v_resetjp_4393_;
}
else
{
lean_dec(v_code_4013_);
v___x_4394_ = lean_box(0);
v_isShared_4395_ = v_isSharedCheck_4399_;
goto v_resetjp_4393_;
}
v_resetjp_4393_:
{
lean_object* v___x_4397_; 
if (v_isShared_4395_ == 0)
{
lean_ctor_set(v___x_4394_, 1, v_a_4382_);
lean_ctor_set(v___x_4394_, 0, v_decl_4014_);
v___x_4397_ = v___x_4394_;
goto v_reusejp_4396_;
}
else
{
lean_object* v_reuseFailAlloc_4398_; 
v_reuseFailAlloc_4398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4398_, 0, v_decl_4014_);
lean_ctor_set(v_reuseFailAlloc_4398_, 1, v_a_4382_);
v___x_4397_ = v_reuseFailAlloc_4398_;
goto v_reusejp_4396_;
}
v_reusejp_4396_:
{
v___y_4385_ = v___x_4397_;
goto v___jp_4384_;
}
}
}
else
{
size_t v___x_4402_; size_t v___x_4403_; uint8_t v___x_4404_; 
v___x_4402_ = lean_ptr_addr(v_decl_4388_);
v___x_4403_ = lean_ptr_addr(v_decl_4014_);
v___x_4404_ = lean_usize_dec_eq(v___x_4402_, v___x_4403_);
if (v___x_4404_ == 0)
{
lean_object* v___x_4406_; uint8_t v_isShared_4407_; uint8_t v_isSharedCheck_4411_; 
v_isSharedCheck_4411_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4411_ == 0)
{
lean_object* v_unused_4412_; lean_object* v_unused_4413_; 
v_unused_4412_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4412_);
v_unused_4413_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4413_);
v___x_4406_ = v_code_4013_;
v_isShared_4407_ = v_isSharedCheck_4411_;
goto v_resetjp_4405_;
}
else
{
lean_dec(v_code_4013_);
v___x_4406_ = lean_box(0);
v_isShared_4407_ = v_isSharedCheck_4411_;
goto v_resetjp_4405_;
}
v_resetjp_4405_:
{
lean_object* v___x_4409_; 
if (v_isShared_4407_ == 0)
{
lean_ctor_set(v___x_4406_, 1, v_a_4382_);
lean_ctor_set(v___x_4406_, 0, v_decl_4014_);
v___x_4409_ = v___x_4406_;
goto v_reusejp_4408_;
}
else
{
lean_object* v_reuseFailAlloc_4410_; 
v_reuseFailAlloc_4410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4410_, 0, v_decl_4014_);
lean_ctor_set(v_reuseFailAlloc_4410_, 1, v_a_4382_);
v___x_4409_ = v_reuseFailAlloc_4410_;
goto v_reusejp_4408_;
}
v_reusejp_4408_:
{
v___y_4385_ = v___x_4409_;
goto v___jp_4384_;
}
}
}
else
{
lean_dec(v_a_4382_);
lean_dec_ref(v_decl_4014_);
v___y_4385_ = v_code_4013_;
goto v___jp_4384_;
}
}
}
else
{
lean_object* v___x_4414_; lean_object* v___x_4415_; 
lean_dec(v_a_4382_);
lean_dec_ref(v_decl_4014_);
lean_dec_ref(v_code_4013_);
v___x_4414_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4415_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4414_);
v___y_4385_ = v___x_4415_;
goto v___jp_4384_;
}
v___jp_4384_:
{
lean_object* v___x_4386_; 
v___x_4386_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_4383_, v___y_4385_, v_a_4016_, v_a_4017_, v_a_4018_, v_a_4019_, v_a_4020_, v_a_4021_);
if (lean_ptr_tag(v___x_4386_) == 0)
{
lean_object* v_a_4387_; 
v_a_4387_ = lean_ctor_get(v___x_4386_, 0);
lean_inc(v_a_4387_);
lean_dec_ref_known(v___x_4386_, 1);
v_k_4026_ = v_a_4387_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
else
{
lean_dec_ref_known(v_value_4024_, 2);
lean_dec(v_fvarId_4023_);
return v___x_4386_;
}
}
}
case 12:
{
lean_object* v_a_4416_; lean_object* v_args_4417_; lean_object* v___y_4419_; 
v_a_4416_ = lean_ctor_get(v___x_4099_, 0);
lean_inc(v_a_4416_);
lean_dec_ref(v___x_4099_);
v_args_4417_ = lean_ctor_get(v_value_4024_, 2);
if (lean_ptr_tag(v_code_4013_) == 0)
{
lean_object* v_decl_4422_; lean_object* v_k_4423_; size_t v___x_4424_; size_t v___x_4425_; uint8_t v___x_4426_; 
v_decl_4422_ = lean_ctor_get(v_code_4013_, 0);
v_k_4423_ = lean_ctor_get(v_code_4013_, 1);
v___x_4424_ = lean_ptr_addr(v_k_4423_);
v___x_4425_ = lean_ptr_addr(v_a_4416_);
v___x_4426_ = lean_usize_dec_eq(v___x_4424_, v___x_4425_);
if (v___x_4426_ == 0)
{
lean_object* v___x_4428_; uint8_t v_isShared_4429_; uint8_t v_isSharedCheck_4433_; 
v_isSharedCheck_4433_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4433_ == 0)
{
lean_object* v_unused_4434_; lean_object* v_unused_4435_; 
v_unused_4434_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4434_);
v_unused_4435_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4435_);
v___x_4428_ = v_code_4013_;
v_isShared_4429_ = v_isSharedCheck_4433_;
goto v_resetjp_4427_;
}
else
{
lean_dec(v_code_4013_);
v___x_4428_ = lean_box(0);
v_isShared_4429_ = v_isSharedCheck_4433_;
goto v_resetjp_4427_;
}
v_resetjp_4427_:
{
lean_object* v___x_4431_; 
if (v_isShared_4429_ == 0)
{
lean_ctor_set(v___x_4428_, 1, v_a_4416_);
lean_ctor_set(v___x_4428_, 0, v_decl_4014_);
v___x_4431_ = v___x_4428_;
goto v_reusejp_4430_;
}
else
{
lean_object* v_reuseFailAlloc_4432_; 
v_reuseFailAlloc_4432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4432_, 0, v_decl_4014_);
lean_ctor_set(v_reuseFailAlloc_4432_, 1, v_a_4416_);
v___x_4431_ = v_reuseFailAlloc_4432_;
goto v_reusejp_4430_;
}
v_reusejp_4430_:
{
v___y_4419_ = v___x_4431_;
goto v___jp_4418_;
}
}
}
else
{
size_t v___x_4436_; size_t v___x_4437_; uint8_t v___x_4438_; 
v___x_4436_ = lean_ptr_addr(v_decl_4422_);
v___x_4437_ = lean_ptr_addr(v_decl_4014_);
v___x_4438_ = lean_usize_dec_eq(v___x_4436_, v___x_4437_);
if (v___x_4438_ == 0)
{
lean_object* v___x_4440_; uint8_t v_isShared_4441_; uint8_t v_isSharedCheck_4445_; 
v_isSharedCheck_4445_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4445_ == 0)
{
lean_object* v_unused_4446_; lean_object* v_unused_4447_; 
v_unused_4446_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4446_);
v_unused_4447_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4447_);
v___x_4440_ = v_code_4013_;
v_isShared_4441_ = v_isSharedCheck_4445_;
goto v_resetjp_4439_;
}
else
{
lean_dec(v_code_4013_);
v___x_4440_ = lean_box(0);
v_isShared_4441_ = v_isSharedCheck_4445_;
goto v_resetjp_4439_;
}
v_resetjp_4439_:
{
lean_object* v___x_4443_; 
if (v_isShared_4441_ == 0)
{
lean_ctor_set(v___x_4440_, 1, v_a_4416_);
lean_ctor_set(v___x_4440_, 0, v_decl_4014_);
v___x_4443_ = v___x_4440_;
goto v_reusejp_4442_;
}
else
{
lean_object* v_reuseFailAlloc_4444_; 
v_reuseFailAlloc_4444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4444_, 0, v_decl_4014_);
lean_ctor_set(v_reuseFailAlloc_4444_, 1, v_a_4416_);
v___x_4443_ = v_reuseFailAlloc_4444_;
goto v_reusejp_4442_;
}
v_reusejp_4442_:
{
v___y_4419_ = v___x_4443_;
goto v___jp_4418_;
}
}
}
else
{
lean_dec(v_a_4416_);
lean_dec_ref(v_decl_4014_);
v___y_4419_ = v_code_4013_;
goto v___jp_4418_;
}
}
}
else
{
lean_object* v___x_4448_; lean_object* v___x_4449_; 
lean_dec(v_a_4416_);
lean_dec_ref(v_decl_4014_);
lean_dec_ref(v_code_4013_);
v___x_4448_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4449_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4448_);
v___y_4419_ = v___x_4449_;
goto v___jp_4418_;
}
v___jp_4418_:
{
lean_object* v___x_4420_; 
v___x_4420_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_4417_, v___y_4419_, v_a_4016_, v_a_4017_, v_a_4018_, v_a_4019_, v_a_4020_, v_a_4021_);
if (lean_ptr_tag(v___x_4420_) == 0)
{
lean_object* v_a_4421_; 
v_a_4421_ = lean_ctor_get(v___x_4420_, 0);
lean_inc(v_a_4421_);
lean_dec_ref_known(v___x_4420_, 1);
v_k_4026_ = v_a_4421_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
else
{
lean_dec_ref_known(v_value_4024_, 3);
lean_dec(v_fvarId_4023_);
return v___x_4420_;
}
}
}
case 14:
{
lean_object* v_a_4450_; lean_object* v_fvarId_4451_; lean_object* v___x_4452_; 
v_a_4450_ = lean_ctor_get(v___x_4099_, 0);
lean_inc(v_a_4450_);
lean_dec_ref(v___x_4099_);
v_fvarId_4451_ = lean_ctor_get(v_value_4024_, 0);
lean_inc(v_fvarId_4451_);
v___x_4452_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_4451_, v_a_4450_, v_a_4016_, v_a_4017_);
if (lean_ptr_tag(v_code_4013_) == 0)
{
lean_object* v_a_4453_; lean_object* v_decl_4454_; lean_object* v_k_4455_; size_t v___x_4456_; size_t v___x_4457_; uint8_t v___x_4458_; 
v_a_4453_ = lean_ctor_get(v___x_4452_, 0);
lean_inc(v_a_4453_);
lean_dec_ref(v___x_4452_);
v_decl_4454_ = lean_ctor_get(v_code_4013_, 0);
v_k_4455_ = lean_ctor_get(v_code_4013_, 1);
v___x_4456_ = lean_ptr_addr(v_k_4455_);
v___x_4457_ = lean_ptr_addr(v_a_4453_);
v___x_4458_ = lean_usize_dec_eq(v___x_4456_, v___x_4457_);
if (v___x_4458_ == 0)
{
lean_object* v___x_4460_; uint8_t v_isShared_4461_; uint8_t v_isSharedCheck_4465_; 
v_isSharedCheck_4465_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4465_ == 0)
{
lean_object* v_unused_4466_; lean_object* v_unused_4467_; 
v_unused_4466_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4466_);
v_unused_4467_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4467_);
v___x_4460_ = v_code_4013_;
v_isShared_4461_ = v_isSharedCheck_4465_;
goto v_resetjp_4459_;
}
else
{
lean_dec(v_code_4013_);
v___x_4460_ = lean_box(0);
v_isShared_4461_ = v_isSharedCheck_4465_;
goto v_resetjp_4459_;
}
v_resetjp_4459_:
{
lean_object* v___x_4463_; 
if (v_isShared_4461_ == 0)
{
lean_ctor_set(v___x_4460_, 1, v_a_4453_);
lean_ctor_set(v___x_4460_, 0, v_decl_4014_);
v___x_4463_ = v___x_4460_;
goto v_reusejp_4462_;
}
else
{
lean_object* v_reuseFailAlloc_4464_; 
v_reuseFailAlloc_4464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4464_, 0, v_decl_4014_);
lean_ctor_set(v_reuseFailAlloc_4464_, 1, v_a_4453_);
v___x_4463_ = v_reuseFailAlloc_4464_;
goto v_reusejp_4462_;
}
v_reusejp_4462_:
{
v_k_4026_ = v___x_4463_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
}
}
else
{
size_t v___x_4468_; size_t v___x_4469_; uint8_t v___x_4470_; 
v___x_4468_ = lean_ptr_addr(v_decl_4454_);
v___x_4469_ = lean_ptr_addr(v_decl_4014_);
v___x_4470_ = lean_usize_dec_eq(v___x_4468_, v___x_4469_);
if (v___x_4470_ == 0)
{
lean_object* v___x_4472_; uint8_t v_isShared_4473_; uint8_t v_isSharedCheck_4477_; 
v_isSharedCheck_4477_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4477_ == 0)
{
lean_object* v_unused_4478_; lean_object* v_unused_4479_; 
v_unused_4478_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4478_);
v_unused_4479_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4479_);
v___x_4472_ = v_code_4013_;
v_isShared_4473_ = v_isSharedCheck_4477_;
goto v_resetjp_4471_;
}
else
{
lean_dec(v_code_4013_);
v___x_4472_ = lean_box(0);
v_isShared_4473_ = v_isSharedCheck_4477_;
goto v_resetjp_4471_;
}
v_resetjp_4471_:
{
lean_object* v___x_4475_; 
if (v_isShared_4473_ == 0)
{
lean_ctor_set(v___x_4472_, 1, v_a_4453_);
lean_ctor_set(v___x_4472_, 0, v_decl_4014_);
v___x_4475_ = v___x_4472_;
goto v_reusejp_4474_;
}
else
{
lean_object* v_reuseFailAlloc_4476_; 
v_reuseFailAlloc_4476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4476_, 0, v_decl_4014_);
lean_ctor_set(v_reuseFailAlloc_4476_, 1, v_a_4453_);
v___x_4475_ = v_reuseFailAlloc_4476_;
goto v_reusejp_4474_;
}
v_reusejp_4474_:
{
v_k_4026_ = v___x_4475_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
}
}
else
{
lean_dec(v_a_4453_);
lean_dec_ref(v_decl_4014_);
v_k_4026_ = v_code_4013_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
}
}
else
{
lean_object* v___x_4480_; lean_object* v___x_4481_; 
lean_dec_ref(v___x_4452_);
lean_dec_ref(v_decl_4014_);
lean_dec_ref(v_code_4013_);
v___x_4480_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4481_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4480_);
v_k_4026_ = v___x_4481_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
}
case 15:
{
lean_object* v___x_4482_; lean_object* v___x_4483_; 
lean_dec_ref(v___x_4099_);
lean_dec_ref(v_decl_4014_);
lean_dec_ref(v_code_4013_);
v___x_4482_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13);
v___x_4483_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(v___x_4482_, v_a_4016_, v_a_4017_, v_a_4018_, v_a_4019_, v_a_4020_, v_a_4021_);
if (lean_ptr_tag(v___x_4483_) == 0)
{
lean_object* v_a_4484_; 
v_a_4484_ = lean_ctor_get(v___x_4483_, 0);
lean_inc(v_a_4484_);
lean_dec_ref_known(v___x_4483_, 1);
v_k_4026_ = v_a_4484_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
else
{
lean_dec_ref_known(v_value_4024_, 1);
lean_dec(v_fvarId_4023_);
return v___x_4483_;
}
}
default: 
{
if (lean_ptr_tag(v_code_4013_) == 0)
{
lean_object* v_a_4485_; lean_object* v_decl_4486_; lean_object* v_k_4487_; size_t v___x_4488_; size_t v___x_4489_; uint8_t v___x_4490_; 
v_a_4485_ = lean_ctor_get(v___x_4099_, 0);
lean_inc(v_a_4485_);
lean_dec_ref(v___x_4099_);
v_decl_4486_ = lean_ctor_get(v_code_4013_, 0);
v_k_4487_ = lean_ctor_get(v_code_4013_, 1);
v___x_4488_ = lean_ptr_addr(v_k_4487_);
v___x_4489_ = lean_ptr_addr(v_a_4485_);
v___x_4490_ = lean_usize_dec_eq(v___x_4488_, v___x_4489_);
if (v___x_4490_ == 0)
{
lean_object* v___x_4492_; uint8_t v_isShared_4493_; uint8_t v_isSharedCheck_4497_; 
v_isSharedCheck_4497_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4497_ == 0)
{
lean_object* v_unused_4498_; lean_object* v_unused_4499_; 
v_unused_4498_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4498_);
v_unused_4499_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4499_);
v___x_4492_ = v_code_4013_;
v_isShared_4493_ = v_isSharedCheck_4497_;
goto v_resetjp_4491_;
}
else
{
lean_dec(v_code_4013_);
v___x_4492_ = lean_box(0);
v_isShared_4493_ = v_isSharedCheck_4497_;
goto v_resetjp_4491_;
}
v_resetjp_4491_:
{
lean_object* v___x_4495_; 
if (v_isShared_4493_ == 0)
{
lean_ctor_set(v___x_4492_, 1, v_a_4485_);
lean_ctor_set(v___x_4492_, 0, v_decl_4014_);
v___x_4495_ = v___x_4492_;
goto v_reusejp_4494_;
}
else
{
lean_object* v_reuseFailAlloc_4496_; 
v_reuseFailAlloc_4496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4496_, 0, v_decl_4014_);
lean_ctor_set(v_reuseFailAlloc_4496_, 1, v_a_4485_);
v___x_4495_ = v_reuseFailAlloc_4496_;
goto v_reusejp_4494_;
}
v_reusejp_4494_:
{
v_k_4026_ = v___x_4495_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
}
}
else
{
size_t v___x_4500_; size_t v___x_4501_; uint8_t v___x_4502_; 
v___x_4500_ = lean_ptr_addr(v_decl_4486_);
v___x_4501_ = lean_ptr_addr(v_decl_4014_);
v___x_4502_ = lean_usize_dec_eq(v___x_4500_, v___x_4501_);
if (v___x_4502_ == 0)
{
lean_object* v___x_4504_; uint8_t v_isShared_4505_; uint8_t v_isSharedCheck_4509_; 
v_isSharedCheck_4509_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4509_ == 0)
{
lean_object* v_unused_4510_; lean_object* v_unused_4511_; 
v_unused_4510_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4510_);
v_unused_4511_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4511_);
v___x_4504_ = v_code_4013_;
v_isShared_4505_ = v_isSharedCheck_4509_;
goto v_resetjp_4503_;
}
else
{
lean_dec(v_code_4013_);
v___x_4504_ = lean_box(0);
v_isShared_4505_ = v_isSharedCheck_4509_;
goto v_resetjp_4503_;
}
v_resetjp_4503_:
{
lean_object* v___x_4507_; 
if (v_isShared_4505_ == 0)
{
lean_ctor_set(v___x_4504_, 1, v_a_4485_);
lean_ctor_set(v___x_4504_, 0, v_decl_4014_);
v___x_4507_ = v___x_4504_;
goto v_reusejp_4506_;
}
else
{
lean_object* v_reuseFailAlloc_4508_; 
v_reuseFailAlloc_4508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4508_, 0, v_decl_4014_);
lean_ctor_set(v_reuseFailAlloc_4508_, 1, v_a_4485_);
v___x_4507_ = v_reuseFailAlloc_4508_;
goto v_reusejp_4506_;
}
v_reusejp_4506_:
{
v_k_4026_ = v___x_4507_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
}
}
else
{
lean_dec(v_a_4485_);
lean_dec_ref(v_decl_4014_);
v_k_4026_ = v_code_4013_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
}
}
else
{
lean_object* v___x_4512_; lean_object* v___x_4513_; 
lean_dec_ref(v___x_4099_);
lean_dec_ref(v_decl_4014_);
lean_dec_ref(v_code_4013_);
v___x_4512_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4513_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4512_);
v_k_4026_ = v___x_4513_;
v___y_4027_ = v_a_4016_;
v___y_4028_ = v_a_4017_;
v___y_4029_ = v_a_4018_;
v___y_4030_ = v_a_4019_;
v___y_4031_ = v_a_4020_;
v___y_4032_ = v_a_4021_;
goto v___jp_4025_;
}
}
}
v___jp_4025_:
{
lean_object* v___x_4033_; 
v___x_4033_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue(v_value_4024_, v___y_4027_, v___y_4028_, v___y_4029_, v___y_4030_, v___y_4031_, v___y_4032_);
if (lean_ptr_tag(v___x_4033_) == 0)
{
lean_object* v___x_4035_; uint8_t v_isShared_4036_; uint8_t v_isSharedCheck_4053_; 
v_isSharedCheck_4053_ = !lean_is_exclusive(v___x_4033_);
if (v_isSharedCheck_4053_ == 0)
{
lean_object* v_unused_4054_; 
v_unused_4054_ = lean_ctor_get(v___x_4033_, 0);
lean_dec(v_unused_4054_);
v___x_4035_ = v___x_4033_;
v_isShared_4036_ = v_isSharedCheck_4053_;
goto v_resetjp_4034_;
}
else
{
lean_dec(v___x_4033_);
v___x_4035_ = lean_box(0);
v_isShared_4036_ = v_isSharedCheck_4053_;
goto v_resetjp_4034_;
}
v_resetjp_4034_:
{
lean_object* v___x_4037_; lean_object* v_vars_4038_; lean_object* v_borrows_4039_; lean_object* v___x_4041_; uint8_t v_isShared_4042_; uint8_t v_isSharedCheck_4052_; 
v___x_4037_ = lean_st_ref_take(v___y_4028_);
v_vars_4038_ = lean_ctor_get(v___x_4037_, 0);
v_borrows_4039_ = lean_ctor_get(v___x_4037_, 1);
v_isSharedCheck_4052_ = !lean_is_exclusive(v___x_4037_);
if (v_isSharedCheck_4052_ == 0)
{
v___x_4041_ = v___x_4037_;
v_isShared_4042_ = v_isSharedCheck_4052_;
goto v_resetjp_4040_;
}
else
{
lean_inc(v_borrows_4039_);
lean_inc(v_vars_4038_);
lean_dec(v___x_4037_);
v___x_4041_ = lean_box(0);
v_isShared_4042_ = v_isSharedCheck_4052_;
goto v_resetjp_4040_;
}
v_resetjp_4040_:
{
lean_object* v_vars_4043_; lean_object* v_borrows_4044_; lean_object* v___x_4046_; 
v_vars_4043_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_vars_4038_, v_fvarId_4023_);
v_borrows_4044_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_borrows_4039_, v_fvarId_4023_);
lean_dec(v_fvarId_4023_);
if (v_isShared_4042_ == 0)
{
lean_ctor_set(v___x_4041_, 1, v_borrows_4044_);
lean_ctor_set(v___x_4041_, 0, v_vars_4043_);
v___x_4046_ = v___x_4041_;
goto v_reusejp_4045_;
}
else
{
lean_object* v_reuseFailAlloc_4051_; 
v_reuseFailAlloc_4051_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4051_, 0, v_vars_4043_);
lean_ctor_set(v_reuseFailAlloc_4051_, 1, v_borrows_4044_);
v___x_4046_ = v_reuseFailAlloc_4051_;
goto v_reusejp_4045_;
}
v_reusejp_4045_:
{
lean_object* v___x_4047_; lean_object* v___x_4049_; 
v___x_4047_ = lean_st_ref_put(v___y_4028_, v___x_4046_);
if (v_isShared_4036_ == 0)
{
lean_ctor_set(v___x_4035_, 0, v_k_4026_);
v___x_4049_ = v___x_4035_;
goto v_reusejp_4048_;
}
else
{
lean_object* v_reuseFailAlloc_4050_; 
v_reuseFailAlloc_4050_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4050_, 0, v_k_4026_);
v___x_4049_ = v_reuseFailAlloc_4050_;
goto v_reusejp_4048_;
}
v_reusejp_4048_:
{
return v___x_4049_;
}
}
}
}
}
else
{
lean_object* v_a_4055_; lean_object* v___x_4057_; uint8_t v_isShared_4058_; uint8_t v_isSharedCheck_4062_; 
lean_dec_ref(v_k_4026_);
lean_dec(v_fvarId_4023_);
v_a_4055_ = lean_ctor_get(v___x_4033_, 0);
v_isSharedCheck_4062_ = !lean_is_exclusive(v___x_4033_);
if (v_isSharedCheck_4062_ == 0)
{
v___x_4057_ = v___x_4033_;
v_isShared_4058_ = v_isSharedCheck_4062_;
goto v_resetjp_4056_;
}
else
{
lean_inc(v_a_4055_);
lean_dec(v___x_4033_);
v___x_4057_ = lean_box(0);
v_isShared_4058_ = v_isSharedCheck_4062_;
goto v_resetjp_4056_;
}
v_resetjp_4056_:
{
lean_object* v___x_4060_; 
if (v_isShared_4058_ == 0)
{
v___x_4060_ = v___x_4057_;
goto v_reusejp_4059_;
}
else
{
lean_object* v_reuseFailAlloc_4061_; 
v_reuseFailAlloc_4061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4061_, 0, v_a_4055_);
v___x_4060_ = v_reuseFailAlloc_4061_;
goto v_reusejp_4059_;
}
v_reusejp_4059_:
{
return v___x_4060_;
}
}
}
}
v___jp_4063_:
{
if (lean_ptr_tag(v_code_4013_) == 0)
{
lean_object* v_decl_4071_; lean_object* v_k_4072_; size_t v___x_4073_; size_t v___x_4074_; uint8_t v___x_4075_; 
v_decl_4071_ = lean_ctor_get(v_code_4013_, 0);
v_k_4072_ = lean_ctor_get(v_code_4013_, 1);
v___x_4073_ = lean_ptr_addr(v_k_4072_);
v___x_4074_ = lean_ptr_addr(v_k_4064_);
v___x_4075_ = lean_usize_dec_eq(v___x_4073_, v___x_4074_);
if (v___x_4075_ == 0)
{
lean_object* v___x_4077_; uint8_t v_isShared_4078_; uint8_t v_isSharedCheck_4082_; 
v_isSharedCheck_4082_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4082_ == 0)
{
lean_object* v_unused_4083_; lean_object* v_unused_4084_; 
v_unused_4083_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4083_);
v_unused_4084_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4084_);
v___x_4077_ = v_code_4013_;
v_isShared_4078_ = v_isSharedCheck_4082_;
goto v_resetjp_4076_;
}
else
{
lean_dec(v_code_4013_);
v___x_4077_ = lean_box(0);
v_isShared_4078_ = v_isSharedCheck_4082_;
goto v_resetjp_4076_;
}
v_resetjp_4076_:
{
lean_object* v___x_4080_; 
if (v_isShared_4078_ == 0)
{
lean_ctor_set(v___x_4077_, 1, v_k_4064_);
lean_ctor_set(v___x_4077_, 0, v_decl_4014_);
v___x_4080_ = v___x_4077_;
goto v_reusejp_4079_;
}
else
{
lean_object* v_reuseFailAlloc_4081_; 
v_reuseFailAlloc_4081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4081_, 0, v_decl_4014_);
lean_ctor_set(v_reuseFailAlloc_4081_, 1, v_k_4064_);
v___x_4080_ = v_reuseFailAlloc_4081_;
goto v_reusejp_4079_;
}
v_reusejp_4079_:
{
v_k_4026_ = v___x_4080_;
v___y_4027_ = v___y_4065_;
v___y_4028_ = v___y_4066_;
v___y_4029_ = v___y_4067_;
v___y_4030_ = v___y_4068_;
v___y_4031_ = v___y_4069_;
v___y_4032_ = v___y_4070_;
goto v___jp_4025_;
}
}
}
else
{
size_t v___x_4085_; size_t v___x_4086_; uint8_t v___x_4087_; 
v___x_4085_ = lean_ptr_addr(v_decl_4071_);
v___x_4086_ = lean_ptr_addr(v_decl_4014_);
v___x_4087_ = lean_usize_dec_eq(v___x_4085_, v___x_4086_);
if (v___x_4087_ == 0)
{
lean_object* v___x_4089_; uint8_t v_isShared_4090_; uint8_t v_isSharedCheck_4094_; 
v_isSharedCheck_4094_ = !lean_is_exclusive(v_code_4013_);
if (v_isSharedCheck_4094_ == 0)
{
lean_object* v_unused_4095_; lean_object* v_unused_4096_; 
v_unused_4095_ = lean_ctor_get(v_code_4013_, 1);
lean_dec(v_unused_4095_);
v_unused_4096_ = lean_ctor_get(v_code_4013_, 0);
lean_dec(v_unused_4096_);
v___x_4089_ = v_code_4013_;
v_isShared_4090_ = v_isSharedCheck_4094_;
goto v_resetjp_4088_;
}
else
{
lean_dec(v_code_4013_);
v___x_4089_ = lean_box(0);
v_isShared_4090_ = v_isSharedCheck_4094_;
goto v_resetjp_4088_;
}
v_resetjp_4088_:
{
lean_object* v___x_4092_; 
if (v_isShared_4090_ == 0)
{
lean_ctor_set(v___x_4089_, 1, v_k_4064_);
lean_ctor_set(v___x_4089_, 0, v_decl_4014_);
v___x_4092_ = v___x_4089_;
goto v_reusejp_4091_;
}
else
{
lean_object* v_reuseFailAlloc_4093_; 
v_reuseFailAlloc_4093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4093_, 0, v_decl_4014_);
lean_ctor_set(v_reuseFailAlloc_4093_, 1, v_k_4064_);
v___x_4092_ = v_reuseFailAlloc_4093_;
goto v_reusejp_4091_;
}
v_reusejp_4091_:
{
v_k_4026_ = v___x_4092_;
v___y_4027_ = v___y_4065_;
v___y_4028_ = v___y_4066_;
v___y_4029_ = v___y_4067_;
v___y_4030_ = v___y_4068_;
v___y_4031_ = v___y_4069_;
v___y_4032_ = v___y_4070_;
goto v___jp_4025_;
}
}
}
else
{
lean_dec_ref(v_k_4064_);
lean_dec_ref(v_decl_4014_);
v_k_4026_ = v_code_4013_;
v___y_4027_ = v___y_4065_;
v___y_4028_ = v___y_4066_;
v___y_4029_ = v___y_4067_;
v___y_4030_ = v___y_4068_;
v___y_4031_ = v___y_4069_;
v___y_4032_ = v___y_4070_;
goto v___jp_4025_;
}
}
}
else
{
lean_object* v___x_4097_; lean_object* v___x_4098_; 
lean_dec_ref(v_k_4064_);
lean_dec_ref(v_decl_4014_);
lean_dec_ref(v_code_4013_);
v___x_4097_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4098_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4097_);
v_k_4026_ = v___x_4098_;
v___y_4027_ = v___y_4065_;
v___y_4028_ = v___y_4066_;
v___y_4029_ = v___y_4067_;
v___y_4030_ = v___y_4068_;
v___y_4031_ = v___y_4069_;
v___y_4032_ = v___y_4070_;
goto v___jp_4025_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___boxed(lean_object* v_code_4514_, lean_object* v_decl_4515_, lean_object* v_k_4516_, lean_object* v_a_4517_, lean_object* v_a_4518_, lean_object* v_a_4519_, lean_object* v_a_4520_, lean_object* v_a_4521_, lean_object* v_a_4522_, lean_object* v_a_4523_){
_start:
{
lean_object* v_res_4524_; 
v_res_4524_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(v_code_4514_, v_decl_4515_, v_k_4516_, v_a_4517_, v_a_4518_, v_a_4519_, v_a_4520_, v_a_4521_, v_a_4522_);
lean_dec(v_a_4522_);
lean_dec_ref(v_a_4521_);
lean_dec(v_a_4520_);
lean_dec_ref(v_a_4519_);
lean_dec(v_a_4518_);
lean_dec_ref(v_a_4517_);
return v_res_4524_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0(void){
_start:
{
lean_object* v___x_4525_; 
v___x_4525_ = l_Lean_Compiler_LCNF_instInhabitedFunDecl_default__1___redArg();
return v___x_4525_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5(lean_object* v_msg_4526_){
_start:
{
lean_object* v___x_4527_; lean_object* v___x_4528_; 
v___x_4527_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0);
v___x_4528_ = lean_panic_fn_borrowed(v___x_4527_, v_msg_4526_);
return v___x_4528_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(lean_object* v_a_4529_, lean_object* v_b_4530_, lean_object* v_x_4531_){
_start:
{
if (!lean_is_scalar(v_x_4531_))
{
lean_object* v_key_4532_; lean_object* v_value_4533_; lean_object* v_tail_4534_; lean_object* v___x_4536_; uint8_t v_isShared_4537_; uint8_t v_isSharedCheck_4546_; 
v_key_4532_ = lean_ctor_get(v_x_4531_, 0);
v_value_4533_ = lean_ctor_get(v_x_4531_, 1);
v_tail_4534_ = lean_ctor_get(v_x_4531_, 2);
v_isSharedCheck_4546_ = !lean_is_exclusive(v_x_4531_);
if (v_isSharedCheck_4546_ == 0)
{
v___x_4536_ = v_x_4531_;
v_isShared_4537_ = v_isSharedCheck_4546_;
goto v_resetjp_4535_;
}
else
{
lean_inc(v_tail_4534_);
lean_inc(v_value_4533_);
lean_inc(v_key_4532_);
lean_dec(v_x_4531_);
v___x_4536_ = lean_box(0);
v_isShared_4537_ = v_isSharedCheck_4546_;
goto v_resetjp_4535_;
}
v_resetjp_4535_:
{
uint8_t v___x_4538_; 
v___x_4538_ = l_Lean_instBEqFVarId_beq(v_key_4532_, v_a_4529_);
if (v___x_4538_ == 0)
{
lean_object* v___x_4539_; lean_object* v___x_4541_; 
v___x_4539_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(v_a_4529_, v_b_4530_, v_tail_4534_);
if (v_isShared_4537_ == 0)
{
lean_ctor_set(v___x_4536_, 2, v___x_4539_);
v___x_4541_ = v___x_4536_;
goto v_reusejp_4540_;
}
else
{
lean_object* v_reuseFailAlloc_4542_; 
v_reuseFailAlloc_4542_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4542_, 0, v_key_4532_);
lean_ctor_set(v_reuseFailAlloc_4542_, 1, v_value_4533_);
lean_ctor_set(v_reuseFailAlloc_4542_, 2, v___x_4539_);
v___x_4541_ = v_reuseFailAlloc_4542_;
goto v_reusejp_4540_;
}
v_reusejp_4540_:
{
return v___x_4541_;
}
}
else
{
lean_object* v___x_4544_; 
lean_dec(v_value_4533_);
lean_dec(v_key_4532_);
if (v_isShared_4537_ == 0)
{
lean_ctor_set(v___x_4536_, 1, v_b_4530_);
lean_ctor_set(v___x_4536_, 0, v_a_4529_);
v___x_4544_ = v___x_4536_;
goto v_reusejp_4543_;
}
else
{
lean_object* v_reuseFailAlloc_4545_; 
v_reuseFailAlloc_4545_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4545_, 0, v_a_4529_);
lean_ctor_set(v_reuseFailAlloc_4545_, 1, v_b_4530_);
lean_ctor_set(v_reuseFailAlloc_4545_, 2, v_tail_4534_);
v___x_4544_ = v_reuseFailAlloc_4545_;
goto v_reusejp_4543_;
}
v_reusejp_4543_:
{
return v___x_4544_;
}
}
}
}
else
{
lean_dec(v_b_4530_);
lean_dec(v_a_4529_);
return v_x_4531_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(lean_object* v_m_4547_, lean_object* v_a_4548_, lean_object* v_b_4549_){
_start:
{
lean_object* v_size_4550_; lean_object* v_buckets_4551_; lean_object* v___x_4553_; uint8_t v_isShared_4554_; uint8_t v_isSharedCheck_4594_; 
v_size_4550_ = lean_ctor_get(v_m_4547_, 0);
v_buckets_4551_ = lean_ctor_get(v_m_4547_, 1);
v_isSharedCheck_4594_ = !lean_is_exclusive(v_m_4547_);
if (v_isSharedCheck_4594_ == 0)
{
v___x_4553_ = v_m_4547_;
v_isShared_4554_ = v_isSharedCheck_4594_;
goto v_resetjp_4552_;
}
else
{
lean_inc(v_buckets_4551_);
lean_inc(v_size_4550_);
lean_dec(v_m_4547_);
v___x_4553_ = lean_box(0);
v_isShared_4554_ = v_isSharedCheck_4594_;
goto v_resetjp_4552_;
}
v_resetjp_4552_:
{
lean_object* v___x_4555_; uint64_t v___x_4556_; uint64_t v___x_4557_; uint64_t v___x_4558_; uint64_t v_fold_4559_; uint64_t v___x_4560_; uint64_t v___x_4561_; uint64_t v___x_4562_; size_t v___x_4563_; size_t v___x_4564_; size_t v___x_4565_; size_t v___x_4566_; size_t v___x_4567_; lean_object* v_bkt_4568_; uint8_t v___x_4569_; 
v___x_4555_ = lean_array_get_size(v_buckets_4551_);
v___x_4556_ = l_Lean_instHashableFVarId_hash(v_a_4548_);
v___x_4557_ = 32ULL;
v___x_4558_ = lean_uint64_shift_right(v___x_4556_, v___x_4557_);
v_fold_4559_ = lean_uint64_xor(v___x_4556_, v___x_4558_);
v___x_4560_ = 16ULL;
v___x_4561_ = lean_uint64_shift_right(v_fold_4559_, v___x_4560_);
v___x_4562_ = lean_uint64_xor(v_fold_4559_, v___x_4561_);
v___x_4563_ = lean_uint64_to_usize(v___x_4562_);
v___x_4564_ = lean_usize_of_nat(v___x_4555_);
v___x_4565_ = ((size_t)1ULL);
v___x_4566_ = lean_usize_sub(v___x_4564_, v___x_4565_);
v___x_4567_ = lean_usize_land(v___x_4563_, v___x_4566_);
v_bkt_4568_ = lean_array_uget_borrowed(v_buckets_4551_, v___x_4567_);
v___x_4569_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_4548_, v_bkt_4568_);
if (v___x_4569_ == 0)
{
lean_object* v___x_4570_; lean_object* v_size_x27_4571_; lean_object* v___x_4572_; lean_object* v_buckets_x27_4573_; lean_object* v___x_4574_; lean_object* v___x_4575_; lean_object* v___x_4576_; lean_object* v___x_4577_; lean_object* v___x_4578_; uint8_t v___x_4579_; 
v___x_4570_ = lean_unsigned_to_nat(1u);
v_size_x27_4571_ = lean_nat_add(v_size_4550_, v___x_4570_);
lean_dec(v_size_4550_);
lean_inc(v_bkt_4568_);
v___x_4572_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4572_, 0, v_a_4548_);
lean_ctor_set(v___x_4572_, 1, v_b_4549_);
lean_ctor_set(v___x_4572_, 2, v_bkt_4568_);
v_buckets_x27_4573_ = lean_array_uset(v_buckets_4551_, v___x_4567_, v___x_4572_);
v___x_4574_ = lean_unsigned_to_nat(4u);
v___x_4575_ = lean_nat_mul(v_size_x27_4571_, v___x_4574_);
v___x_4576_ = lean_unsigned_to_nat(3u);
v___x_4577_ = lean_nat_div(v___x_4575_, v___x_4576_);
lean_dec(v___x_4575_);
v___x_4578_ = lean_array_get_size(v_buckets_x27_4573_);
v___x_4579_ = lean_nat_dec_le(v___x_4577_, v___x_4578_);
lean_dec(v___x_4577_);
if (v___x_4579_ == 0)
{
lean_object* v_val_4580_; lean_object* v___x_4582_; 
v_val_4580_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1___redArg(v_buckets_x27_4573_);
if (v_isShared_4554_ == 0)
{
lean_ctor_set(v___x_4553_, 1, v_val_4580_);
lean_ctor_set(v___x_4553_, 0, v_size_x27_4571_);
v___x_4582_ = v___x_4553_;
goto v_reusejp_4581_;
}
else
{
lean_object* v_reuseFailAlloc_4583_; 
v_reuseFailAlloc_4583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4583_, 0, v_size_x27_4571_);
lean_ctor_set(v_reuseFailAlloc_4583_, 1, v_val_4580_);
v___x_4582_ = v_reuseFailAlloc_4583_;
goto v_reusejp_4581_;
}
v_reusejp_4581_:
{
return v___x_4582_;
}
}
else
{
lean_object* v___x_4585_; 
if (v_isShared_4554_ == 0)
{
lean_ctor_set(v___x_4553_, 1, v_buckets_x27_4573_);
lean_ctor_set(v___x_4553_, 0, v_size_x27_4571_);
v___x_4585_ = v___x_4553_;
goto v_reusejp_4584_;
}
else
{
lean_object* v_reuseFailAlloc_4586_; 
v_reuseFailAlloc_4586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4586_, 0, v_size_x27_4571_);
lean_ctor_set(v_reuseFailAlloc_4586_, 1, v_buckets_x27_4573_);
v___x_4585_ = v_reuseFailAlloc_4586_;
goto v_reusejp_4584_;
}
v_reusejp_4584_:
{
return v___x_4585_;
}
}
}
else
{
lean_object* v___x_4587_; lean_object* v_buckets_x27_4588_; lean_object* v___x_4589_; lean_object* v___x_4590_; lean_object* v___x_4592_; 
lean_inc(v_bkt_4568_);
v___x_4587_ = lean_box(0);
v_buckets_x27_4588_ = lean_array_uset(v_buckets_4551_, v___x_4567_, v___x_4587_);
v___x_4589_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(v_a_4548_, v_b_4549_, v_bkt_4568_);
v___x_4590_ = lean_array_uset(v_buckets_x27_4588_, v___x_4567_, v___x_4589_);
if (v_isShared_4554_ == 0)
{
lean_ctor_set(v___x_4553_, 1, v___x_4590_);
v___x_4592_ = v___x_4553_;
goto v_reusejp_4591_;
}
else
{
lean_object* v_reuseFailAlloc_4593_; 
v_reuseFailAlloc_4593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4593_, 0, v_size_4550_);
lean_ctor_set(v_reuseFailAlloc_4593_, 1, v___x_4590_);
v___x_4592_ = v_reuseFailAlloc_4593_;
goto v_reusejp_4591_;
}
v_reusejp_4591_:
{
return v___x_4592_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__2(lean_object* v_a_4595_, lean_object* v_a_4596_){
_start:
{
if (!lean_is_scalar(v_a_4595_))
{
lean_object* v_key_4598_; lean_object* v_value_4599_; lean_object* v_tail_4600_; lean_object* v_r_4601_; 
v_key_4598_ = lean_ctor_get(v_a_4595_, 0);
lean_inc(v_key_4598_);
v_value_4599_ = lean_ctor_get(v_a_4595_, 1);
lean_inc(v_value_4599_);
v_tail_4600_ = lean_ctor_get(v_a_4595_, 2);
lean_inc(v_tail_4600_);
lean_dec_ref_known(v_a_4595_, 3);
v_r_4601_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(v_a_4596_, v_key_4598_, v_value_4599_);
v_a_4595_ = v_tail_4600_;
v_a_4596_ = v_r_4601_;
goto _start;
}
else
{
lean_object* v___x_4597_; 
v___x_4597_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4597_, 0, v_a_4596_);
return v___x_4597_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(lean_object* v_as_4603_, size_t v_sz_4604_, size_t v_i_4605_, lean_object* v_b_4606_){
_start:
{
uint8_t v___x_4607_; 
v___x_4607_ = lean_usize_dec_lt(v_i_4605_, v_sz_4604_);
if (v___x_4607_ == 0)
{
return v_b_4606_;
}
else
{
lean_object* v_a_4608_; lean_object* v___x_4609_; 
v_a_4608_ = lean_array_uget_borrowed(v_as_4603_, v_i_4605_);
lean_inc(v_a_4608_);
v___x_4609_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__2(v_a_4608_, v_b_4606_);
if (lean_ptr_tag(v___x_4609_) == 0)
{
lean_object* v_a_4610_; 
v_a_4610_ = lean_ctor_get(v___x_4609_, 0);
lean_inc(v_a_4610_);
lean_dec_ref_known(v___x_4609_, 1);
return v_a_4610_;
}
else
{
lean_object* v_a_4611_; size_t v___x_4612_; size_t v___x_4613_; 
v_a_4611_ = lean_ctor_get(v___x_4609_, 0);
lean_inc(v_a_4611_);
lean_dec_ref_known(v___x_4609_, 1);
v___x_4612_ = ((size_t)1ULL);
v___x_4613_ = lean_usize_add(v_i_4605_, v___x_4612_);
v_i_4605_ = v___x_4613_;
v_b_4606_ = v_a_4611_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3___boxed(lean_object* v_as_4615_, lean_object* v_sz_4616_, lean_object* v_i_4617_, lean_object* v_b_4618_){
_start:
{
size_t v_sz_boxed_4619_; size_t v_i_boxed_4620_; lean_object* v_res_4621_; 
v_sz_boxed_4619_ = lean_unbox_usize(v_sz_4616_);
lean_dec(v_sz_4616_);
v_i_boxed_4620_ = lean_unbox_usize(v_i_4617_);
lean_dec(v_i_4617_);
v_res_4621_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(v_as_4615_, v_sz_boxed_4619_, v_i_boxed_4620_, v_b_4618_);
lean_dec_ref(v_as_4615_);
return v_res_4621_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(lean_object* v_m_4622_, lean_object* v_l_4623_){
_start:
{
lean_object* v_buckets_4624_; size_t v_sz_4625_; size_t v___x_4626_; lean_object* v___x_4627_; 
v_buckets_4624_ = lean_ctor_get(v_l_4623_, 1);
v_sz_4625_ = lean_array_size(v_buckets_4624_);
v___x_4626_ = ((size_t)0ULL);
v___x_4627_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(v_buckets_4624_, v_sz_4625_, v___x_4626_, v_m_4622_);
return v___x_4627_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1___boxed(lean_object* v_m_4628_, lean_object* v_l_4629_){
_start:
{
lean_object* v_res_4630_; 
v_res_4630_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(v_m_4628_, v_l_4629_);
lean_dec_ref(v_l_4629_);
return v_res_4630_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__0(lean_object* v_a_4631_, lean_object* v_a_4632_){
_start:
{
if (!lean_is_scalar(v_a_4631_))
{
lean_object* v_key_4634_; lean_object* v_value_4635_; lean_object* v_tail_4636_; lean_object* v_r_4637_; 
v_key_4634_ = lean_ctor_get(v_a_4631_, 0);
lean_inc(v_key_4634_);
v_value_4635_ = lean_ctor_get(v_a_4631_, 1);
lean_inc(v_value_4635_);
v_tail_4636_ = lean_ctor_get(v_a_4631_, 2);
lean_inc(v_tail_4636_);
lean_dec_ref_known(v_a_4631_, 3);
v_r_4637_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_a_4632_, v_key_4634_, v_value_4635_);
v_a_4631_ = v_tail_4636_;
v_a_4632_ = v_r_4637_;
goto _start;
}
else
{
lean_object* v___x_4633_; 
v___x_4633_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4633_, 0, v_a_4632_);
return v___x_4633_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(lean_object* v_as_4639_, size_t v_sz_4640_, size_t v_i_4641_, lean_object* v_b_4642_){
_start:
{
uint8_t v___x_4643_; 
v___x_4643_ = lean_usize_dec_lt(v_i_4641_, v_sz_4640_);
if (v___x_4643_ == 0)
{
return v_b_4642_;
}
else
{
lean_object* v_a_4644_; lean_object* v___x_4645_; 
v_a_4644_ = lean_array_uget_borrowed(v_as_4639_, v_i_4641_);
lean_inc(v_a_4644_);
v___x_4645_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__0(v_a_4644_, v_b_4642_);
if (lean_ptr_tag(v___x_4645_) == 0)
{
lean_object* v_a_4646_; 
v_a_4646_ = lean_ctor_get(v___x_4645_, 0);
lean_inc(v_a_4646_);
lean_dec_ref_known(v___x_4645_, 1);
return v_a_4646_;
}
else
{
lean_object* v_a_4647_; size_t v___x_4648_; size_t v___x_4649_; 
v_a_4647_ = lean_ctor_get(v___x_4645_, 0);
lean_inc(v_a_4647_);
lean_dec_ref_known(v___x_4645_, 1);
v___x_4648_ = ((size_t)1ULL);
v___x_4649_ = lean_usize_add(v_i_4641_, v___x_4648_);
v_i_4641_ = v___x_4649_;
v_b_4642_ = v_a_4647_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2___boxed(lean_object* v_as_4651_, lean_object* v_sz_4652_, lean_object* v_i_4653_, lean_object* v_b_4654_){
_start:
{
size_t v_sz_boxed_4655_; size_t v_i_boxed_4656_; lean_object* v_res_4657_; 
v_sz_boxed_4655_ = lean_unbox_usize(v_sz_4652_);
lean_dec(v_sz_4652_);
v_i_boxed_4656_ = lean_unbox_usize(v_i_4653_);
lean_dec(v_i_4653_);
v_res_4657_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(v_as_4651_, v_sz_boxed_4655_, v_i_boxed_4656_, v_b_4654_);
lean_dec_ref(v_as_4651_);
return v_res_4657_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(lean_object* v_as_4658_, size_t v_i_4659_, size_t v_stop_4660_, lean_object* v_b_4661_){
_start:
{
lean_object* v___y_4663_; lean_object* v___y_4664_; uint8_t v___x_4669_; 
v___x_4669_ = lean_usize_dec_eq(v_i_4659_, v_stop_4660_);
if (v___x_4669_ == 0)
{
lean_object* v___x_4670_; lean_object* v_snd_4671_; lean_object* v_vars_4672_; lean_object* v_borrows_4673_; lean_object* v_vars_4674_; lean_object* v_borrows_4675_; lean_object* v___y_4677_; lean_object* v_size_4690_; lean_object* v_buckets_4691_; lean_object* v_size_4692_; uint8_t v___x_4693_; 
v___x_4670_ = lean_array_uget_borrowed(v_as_4658_, v_i_4659_);
v_snd_4671_ = lean_ctor_get(v___x_4670_, 1);
v_vars_4672_ = lean_ctor_get(v_b_4661_, 0);
lean_inc_ref(v_vars_4672_);
v_borrows_4673_ = lean_ctor_get(v_b_4661_, 1);
lean_inc_ref(v_borrows_4673_);
lean_dec_ref(v_b_4661_);
v_vars_4674_ = lean_ctor_get(v_snd_4671_, 0);
v_borrows_4675_ = lean_ctor_get(v_snd_4671_, 1);
v_size_4690_ = lean_ctor_get(v_vars_4672_, 0);
v_buckets_4691_ = lean_ctor_get(v_vars_4672_, 1);
v_size_4692_ = lean_ctor_get(v_vars_4674_, 0);
v___x_4693_ = lean_nat_dec_le(v_size_4690_, v_size_4692_);
if (v___x_4693_ == 0)
{
lean_object* v___x_4694_; uint8_t v___x_4695_; 
v___x_4694_ = lean_unsigned_to_nat(0u);
v___x_4695_ = lean_nat_dec_eq(v_size_4692_, v___x_4694_);
if (v___x_4695_ == 0)
{
lean_object* v___x_4696_; 
v___x_4696_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(v_vars_4672_, v_vars_4674_);
v___y_4677_ = v___x_4696_;
goto v___jp_4676_;
}
else
{
v___y_4677_ = v_vars_4672_;
goto v___jp_4676_;
}
}
else
{
lean_object* v___x_4697_; uint8_t v___x_4698_; 
lean_inc_ref(v_buckets_4691_);
lean_inc(v_size_4690_);
lean_dec_ref(v_vars_4672_);
v___x_4697_ = lean_unsigned_to_nat(0u);
v___x_4698_ = lean_nat_dec_eq(v_size_4690_, v___x_4697_);
lean_dec(v_size_4690_);
if (v___x_4698_ == 0)
{
size_t v_sz_4699_; size_t v___x_4700_; lean_object* v___x_4701_; 
v_sz_4699_ = lean_array_size(v_buckets_4691_);
v___x_4700_ = ((size_t)0ULL);
lean_inc_ref(v_vars_4674_);
v___x_4701_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(v_buckets_4691_, v_sz_4699_, v___x_4700_, v_vars_4674_);
lean_dec_ref(v_buckets_4691_);
v___y_4677_ = v___x_4701_;
goto v___jp_4676_;
}
else
{
lean_dec_ref(v_buckets_4691_);
lean_inc_ref(v_vars_4674_);
v___y_4677_ = v_vars_4674_;
goto v___jp_4676_;
}
}
v___jp_4676_:
{
lean_object* v_size_4678_; lean_object* v_buckets_4679_; lean_object* v_size_4680_; uint8_t v___x_4681_; 
v_size_4678_ = lean_ctor_get(v_borrows_4673_, 0);
v_buckets_4679_ = lean_ctor_get(v_borrows_4673_, 1);
v_size_4680_ = lean_ctor_get(v_borrows_4675_, 0);
v___x_4681_ = lean_nat_dec_le(v_size_4678_, v_size_4680_);
if (v___x_4681_ == 0)
{
lean_object* v___x_4682_; uint8_t v___x_4683_; 
v___x_4682_ = lean_unsigned_to_nat(0u);
v___x_4683_ = lean_nat_dec_eq(v_size_4680_, v___x_4682_);
if (v___x_4683_ == 0)
{
lean_object* v___x_4684_; 
v___x_4684_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(v_borrows_4673_, v_borrows_4675_);
v___y_4663_ = v___y_4677_;
v___y_4664_ = v___x_4684_;
goto v___jp_4662_;
}
else
{
v___y_4663_ = v___y_4677_;
v___y_4664_ = v_borrows_4673_;
goto v___jp_4662_;
}
}
else
{
lean_object* v___x_4685_; uint8_t v___x_4686_; 
lean_inc_ref(v_buckets_4679_);
lean_inc(v_size_4678_);
lean_dec_ref(v_borrows_4673_);
v___x_4685_ = lean_unsigned_to_nat(0u);
v___x_4686_ = lean_nat_dec_eq(v_size_4678_, v___x_4685_);
lean_dec(v_size_4678_);
if (v___x_4686_ == 0)
{
size_t v_sz_4687_; size_t v___x_4688_; lean_object* v___x_4689_; 
v_sz_4687_ = lean_array_size(v_buckets_4679_);
v___x_4688_ = ((size_t)0ULL);
lean_inc_ref(v_borrows_4675_);
v___x_4689_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(v_buckets_4679_, v_sz_4687_, v___x_4688_, v_borrows_4675_);
lean_dec_ref(v_buckets_4679_);
v___y_4663_ = v___y_4677_;
v___y_4664_ = v___x_4689_;
goto v___jp_4662_;
}
else
{
lean_dec_ref(v_buckets_4679_);
lean_inc_ref(v_borrows_4675_);
v___y_4663_ = v___y_4677_;
v___y_4664_ = v_borrows_4675_;
goto v___jp_4662_;
}
}
}
}
else
{
return v_b_4661_;
}
v___jp_4662_:
{
lean_object* v___x_4665_; size_t v___x_4666_; size_t v___x_4667_; 
v___x_4665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4665_, 0, v___y_4663_);
lean_ctor_set(v___x_4665_, 1, v___y_4664_);
v___x_4666_ = ((size_t)1ULL);
v___x_4667_ = lean_usize_add(v_i_4659_, v___x_4666_);
v_i_4659_ = v___x_4667_;
v_b_4661_ = v___x_4665_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8___boxed(lean_object* v_as_4702_, lean_object* v_i_4703_, lean_object* v_stop_4704_, lean_object* v_b_4705_){
_start:
{
size_t v_i_boxed_4706_; size_t v_stop_boxed_4707_; lean_object* v_res_4708_; 
v_i_boxed_4706_ = lean_unbox_usize(v_i_4703_);
lean_dec(v_i_4703_);
v_stop_boxed_4707_ = lean_unbox_usize(v_stop_4704_);
lean_dec(v_stop_4704_);
v_res_4708_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(v_as_4702_, v_i_boxed_4706_, v_stop_boxed_4707_, v_b_4705_);
lean_dec_ref(v_as_4702_);
return v_res_4708_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(lean_object* v_as_4709_, size_t v_i_4710_, size_t v_stop_4711_, lean_object* v_b_4712_){
_start:
{
lean_object* v___y_4714_; uint8_t v___x_4718_; 
v___x_4718_ = lean_usize_dec_eq(v_i_4710_, v_stop_4711_);
if (v___x_4718_ == 0)
{
lean_object* v_resetTargets_4719_; lean_object* v_unconditionalBorrows_4720_; lean_object* v_derivedValMap_4721_; lean_object* v_varMap_4722_; lean_object* v_jpLiveVarMap_4723_; lean_object* v_idx_4724_; lean_object* v___x_4726_; uint8_t v_isShared_4727_; uint8_t v_isSharedCheck_4745_; 
v_resetTargets_4719_ = lean_ctor_get(v_b_4712_, 0);
v_unconditionalBorrows_4720_ = lean_ctor_get(v_b_4712_, 1);
v_derivedValMap_4721_ = lean_ctor_get(v_b_4712_, 2);
v_varMap_4722_ = lean_ctor_get(v_b_4712_, 3);
v_jpLiveVarMap_4723_ = lean_ctor_get(v_b_4712_, 4);
v_idx_4724_ = lean_ctor_get(v_b_4712_, 5);
v_isSharedCheck_4745_ = !lean_is_exclusive(v_b_4712_);
if (v_isSharedCheck_4745_ == 0)
{
v___x_4726_ = v_b_4712_;
v_isShared_4727_ = v_isSharedCheck_4745_;
goto v_resetjp_4725_;
}
else
{
lean_inc(v_idx_4724_);
lean_inc(v_jpLiveVarMap_4723_);
lean_inc(v_varMap_4722_);
lean_inc(v_derivedValMap_4721_);
lean_inc(v_unconditionalBorrows_4720_);
lean_inc(v_resetTargets_4719_);
lean_dec(v_b_4712_);
v___x_4726_ = lean_box(0);
v_isShared_4727_ = v_isSharedCheck_4745_;
goto v_resetjp_4725_;
}
v_resetjp_4725_:
{
lean_object* v___x_4728_; lean_object* v_fvarId_4729_; lean_object* v_type_4730_; uint8_t v_borrow_4731_; uint8_t v___x_4732_; uint8_t v___x_4733_; lean_object* v___x_4734_; lean_object* v___x_4735_; lean_object* v_varMap_4736_; lean_object* v___x_4737_; lean_object* v___x_4738_; lean_object* v_ctx_4740_; 
v___x_4728_ = lean_array_uget_borrowed(v_as_4709_, v_i_4710_);
v_fvarId_4729_ = lean_ctor_get(v___x_4728_, 0);
v_type_4730_ = lean_ctor_get(v___x_4728_, 2);
v_borrow_4731_ = lean_ctor_get_uint8(v___x_4728_, sizeof(void*)*3);
v___x_4732_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_4730_);
v___x_4733_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_4730_);
v___x_4734_ = lean_box(0);
lean_inc(v_idx_4724_);
v___x_4735_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_4735_, 0, v_idx_4724_);
lean_ctor_set(v___x_4735_, 1, v___x_4734_);
lean_ctor_set_uint8(v___x_4735_, sizeof(void*)*2, v___x_4732_);
lean_ctor_set_uint8(v___x_4735_, sizeof(void*)*2 + 1, v___x_4733_);
lean_ctor_set_uint8(v___x_4735_, sizeof(void*)*2 + 2, v___x_4718_);
lean_inc(v_fvarId_4729_);
v_varMap_4736_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_4729_, v___x_4735_, v_varMap_4722_);
v___x_4737_ = lean_unsigned_to_nat(1u);
v___x_4738_ = lean_nat_add(v_idx_4724_, v___x_4737_);
lean_dec(v_idx_4724_);
if (v_isShared_4727_ == 0)
{
lean_ctor_set(v___x_4726_, 5, v___x_4738_);
lean_ctor_set(v___x_4726_, 3, v_varMap_4736_);
v_ctx_4740_ = v___x_4726_;
goto v_reusejp_4739_;
}
else
{
lean_object* v_reuseFailAlloc_4744_; 
v_reuseFailAlloc_4744_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_4744_, 0, v_resetTargets_4719_);
lean_ctor_set(v_reuseFailAlloc_4744_, 1, v_unconditionalBorrows_4720_);
lean_ctor_set(v_reuseFailAlloc_4744_, 2, v_derivedValMap_4721_);
lean_ctor_set(v_reuseFailAlloc_4744_, 3, v_varMap_4736_);
lean_ctor_set(v_reuseFailAlloc_4744_, 4, v_jpLiveVarMap_4723_);
lean_ctor_set(v_reuseFailAlloc_4744_, 5, v___x_4738_);
v_ctx_4740_ = v_reuseFailAlloc_4744_;
goto v_reusejp_4739_;
}
v_reusejp_4739_:
{
lean_object* v___x_4741_; lean_object* v_ctx_4742_; 
v___x_4741_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
lean_inc(v_fvarId_4729_);
v_ctx_4742_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_4740_, v___x_4741_, v_fvarId_4729_);
if (v_borrow_4731_ == 0)
{
v___y_4714_ = v_ctx_4742_;
goto v___jp_4713_;
}
else
{
if (v___x_4732_ == 0)
{
v___y_4714_ = v_ctx_4742_;
goto v___jp_4713_;
}
else
{
lean_object* v___x_4743_; 
lean_inc(v_fvarId_4729_);
v___x_4743_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(v_ctx_4742_, v_fvarId_4729_);
v___y_4714_ = v___x_4743_;
goto v___jp_4713_;
}
}
}
}
}
else
{
return v_b_4712_;
}
v___jp_4713_:
{
size_t v___x_4715_; size_t v___x_4716_; 
v___x_4715_ = ((size_t)1ULL);
v___x_4716_ = lean_usize_add(v_i_4710_, v___x_4715_);
v_i_4710_ = v___x_4716_;
v_b_4712_ = v___y_4714_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3___boxed(lean_object* v_as_4746_, lean_object* v_i_4747_, lean_object* v_stop_4748_, lean_object* v_b_4749_){
_start:
{
size_t v_i_boxed_4750_; size_t v_stop_boxed_4751_; lean_object* v_res_4752_; 
v_i_boxed_4750_ = lean_unbox_usize(v_i_4747_);
lean_dec(v_i_4747_);
v_stop_boxed_4751_ = lean_unbox_usize(v_stop_4748_);
lean_dec(v_stop_4748_);
v_res_4752_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_as_4746_, v_i_boxed_4750_, v_stop_boxed_4751_, v_b_4749_);
lean_dec_ref(v_as_4746_);
return v_res_4752_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4_spec__7(lean_object* v_msg_4753_){
_start:
{
lean_object* v___x_4754_; lean_object* v___x_4755_; 
v___x_4754_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
v___x_4755_ = lean_panic_fn_borrowed(v___x_4754_, v_msg_4753_);
return v___x_4755_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(lean_object* v_t_4756_, lean_object* v_k_4757_){
_start:
{
if (!lean_is_scalar(v_t_4756_))
{
lean_object* v_k_4758_; lean_object* v_v_4759_; lean_object* v_l_4760_; lean_object* v_r_4761_; uint8_t v___x_4762_; 
v_k_4758_ = lean_ctor_get(v_t_4756_, 1);
v_v_4759_ = lean_ctor_get(v_t_4756_, 2);
v_l_4760_ = lean_ctor_get(v_t_4756_, 3);
v_r_4761_ = lean_ctor_get(v_t_4756_, 4);
v___x_4762_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4757_, v_k_4758_);
switch(v___x_4762_)
{
case 0:
{
v_t_4756_ = v_l_4760_;
goto _start;
}
case 1:
{
lean_inc(v_v_4759_);
return v_v_4759_;
}
case 2:
{
v_t_4756_ = v_r_4761_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_4765_; lean_object* v___x_4766_; 
v___x_4765_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3);
v___x_4766_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4_spec__7(v___x_4765_);
return v___x_4766_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4___boxed(lean_object* v_t_4767_, lean_object* v_k_4768_){
_start:
{
lean_object* v_res_4769_; 
v_res_4769_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(v_t_4767_, v_k_4768_);
lean_dec(v_k_4768_);
lean_dec(v_t_4767_);
return v_res_4769_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(lean_object* v_discr_4770_, size_t v_sz_4771_, size_t v_i_4772_, lean_object* v_bs_4773_, lean_object* v___y_4774_, lean_object* v___y_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_, lean_object* v___y_4778_, lean_object* v___y_4779_){
_start:
{
uint8_t v___x_4781_; 
v___x_4781_ = lean_usize_dec_lt(v_i_4772_, v_sz_4771_);
if (v___x_4781_ == 0)
{
lean_object* v___x_4782_; 
lean_dec(v_discr_4770_);
v___x_4782_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4782_, 0, v_bs_4773_);
return v___x_4782_;
}
else
{
lean_object* v_v_4783_; lean_object* v_fst_4784_; lean_object* v_snd_4785_; lean_object* v___x_4786_; lean_object* v_bs_x27_4787_; lean_object* v_a_4789_; 
v_v_4783_ = lean_array_uget_borrowed(v_bs_4773_, v_i_4772_);
v_fst_4784_ = lean_ctor_get(v_v_4783_, 0);
lean_inc(v_fst_4784_);
v_snd_4785_ = lean_ctor_get(v_v_4783_, 1);
lean_inc(v_snd_4785_);
v___x_4786_ = lean_unsigned_to_nat(0u);
v_bs_x27_4787_ = lean_array_uset(v_bs_4773_, v_i_4772_, v___x_4786_);
if (lean_obj_tag(v_fst_4784_) == 1)
{
lean_object* v_info_4794_; lean_object* v_code_4795_; lean_object* v_resetTargets_4796_; lean_object* v_unconditionalBorrows_4797_; lean_object* v_derivedValMap_4798_; lean_object* v_varMap_4799_; lean_object* v_jpLiveVarMap_4800_; lean_object* v_idx_4801_; lean_object* v___y_4803_; lean_object* v___x_4818_; 
v_info_4794_ = lean_ctor_get(v_fst_4784_, 0);
v_code_4795_ = lean_ctor_get(v_fst_4784_, 1);
v_resetTargets_4796_ = lean_ctor_get(v___y_4774_, 0);
v_unconditionalBorrows_4797_ = lean_ctor_get(v___y_4774_, 1);
v_derivedValMap_4798_ = lean_ctor_get(v___y_4774_, 2);
v_varMap_4799_ = lean_ctor_get(v___y_4774_, 3);
v_jpLiveVarMap_4800_ = lean_ctor_get(v___y_4774_, 4);
v_idx_4801_ = lean_ctor_get(v___y_4774_, 5);
v___x_4818_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_varMap_4799_, v_discr_4770_);
if (!lean_is_scalar(v___x_4818_))
{
lean_object* v_val_4819_; lean_object* v___x_4821_; uint8_t v_isShared_4822_; uint8_t v_isSharedCheck_4840_; 
v_val_4819_ = lean_ctor_get(v___x_4818_, 0);
v_isSharedCheck_4840_ = !lean_is_exclusive(v___x_4818_);
if (v_isSharedCheck_4840_ == 0)
{
v___x_4821_ = v___x_4818_;
v_isShared_4822_ = v_isSharedCheck_4840_;
goto v_resetjp_4820_;
}
else
{
lean_inc(v_val_4819_);
lean_dec(v___x_4818_);
v___x_4821_ = lean_box(0);
v_isShared_4822_ = v_isSharedCheck_4840_;
goto v_resetjp_4820_;
}
v_resetjp_4820_:
{
uint8_t v_persistent_4823_; lean_object* v___x_4825_; uint8_t v_isShared_4826_; uint8_t v_isSharedCheck_4837_; 
v_persistent_4823_ = lean_ctor_get_uint8(v_val_4819_, sizeof(void*)*2 + 2);
v_isSharedCheck_4837_ = !lean_is_exclusive(v_val_4819_);
if (v_isSharedCheck_4837_ == 0)
{
lean_object* v_unused_4838_; lean_object* v_unused_4839_; 
v_unused_4838_ = lean_ctor_get(v_val_4819_, 1);
lean_dec(v_unused_4838_);
v_unused_4839_ = lean_ctor_get(v_val_4819_, 0);
lean_dec(v_unused_4839_);
v___x_4825_ = v_val_4819_;
v_isShared_4826_ = v_isSharedCheck_4837_;
goto v_resetjp_4824_;
}
else
{
lean_dec(v_val_4819_);
v___x_4825_ = lean_box(0);
v_isShared_4826_ = v_isSharedCheck_4837_;
goto v_resetjp_4824_;
}
v_resetjp_4824_:
{
uint8_t v___x_4827_; lean_object* v___x_4828_; lean_object* v___x_4829_; lean_object* v___x_4831_; 
v___x_4827_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_info_4794_);
v___x_4828_ = lean_unsigned_to_nat(1u);
v___x_4829_ = lean_nat_add(v_idx_4801_, v___x_4828_);
lean_inc_ref(v_info_4794_);
if (v_isShared_4822_ == 0)
{
lean_ctor_set(v___x_4821_, 0, v_info_4794_);
v___x_4831_ = v___x_4821_;
goto v_reusejp_4830_;
}
else
{
lean_object* v_reuseFailAlloc_4836_; 
v_reuseFailAlloc_4836_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4836_, 0, v_info_4794_);
v___x_4831_ = v_reuseFailAlloc_4836_;
goto v_reusejp_4830_;
}
v_reusejp_4830_:
{
lean_object* v___x_4833_; 
if (v_isShared_4826_ == 0)
{
lean_ctor_set(v___x_4825_, 1, v___x_4831_);
lean_ctor_set(v___x_4825_, 0, v___x_4829_);
v___x_4833_ = v___x_4825_;
goto v_reusejp_4832_;
}
else
{
lean_object* v_reuseFailAlloc_4835_; 
v_reuseFailAlloc_4835_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_4835_, 0, v___x_4829_);
lean_ctor_set(v_reuseFailAlloc_4835_, 1, v___x_4831_);
lean_ctor_set_uint8(v_reuseFailAlloc_4835_, sizeof(void*)*2 + 2, v_persistent_4823_);
v___x_4833_ = v_reuseFailAlloc_4835_;
goto v_reusejp_4832_;
}
v_reusejp_4832_:
{
lean_object* v___x_4834_; 
lean_ctor_set_uint8(v___x_4833_, sizeof(void*)*2, v___x_4827_);
lean_ctor_set_uint8(v___x_4833_, sizeof(void*)*2 + 1, v___x_4827_);
lean_inc(v_varMap_4799_);
lean_inc(v_discr_4770_);
v___x_4834_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_4770_, v___x_4833_, v_varMap_4799_);
v___y_4803_ = v___x_4834_;
goto v___jp_4802_;
}
}
}
}
}
else
{
lean_inc(v_varMap_4799_);
v___y_4803_ = v_varMap_4799_;
goto v___jp_4802_;
}
v___jp_4802_:
{
lean_object* v___x_4804_; lean_object* v___x_4805_; lean_object* v___x_4806_; lean_object* v___x_4807_; 
v___x_4804_ = lean_unsigned_to_nat(1u);
v___x_4805_ = lean_nat_add(v_idx_4801_, v___x_4804_);
lean_inc(v_jpLiveVarMap_4800_);
lean_inc(v_derivedValMap_4798_);
lean_inc(v_unconditionalBorrows_4797_);
lean_inc_ref(v_resetTargets_4796_);
v___x_4806_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4806_, 0, v_resetTargets_4796_);
lean_ctor_set(v___x_4806_, 1, v_unconditionalBorrows_4797_);
lean_ctor_set(v___x_4806_, 2, v_derivedValMap_4798_);
lean_ctor_set(v___x_4806_, 3, v___y_4803_);
lean_ctor_set(v___x_4806_, 4, v_jpLiveVarMap_4800_);
lean_ctor_set(v___x_4806_, 5, v___x_4805_);
lean_inc_ref(v_code_4795_);
v___x_4807_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(v_snd_4785_, v_code_4795_, v___x_4806_, v___y_4775_, v___y_4776_, v___y_4777_, v___y_4778_, v___y_4779_);
lean_dec_ref_known(v___x_4806_, 6);
lean_dec(v_snd_4785_);
if (lean_ptr_tag(v___x_4807_) == 0)
{
lean_object* v_a_4808_; lean_object* v___x_4809_; 
v_a_4808_ = lean_ctor_get(v___x_4807_, 0);
lean_inc(v_a_4808_);
lean_dec_ref_known(v___x_4807_, 1);
v___x_4809_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_fst_4784_, v_a_4808_);
v_a_4789_ = v___x_4809_;
goto v___jp_4788_;
}
else
{
lean_object* v_a_4810_; lean_object* v___x_4812_; uint8_t v_isShared_4813_; uint8_t v_isSharedCheck_4817_; 
lean_dec_ref_known(v_fst_4784_, 2);
lean_dec_ref(v_bs_x27_4787_);
lean_dec(v_discr_4770_);
v_a_4810_ = lean_ctor_get(v___x_4807_, 0);
v_isSharedCheck_4817_ = !lean_is_exclusive(v___x_4807_);
if (v_isSharedCheck_4817_ == 0)
{
v___x_4812_ = v___x_4807_;
v_isShared_4813_ = v_isSharedCheck_4817_;
goto v_resetjp_4811_;
}
else
{
lean_inc(v_a_4810_);
lean_dec(v___x_4807_);
v___x_4812_ = lean_box(0);
v_isShared_4813_ = v_isSharedCheck_4817_;
goto v_resetjp_4811_;
}
v_resetjp_4811_:
{
lean_object* v___x_4815_; 
if (v_isShared_4813_ == 0)
{
v___x_4815_ = v___x_4812_;
goto v_reusejp_4814_;
}
else
{
lean_object* v_reuseFailAlloc_4816_; 
v_reuseFailAlloc_4816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4816_, 0, v_a_4810_);
v___x_4815_ = v_reuseFailAlloc_4816_;
goto v_reusejp_4814_;
}
v_reusejp_4814_:
{
return v___x_4815_;
}
}
}
}
}
else
{
lean_object* v_code_4841_; lean_object* v___x_4842_; 
v_code_4841_ = lean_ctor_get(v_fst_4784_, 0);
lean_inc_ref(v_code_4841_);
v___x_4842_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(v_snd_4785_, v_code_4841_, v___y_4774_, v___y_4775_, v___y_4776_, v___y_4777_, v___y_4778_, v___y_4779_);
lean_dec(v_snd_4785_);
if (lean_ptr_tag(v___x_4842_) == 0)
{
lean_object* v_a_4843_; lean_object* v___x_4844_; 
v_a_4843_ = lean_ctor_get(v___x_4842_, 0);
lean_inc(v_a_4843_);
lean_dec_ref_known(v___x_4842_, 1);
v___x_4844_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_fst_4784_, v_a_4843_);
v_a_4789_ = v___x_4844_;
goto v___jp_4788_;
}
else
{
lean_object* v_a_4845_; lean_object* v___x_4847_; uint8_t v_isShared_4848_; uint8_t v_isSharedCheck_4852_; 
lean_dec_ref_known(v_fst_4784_, 1);
lean_dec_ref(v_bs_x27_4787_);
lean_dec(v_discr_4770_);
v_a_4845_ = lean_ctor_get(v___x_4842_, 0);
v_isSharedCheck_4852_ = !lean_is_exclusive(v___x_4842_);
if (v_isSharedCheck_4852_ == 0)
{
v___x_4847_ = v___x_4842_;
v_isShared_4848_ = v_isSharedCheck_4852_;
goto v_resetjp_4846_;
}
else
{
lean_inc(v_a_4845_);
lean_dec(v___x_4842_);
v___x_4847_ = lean_box(0);
v_isShared_4848_ = v_isSharedCheck_4852_;
goto v_resetjp_4846_;
}
v_resetjp_4846_:
{
lean_object* v___x_4850_; 
if (v_isShared_4848_ == 0)
{
v___x_4850_ = v___x_4847_;
goto v_reusejp_4849_;
}
else
{
lean_object* v_reuseFailAlloc_4851_; 
v_reuseFailAlloc_4851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4851_, 0, v_a_4845_);
v___x_4850_ = v_reuseFailAlloc_4851_;
goto v_reusejp_4849_;
}
v_reusejp_4849_:
{
return v___x_4850_;
}
}
}
}
v___jp_4788_:
{
size_t v___x_4790_; size_t v___x_4791_; lean_object* v___x_4792_; 
v___x_4790_ = ((size_t)1ULL);
v___x_4791_ = lean_usize_add(v_i_4772_, v___x_4790_);
v___x_4792_ = lean_array_uset(v_bs_x27_4787_, v_i_4772_, v_a_4789_);
v_i_4772_ = v___x_4791_;
v_bs_4773_ = v___x_4792_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7___boxed(lean_object* v_discr_4853_, lean_object* v_sz_4854_, lean_object* v_i_4855_, lean_object* v_bs_4856_, lean_object* v___y_4857_, lean_object* v___y_4858_, lean_object* v___y_4859_, lean_object* v___y_4860_, lean_object* v___y_4861_, lean_object* v___y_4862_, lean_object* v___y_4863_){
_start:
{
size_t v_sz_boxed_4864_; size_t v_i_boxed_4865_; lean_object* v_res_4866_; 
v_sz_boxed_4864_ = lean_unbox_usize(v_sz_4854_);
lean_dec(v_sz_4854_);
v_i_boxed_4865_ = lean_unbox_usize(v_i_4855_);
lean_dec(v_i_4855_);
v_res_4866_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(v_discr_4853_, v_sz_boxed_4864_, v_i_boxed_4865_, v_bs_4856_, v___y_4857_, v___y_4858_, v___y_4859_, v___y_4860_, v___y_4861_, v___y_4862_);
lean_dec(v___y_4862_);
lean_dec_ref(v___y_4861_);
lean_dec(v___y_4860_);
lean_dec_ref(v___y_4859_);
lean_dec(v___y_4858_);
lean_dec_ref(v___y_4857_);
return v_res_4866_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1(void){
_start:
{
lean_object* v___x_4868_; lean_object* v___x_4869_; lean_object* v___x_4870_; lean_object* v___x_4871_; lean_object* v___x_4872_; lean_object* v___x_4873_; 
v___x_4868_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_4869_ = lean_unsigned_to_nat(59u);
v___x_4870_ = lean_unsigned_to_nat(668u);
v___x_4871_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__0));
v___x_4872_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_4873_ = l_mkPanicMessageWithDecl(v___x_4872_, v___x_4871_, v___x_4870_, v___x_4869_, v___x_4868_);
return v___x_4873_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(lean_object* v_code_4874_, lean_object* v_a_4875_, lean_object* v_a_4876_, lean_object* v_a_4877_, lean_object* v_a_4878_, lean_object* v_a_4879_, lean_object* v_a_4880_){
_start:
{
switch(lean_ptr_tag(v_code_4874_))
{
case 0:
{
lean_object* v_decl_4882_; lean_object* v_k_4883_; lean_object* v_fvarId_4884_; lean_object* v_type_4885_; lean_object* v_value_4886_; lean_object* v___y_4888_; 
v_decl_4882_ = lean_ctor_get(v_code_4874_, 0);
lean_inc_ref(v_decl_4882_);
v_k_4883_ = lean_ctor_get(v_code_4874_, 1);
v_fvarId_4884_ = lean_ctor_get(v_decl_4882_, 0);
v_type_4885_ = lean_ctor_get(v_decl_4882_, 2);
v_value_4886_ = lean_ctor_get(v_decl_4882_, 3);
if (lean_obj_tag(v_value_4886_) == 5)
{
lean_object* v_i_4907_; lean_object* v___x_4908_; 
v_i_4907_ = lean_ctor_get(v_value_4886_, 0);
lean_inc_ref(v_i_4907_);
v___x_4908_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4908_, 0, v_i_4907_);
v___y_4888_ = v___x_4908_;
goto v___jp_4887_;
}
else
{
lean_object* v___x_4909_; 
v___x_4909_ = lean_box(0);
v___y_4888_ = v___x_4909_;
goto v___jp_4887_;
}
v___jp_4887_:
{
lean_object* v_resetTargets_4889_; lean_object* v_unconditionalBorrows_4890_; lean_object* v_derivedValMap_4891_; lean_object* v_varMap_4892_; lean_object* v_jpLiveVarMap_4893_; lean_object* v_idx_4894_; uint8_t v___x_4895_; uint8_t v___x_4896_; uint8_t v___x_4897_; lean_object* v_varInfo_4898_; lean_object* v___x_4899_; lean_object* v___x_4900_; lean_object* v___x_4901_; lean_object* v_ctx_4902_; lean_object* v___x_4903_; lean_object* v___x_4904_; 
v_resetTargets_4889_ = lean_ctor_get(v_a_4875_, 0);
v_unconditionalBorrows_4890_ = lean_ctor_get(v_a_4875_, 1);
v_derivedValMap_4891_ = lean_ctor_get(v_a_4875_, 2);
v_varMap_4892_ = lean_ctor_get(v_a_4875_, 3);
v_jpLiveVarMap_4893_ = lean_ctor_get(v_a_4875_, 4);
v_idx_4894_ = lean_ctor_get(v_a_4875_, 5);
v___x_4895_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_4885_);
v___x_4896_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_4885_);
v___x_4897_ = l_Lean_Compiler_LCNF_LetValue_isPersistent(v_value_4886_);
lean_inc(v_idx_4894_);
v_varInfo_4898_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_varInfo_4898_, 0, v_idx_4894_);
lean_ctor_set(v_varInfo_4898_, 1, v___y_4888_);
lean_ctor_set_uint8(v_varInfo_4898_, sizeof(void*)*2, v___x_4895_);
lean_ctor_set_uint8(v_varInfo_4898_, sizeof(void*)*2 + 1, v___x_4896_);
lean_ctor_set_uint8(v_varInfo_4898_, sizeof(void*)*2 + 2, v___x_4897_);
lean_inc(v_varMap_4892_);
lean_inc(v_fvarId_4884_);
v___x_4899_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_4884_, v_varInfo_4898_, v_varMap_4892_);
v___x_4900_ = lean_unsigned_to_nat(1u);
v___x_4901_ = lean_nat_add(v_idx_4894_, v___x_4900_);
lean_inc(v_jpLiveVarMap_4893_);
lean_inc(v_derivedValMap_4891_);
lean_inc(v_unconditionalBorrows_4890_);
lean_inc_ref(v_resetTargets_4889_);
v_ctx_4902_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_ctx_4902_, 0, v_resetTargets_4889_);
lean_ctor_set(v_ctx_4902_, 1, v_unconditionalBorrows_4890_);
lean_ctor_set(v_ctx_4902_, 2, v_derivedValMap_4891_);
lean_ctor_set(v_ctx_4902_, 3, v___x_4899_);
lean_ctor_set(v_ctx_4902_, 4, v_jpLiveVarMap_4893_);
lean_ctor_set(v_ctx_4902_, 5, v___x_4901_);
lean_inc_ref(v_decl_4882_);
v___x_4903_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(v_ctx_4902_, v_decl_4882_);
lean_inc_ref(v_k_4883_);
v___x_4904_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_4883_, v___x_4903_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
if (lean_ptr_tag(v___x_4904_) == 0)
{
lean_object* v_a_4905_; lean_object* v___x_4906_; 
v_a_4905_ = lean_ctor_get(v___x_4904_, 0);
lean_inc(v_a_4905_);
lean_dec_ref_known(v___x_4904_, 1);
v___x_4906_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(v_code_4874_, v_decl_4882_, v_a_4905_, v___x_4903_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
lean_dec_ref(v___x_4903_);
return v___x_4906_;
}
else
{
lean_dec_ref(v___x_4903_);
lean_dec_ref(v_decl_4882_);
lean_dec_ref_known(v_code_4874_, 2);
return v___x_4904_;
}
}
}
case 2:
{
lean_object* v_decl_4910_; lean_object* v_k_4911_; lean_object* v_fst_4913_; lean_object* v_snd_4914_; lean_object* v_params_4963_; lean_object* v_type_4964_; lean_object* v_value_4965_; uint8_t v___x_4966_; lean_object* v___x_4967_; lean_object* v___x_4968_; uint8_t v___x_4969_; 
v_decl_4910_ = lean_ctor_get(v_code_4874_, 0);
v_k_4911_ = lean_ctor_get(v_code_4874_, 1);
v_params_4963_ = lean_ctor_get(v_decl_4910_, 2);
v_type_4964_ = lean_ctor_get(v_decl_4910_, 3);
v_value_4965_ = lean_ctor_get(v_decl_4910_, 4);
v___x_4966_ = 1;
v___x_4967_ = lean_unsigned_to_nat(0u);
v___x_4968_ = lean_array_get_size(v_params_4963_);
v___x_4969_ = lean_nat_dec_lt(v___x_4967_, v___x_4968_);
if (v___x_4969_ == 0)
{
lean_object* v___x_4970_; lean_object* v___x_4971_; lean_object* v___x_4972_; lean_object* v___x_4973_; lean_object* v___x_4974_; 
v___x_4970_ = lean_st_ref_get(v_a_4876_);
v___x_4971_ = lean_st_ref_take(v_a_4876_);
lean_dec(v___x_4971_);
v___x_4972_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_4973_ = lean_st_ref_put(v_a_4876_, v___x_4972_);
lean_inc_ref(v_value_4965_);
v___x_4974_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_value_4965_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
if (lean_ptr_tag(v___x_4974_) == 0)
{
lean_object* v_a_4975_; lean_object* v___x_4976_; 
v_a_4975_ = lean_ctor_get(v___x_4974_, 0);
lean_inc(v_a_4975_);
lean_dec_ref_known(v___x_4974_, 1);
v___x_4976_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_4963_, v_a_4975_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
if (lean_ptr_tag(v___x_4976_) == 0)
{
lean_object* v_a_4977_; lean_object* v___x_4978_; 
v_a_4977_ = lean_ctor_get(v___x_4976_, 0);
lean_inc(v_a_4977_);
lean_dec_ref_known(v___x_4976_, 1);
lean_inc_ref(v_params_4963_);
lean_inc_ref(v_type_4964_);
lean_inc_ref(v_decl_4910_);
v___x_4978_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_4966_, v_decl_4910_, v_type_4964_, v_params_4963_, v_a_4977_, v_a_4878_);
if (lean_ptr_tag(v___x_4978_) == 0)
{
lean_object* v_a_4979_; lean_object* v___x_4980_; lean_object* v___x_4981_; lean_object* v___x_4982_; 
v_a_4979_ = lean_ctor_get(v___x_4978_, 0);
lean_inc(v_a_4979_);
lean_dec_ref_known(v___x_4978_, 1);
v___x_4980_ = lean_st_ref_get(v_a_4876_);
v___x_4981_ = lean_st_ref_take(v_a_4876_);
lean_dec(v___x_4981_);
v___x_4982_ = lean_st_ref_put(v_a_4876_, v___x_4970_);
v_fst_4913_ = v_a_4979_;
v_snd_4914_ = v___x_4980_;
goto v___jp_4912_;
}
else
{
lean_object* v_a_4983_; lean_object* v___x_4985_; uint8_t v_isShared_4986_; uint8_t v_isSharedCheck_4990_; 
lean_dec(v___x_4970_);
lean_dec_ref_known(v_code_4874_, 2);
v_a_4983_ = lean_ctor_get(v___x_4978_, 0);
v_isSharedCheck_4990_ = !lean_is_exclusive(v___x_4978_);
if (v_isSharedCheck_4990_ == 0)
{
v___x_4985_ = v___x_4978_;
v_isShared_4986_ = v_isSharedCheck_4990_;
goto v_resetjp_4984_;
}
else
{
lean_inc(v_a_4983_);
lean_dec(v___x_4978_);
v___x_4985_ = lean_box(0);
v_isShared_4986_ = v_isSharedCheck_4990_;
goto v_resetjp_4984_;
}
v_resetjp_4984_:
{
lean_object* v___x_4988_; 
if (v_isShared_4986_ == 0)
{
v___x_4988_ = v___x_4985_;
goto v_reusejp_4987_;
}
else
{
lean_object* v_reuseFailAlloc_4989_; 
v_reuseFailAlloc_4989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4989_, 0, v_a_4983_);
v___x_4988_ = v_reuseFailAlloc_4989_;
goto v_reusejp_4987_;
}
v_reusejp_4987_:
{
return v___x_4988_;
}
}
}
}
else
{
lean_dec(v___x_4970_);
lean_dec_ref_known(v_code_4874_, 2);
return v___x_4976_;
}
}
else
{
lean_dec(v___x_4970_);
lean_dec_ref_known(v_code_4874_, 2);
return v___x_4974_;
}
}
else
{
size_t v___x_4991_; size_t v___x_4992_; lean_object* v___x_4993_; lean_object* v___x_4994_; lean_object* v___x_4995_; lean_object* v___x_4996_; lean_object* v___x_4997_; lean_object* v___x_4998_; 
v___x_4991_ = ((size_t)0ULL);
v___x_4992_ = lean_usize_of_nat(v___x_4968_);
lean_inc_ref(v_a_4875_);
v___x_4993_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_params_4963_, v___x_4991_, v___x_4992_, v_a_4875_);
v___x_4994_ = lean_st_ref_get(v_a_4876_);
v___x_4995_ = lean_st_ref_take(v_a_4876_);
lean_dec(v___x_4995_);
v___x_4996_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_4997_ = lean_st_ref_put(v_a_4876_, v___x_4996_);
lean_inc_ref(v_value_4965_);
v___x_4998_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_value_4965_, v___x_4993_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
if (lean_ptr_tag(v___x_4998_) == 0)
{
lean_object* v_a_4999_; lean_object* v___x_5000_; 
v_a_4999_ = lean_ctor_get(v___x_4998_, 0);
lean_inc(v_a_4999_);
lean_dec_ref_known(v___x_4998_, 1);
v___x_5000_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_4963_, v_a_4999_, v___x_4993_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
lean_dec_ref(v___x_4993_);
if (lean_ptr_tag(v___x_5000_) == 0)
{
lean_object* v_a_5001_; lean_object* v___x_5002_; 
v_a_5001_ = lean_ctor_get(v___x_5000_, 0);
lean_inc(v_a_5001_);
lean_dec_ref_known(v___x_5000_, 1);
lean_inc_ref(v_params_4963_);
lean_inc_ref(v_type_4964_);
lean_inc_ref(v_decl_4910_);
v___x_5002_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_4966_, v_decl_4910_, v_type_4964_, v_params_4963_, v_a_5001_, v_a_4878_);
if (lean_ptr_tag(v___x_5002_) == 0)
{
lean_object* v_a_5003_; lean_object* v___x_5004_; lean_object* v___x_5005_; lean_object* v___x_5006_; 
v_a_5003_ = lean_ctor_get(v___x_5002_, 0);
lean_inc(v_a_5003_);
lean_dec_ref_known(v___x_5002_, 1);
v___x_5004_ = lean_st_ref_get(v_a_4876_);
v___x_5005_ = lean_st_ref_take(v_a_4876_);
lean_dec(v___x_5005_);
v___x_5006_ = lean_st_ref_put(v_a_4876_, v___x_4994_);
v_fst_4913_ = v_a_5003_;
v_snd_4914_ = v___x_5004_;
goto v___jp_4912_;
}
else
{
lean_object* v_a_5007_; lean_object* v___x_5009_; uint8_t v_isShared_5010_; uint8_t v_isSharedCheck_5014_; 
lean_dec(v___x_4994_);
lean_dec_ref_known(v_code_4874_, 2);
v_a_5007_ = lean_ctor_get(v___x_5002_, 0);
v_isSharedCheck_5014_ = !lean_is_exclusive(v___x_5002_);
if (v_isSharedCheck_5014_ == 0)
{
v___x_5009_ = v___x_5002_;
v_isShared_5010_ = v_isSharedCheck_5014_;
goto v_resetjp_5008_;
}
else
{
lean_inc(v_a_5007_);
lean_dec(v___x_5002_);
v___x_5009_ = lean_box(0);
v_isShared_5010_ = v_isSharedCheck_5014_;
goto v_resetjp_5008_;
}
v_resetjp_5008_:
{
lean_object* v___x_5012_; 
if (v_isShared_5010_ == 0)
{
v___x_5012_ = v___x_5009_;
goto v_reusejp_5011_;
}
else
{
lean_object* v_reuseFailAlloc_5013_; 
v_reuseFailAlloc_5013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5013_, 0, v_a_5007_);
v___x_5012_ = v_reuseFailAlloc_5013_;
goto v_reusejp_5011_;
}
v_reusejp_5011_:
{
return v___x_5012_;
}
}
}
}
else
{
lean_dec(v___x_4994_);
lean_dec_ref_known(v_code_4874_, 2);
return v___x_5000_;
}
}
else
{
lean_dec(v___x_4994_);
lean_dec_ref(v___x_4993_);
lean_dec_ref_known(v_code_4874_, 2);
return v___x_4998_;
}
}
v___jp_4912_:
{
lean_object* v_fvarId_4915_; lean_object* v_resetTargets_4916_; lean_object* v_unconditionalBorrows_4917_; lean_object* v_derivedValMap_4918_; lean_object* v_varMap_4919_; lean_object* v_jpLiveVarMap_4920_; lean_object* v_idx_4921_; lean_object* v___x_4922_; lean_object* v___x_4923_; lean_object* v___x_4924_; 
v_fvarId_4915_ = lean_ctor_get(v_fst_4913_, 0);
v_resetTargets_4916_ = lean_ctor_get(v_a_4875_, 0);
v_unconditionalBorrows_4917_ = lean_ctor_get(v_a_4875_, 1);
v_derivedValMap_4918_ = lean_ctor_get(v_a_4875_, 2);
v_varMap_4919_ = lean_ctor_get(v_a_4875_, 3);
v_jpLiveVarMap_4920_ = lean_ctor_get(v_a_4875_, 4);
v_idx_4921_ = lean_ctor_get(v_a_4875_, 5);
lean_inc(v_jpLiveVarMap_4920_);
lean_inc(v_fvarId_4915_);
v___x_4922_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_4915_, v_snd_4914_, v_jpLiveVarMap_4920_);
lean_inc(v_idx_4921_);
lean_inc(v_varMap_4919_);
lean_inc(v_derivedValMap_4918_);
lean_inc(v_unconditionalBorrows_4917_);
lean_inc_ref(v_resetTargets_4916_);
v___x_4923_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4923_, 0, v_resetTargets_4916_);
lean_ctor_set(v___x_4923_, 1, v_unconditionalBorrows_4917_);
lean_ctor_set(v___x_4923_, 2, v_derivedValMap_4918_);
lean_ctor_set(v___x_4923_, 3, v_varMap_4919_);
lean_ctor_set(v___x_4923_, 4, v___x_4922_);
lean_ctor_set(v___x_4923_, 5, v_idx_4921_);
lean_inc_ref(v_k_4911_);
v___x_4924_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_4911_, v___x_4923_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
lean_dec_ref_known(v___x_4923_, 6);
if (lean_ptr_tag(v___x_4924_) == 0)
{
lean_object* v_a_4925_; lean_object* v___x_4927_; uint8_t v_isShared_4928_; uint8_t v_isSharedCheck_4962_; 
v_a_4925_ = lean_ctor_get(v___x_4924_, 0);
v_isSharedCheck_4962_ = !lean_is_exclusive(v___x_4924_);
if (v_isSharedCheck_4962_ == 0)
{
v___x_4927_ = v___x_4924_;
v_isShared_4928_ = v_isSharedCheck_4962_;
goto v_resetjp_4926_;
}
else
{
lean_inc(v_a_4925_);
lean_dec(v___x_4924_);
v___x_4927_ = lean_box(0);
v_isShared_4928_ = v_isSharedCheck_4962_;
goto v_resetjp_4926_;
}
v_resetjp_4926_:
{
size_t v___x_4929_; size_t v___x_4930_; uint8_t v___x_4931_; 
v___x_4929_ = lean_ptr_addr(v_k_4911_);
v___x_4930_ = lean_ptr_addr(v_a_4925_);
v___x_4931_ = lean_usize_dec_eq(v___x_4929_, v___x_4930_);
if (v___x_4931_ == 0)
{
lean_object* v___x_4933_; uint8_t v_isShared_4934_; uint8_t v_isSharedCheck_4941_; 
v_isSharedCheck_4941_ = !lean_is_exclusive(v_code_4874_);
if (v_isSharedCheck_4941_ == 0)
{
lean_object* v_unused_4942_; lean_object* v_unused_4943_; 
v_unused_4942_ = lean_ctor_get(v_code_4874_, 1);
lean_dec(v_unused_4942_);
v_unused_4943_ = lean_ctor_get(v_code_4874_, 0);
lean_dec(v_unused_4943_);
v___x_4933_ = v_code_4874_;
v_isShared_4934_ = v_isSharedCheck_4941_;
goto v_resetjp_4932_;
}
else
{
lean_dec(v_code_4874_);
v___x_4933_ = lean_box(0);
v_isShared_4934_ = v_isSharedCheck_4941_;
goto v_resetjp_4932_;
}
v_resetjp_4932_:
{
lean_object* v___x_4936_; 
if (v_isShared_4934_ == 0)
{
lean_ctor_set(v___x_4933_, 1, v_a_4925_);
lean_ctor_set(v___x_4933_, 0, v_fst_4913_);
v___x_4936_ = v___x_4933_;
goto v_reusejp_4935_;
}
else
{
lean_object* v_reuseFailAlloc_4940_; 
v_reuseFailAlloc_4940_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4940_, 0, v_fst_4913_);
lean_ctor_set(v_reuseFailAlloc_4940_, 1, v_a_4925_);
v___x_4936_ = v_reuseFailAlloc_4940_;
goto v_reusejp_4935_;
}
v_reusejp_4935_:
{
lean_object* v___x_4938_; 
if (v_isShared_4928_ == 0)
{
lean_ctor_set(v___x_4927_, 0, v___x_4936_);
v___x_4938_ = v___x_4927_;
goto v_reusejp_4937_;
}
else
{
lean_object* v_reuseFailAlloc_4939_; 
v_reuseFailAlloc_4939_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4939_, 0, v___x_4936_);
v___x_4938_ = v_reuseFailAlloc_4939_;
goto v_reusejp_4937_;
}
v_reusejp_4937_:
{
return v___x_4938_;
}
}
}
}
else
{
size_t v___x_4944_; size_t v___x_4945_; uint8_t v___x_4946_; 
v___x_4944_ = lean_ptr_addr(v_decl_4910_);
v___x_4945_ = lean_ptr_addr(v_fst_4913_);
v___x_4946_ = lean_usize_dec_eq(v___x_4944_, v___x_4945_);
if (v___x_4946_ == 0)
{
lean_object* v___x_4948_; uint8_t v_isShared_4949_; uint8_t v_isSharedCheck_4956_; 
v_isSharedCheck_4956_ = !lean_is_exclusive(v_code_4874_);
if (v_isSharedCheck_4956_ == 0)
{
lean_object* v_unused_4957_; lean_object* v_unused_4958_; 
v_unused_4957_ = lean_ctor_get(v_code_4874_, 1);
lean_dec(v_unused_4957_);
v_unused_4958_ = lean_ctor_get(v_code_4874_, 0);
lean_dec(v_unused_4958_);
v___x_4948_ = v_code_4874_;
v_isShared_4949_ = v_isSharedCheck_4956_;
goto v_resetjp_4947_;
}
else
{
lean_dec(v_code_4874_);
v___x_4948_ = lean_box(0);
v_isShared_4949_ = v_isSharedCheck_4956_;
goto v_resetjp_4947_;
}
v_resetjp_4947_:
{
lean_object* v___x_4951_; 
if (v_isShared_4949_ == 0)
{
lean_ctor_set(v___x_4948_, 1, v_a_4925_);
lean_ctor_set(v___x_4948_, 0, v_fst_4913_);
v___x_4951_ = v___x_4948_;
goto v_reusejp_4950_;
}
else
{
lean_object* v_reuseFailAlloc_4955_; 
v_reuseFailAlloc_4955_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4955_, 0, v_fst_4913_);
lean_ctor_set(v_reuseFailAlloc_4955_, 1, v_a_4925_);
v___x_4951_ = v_reuseFailAlloc_4955_;
goto v_reusejp_4950_;
}
v_reusejp_4950_:
{
lean_object* v___x_4953_; 
if (v_isShared_4928_ == 0)
{
lean_ctor_set(v___x_4927_, 0, v___x_4951_);
v___x_4953_ = v___x_4927_;
goto v_reusejp_4952_;
}
else
{
lean_object* v_reuseFailAlloc_4954_; 
v_reuseFailAlloc_4954_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4954_, 0, v___x_4951_);
v___x_4953_ = v_reuseFailAlloc_4954_;
goto v_reusejp_4952_;
}
v_reusejp_4952_:
{
return v___x_4953_;
}
}
}
}
else
{
lean_object* v___x_4960_; 
lean_dec(v_a_4925_);
lean_dec_ref(v_fst_4913_);
if (v_isShared_4928_ == 0)
{
lean_ctor_set(v___x_4927_, 0, v_code_4874_);
v___x_4960_ = v___x_4927_;
goto v_reusejp_4959_;
}
else
{
lean_object* v_reuseFailAlloc_4961_; 
v_reuseFailAlloc_4961_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4961_, 0, v_code_4874_);
v___x_4960_ = v_reuseFailAlloc_4961_;
goto v_reusejp_4959_;
}
v_reusejp_4959_:
{
return v___x_4960_;
}
}
}
}
}
else
{
lean_dec_ref(v_fst_4913_);
lean_dec_ref_known(v_code_4874_, 2);
return v___x_4924_;
}
}
}
case 3:
{
lean_object* v_fvarId_5015_; lean_object* v_args_5016_; lean_object* v_jpLiveVarMap_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; 
v_fvarId_5015_ = lean_ctor_get(v_code_4874_, 0);
v_args_5016_ = lean_ctor_get(v_code_4874_, 1);
lean_inc_ref(v_args_5016_);
v_jpLiveVarMap_5017_ = lean_ctor_get(v_a_4875_, 4);
v___x_5018_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(v_jpLiveVarMap_5017_, v_fvarId_5015_);
v___x_5019_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_5018_, v_a_4875_);
if (lean_ptr_tag(v___x_5019_) == 0)
{
lean_object* v_a_5020_; lean_object* v___x_5021_; lean_object* v___x_5022_; uint8_t v___x_5023_; lean_object* v___x_5024_; 
v_a_5020_ = lean_ctor_get(v___x_5019_, 0);
lean_inc(v_a_5020_);
lean_dec_ref_known(v___x_5019_, 1);
v___x_5021_ = lean_st_ref_take(v_a_4876_);
lean_dec(v___x_5021_);
v___x_5022_ = lean_st_ref_put(v_a_4876_, v_a_5020_);
v___x_5023_ = 1;
v___x_5024_ = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_5023_, v_fvarId_5015_, v_a_4878_);
if (lean_ptr_tag(v___x_5024_) == 0)
{
lean_object* v_a_5025_; lean_object* v___y_5027_; 
v_a_5025_ = lean_ctor_get(v___x_5024_, 0);
lean_inc(v_a_5025_);
lean_dec_ref_known(v___x_5024_, 1);
if (!lean_is_scalar(v_a_5025_))
{
lean_object* v_val_5050_; 
v_val_5050_ = lean_ctor_get(v_a_5025_, 0);
lean_inc(v_val_5050_);
lean_dec_ref_known(v_a_5025_, 1);
v___y_5027_ = v_val_5050_;
goto v___jp_5026_;
}
else
{
lean_object* v___x_5048_; lean_object* v___x_5049_; 
v___x_5048_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11);
v___x_5049_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5(v___x_5048_);
v___y_5027_ = v___x_5049_;
goto v___jp_5026_;
}
v___jp_5026_:
{
lean_object* v_params_5028_; lean_object* v___x_5029_; 
v_params_5028_ = lean_ctor_get(v___y_5027_, 2);
lean_inc_ref(v_params_5028_);
lean_dec_ref(v___y_5027_);
v___x_5029_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_5016_, v_params_5028_, v_code_4874_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
if (lean_ptr_tag(v___x_5029_) == 0)
{
lean_object* v_a_5030_; lean_object* v___x_5031_; 
v_a_5030_ = lean_ctor_get(v___x_5029_, 0);
lean_inc(v_a_5030_);
lean_dec_ref_known(v___x_5029_, 1);
v___x_5031_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_5016_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
lean_dec_ref(v_args_5016_);
if (lean_ptr_tag(v___x_5031_) == 0)
{
lean_object* v___x_5033_; uint8_t v_isShared_5034_; uint8_t v_isSharedCheck_5038_; 
v_isSharedCheck_5038_ = !lean_is_exclusive(v___x_5031_);
if (v_isSharedCheck_5038_ == 0)
{
lean_object* v_unused_5039_; 
v_unused_5039_ = lean_ctor_get(v___x_5031_, 0);
lean_dec(v_unused_5039_);
v___x_5033_ = v___x_5031_;
v_isShared_5034_ = v_isSharedCheck_5038_;
goto v_resetjp_5032_;
}
else
{
lean_dec(v___x_5031_);
v___x_5033_ = lean_box(0);
v_isShared_5034_ = v_isSharedCheck_5038_;
goto v_resetjp_5032_;
}
v_resetjp_5032_:
{
lean_object* v___x_5036_; 
if (v_isShared_5034_ == 0)
{
lean_ctor_set(v___x_5033_, 0, v_a_5030_);
v___x_5036_ = v___x_5033_;
goto v_reusejp_5035_;
}
else
{
lean_object* v_reuseFailAlloc_5037_; 
v_reuseFailAlloc_5037_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5037_, 0, v_a_5030_);
v___x_5036_ = v_reuseFailAlloc_5037_;
goto v_reusejp_5035_;
}
v_reusejp_5035_:
{
return v___x_5036_;
}
}
}
else
{
lean_object* v_a_5040_; lean_object* v___x_5042_; uint8_t v_isShared_5043_; uint8_t v_isSharedCheck_5047_; 
lean_dec(v_a_5030_);
v_a_5040_ = lean_ctor_get(v___x_5031_, 0);
v_isSharedCheck_5047_ = !lean_is_exclusive(v___x_5031_);
if (v_isSharedCheck_5047_ == 0)
{
v___x_5042_ = v___x_5031_;
v_isShared_5043_ = v_isSharedCheck_5047_;
goto v_resetjp_5041_;
}
else
{
lean_inc(v_a_5040_);
lean_dec(v___x_5031_);
v___x_5042_ = lean_box(0);
v_isShared_5043_ = v_isSharedCheck_5047_;
goto v_resetjp_5041_;
}
v_resetjp_5041_:
{
lean_object* v___x_5045_; 
if (v_isShared_5043_ == 0)
{
v___x_5045_ = v___x_5042_;
goto v_reusejp_5044_;
}
else
{
lean_object* v_reuseFailAlloc_5046_; 
v_reuseFailAlloc_5046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5046_, 0, v_a_5040_);
v___x_5045_ = v_reuseFailAlloc_5046_;
goto v_reusejp_5044_;
}
v_reusejp_5044_:
{
return v___x_5045_;
}
}
}
}
else
{
lean_dec_ref(v_args_5016_);
return v___x_5029_;
}
}
}
else
{
lean_object* v_a_5051_; lean_object* v___x_5053_; uint8_t v_isShared_5054_; uint8_t v_isSharedCheck_5058_; 
lean_dec_ref(v_args_5016_);
lean_dec_ref_known(v_code_4874_, 2);
v_a_5051_ = lean_ctor_get(v___x_5024_, 0);
v_isSharedCheck_5058_ = !lean_is_exclusive(v___x_5024_);
if (v_isSharedCheck_5058_ == 0)
{
v___x_5053_ = v___x_5024_;
v_isShared_5054_ = v_isSharedCheck_5058_;
goto v_resetjp_5052_;
}
else
{
lean_inc(v_a_5051_);
lean_dec(v___x_5024_);
v___x_5053_ = lean_box(0);
v_isShared_5054_ = v_isSharedCheck_5058_;
goto v_resetjp_5052_;
}
v_resetjp_5052_:
{
lean_object* v___x_5056_; 
if (v_isShared_5054_ == 0)
{
v___x_5056_ = v___x_5053_;
goto v_reusejp_5055_;
}
else
{
lean_object* v_reuseFailAlloc_5057_; 
v_reuseFailAlloc_5057_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5057_, 0, v_a_5051_);
v___x_5056_ = v_reuseFailAlloc_5057_;
goto v_reusejp_5055_;
}
v_reusejp_5055_:
{
return v___x_5056_;
}
}
}
}
else
{
lean_object* v_a_5059_; lean_object* v___x_5061_; uint8_t v_isShared_5062_; uint8_t v_isSharedCheck_5066_; 
lean_dec_ref(v_args_5016_);
lean_dec_ref_known(v_code_4874_, 2);
v_a_5059_ = lean_ctor_get(v___x_5019_, 0);
v_isSharedCheck_5066_ = !lean_is_exclusive(v___x_5019_);
if (v_isSharedCheck_5066_ == 0)
{
v___x_5061_ = v___x_5019_;
v_isShared_5062_ = v_isSharedCheck_5066_;
goto v_resetjp_5060_;
}
else
{
lean_inc(v_a_5059_);
lean_dec(v___x_5019_);
v___x_5061_ = lean_box(0);
v_isShared_5062_ = v_isSharedCheck_5066_;
goto v_resetjp_5060_;
}
v_resetjp_5060_:
{
lean_object* v___x_5064_; 
if (v_isShared_5062_ == 0)
{
v___x_5064_ = v___x_5061_;
goto v_reusejp_5063_;
}
else
{
lean_object* v_reuseFailAlloc_5065_; 
v_reuseFailAlloc_5065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5065_, 0, v_a_5059_);
v___x_5064_ = v_reuseFailAlloc_5065_;
goto v_reusejp_5063_;
}
v_reusejp_5063_:
{
return v___x_5064_;
}
}
}
}
case 4:
{
lean_object* v_cases_5067_; lean_object* v_typeName_5068_; lean_object* v_resultType_5069_; lean_object* v_discr_5070_; lean_object* v_alts_5071_; size_t v_sz_5072_; size_t v___x_5073_; lean_object* v___x_5074_; 
v_cases_5067_ = lean_ctor_get(v_code_4874_, 0);
v_typeName_5068_ = lean_ctor_get(v_cases_5067_, 0);
v_resultType_5069_ = lean_ctor_get(v_cases_5067_, 1);
v_discr_5070_ = lean_ctor_get(v_cases_5067_, 2);
v_alts_5071_ = lean_ctor_get(v_cases_5067_, 3);
v_sz_5072_ = lean_array_size(v_alts_5071_);
v___x_5073_ = ((size_t)0ULL);
lean_inc_ref(v_alts_5071_);
lean_inc_ref(v_cases_5067_);
v___x_5074_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(v_cases_5067_, v_sz_5072_, v___x_5073_, v_alts_5071_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
if (lean_ptr_tag(v___x_5074_) == 0)
{
lean_object* v_a_5075_; lean_object* v___y_5077_; lean_object* v___x_5122_; lean_object* v___x_5123_; lean_object* v___x_5124_; uint8_t v___x_5125_; 
v_a_5075_ = lean_ctor_get(v___x_5074_, 0);
lean_inc(v_a_5075_);
lean_dec_ref_known(v___x_5074_, 1);
v___x_5122_ = lean_unsigned_to_nat(0u);
v___x_5123_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5124_ = lean_array_get_size(v_a_5075_);
v___x_5125_ = lean_nat_dec_lt(v___x_5122_, v___x_5124_);
if (v___x_5125_ == 0)
{
v___y_5077_ = v___x_5123_;
goto v___jp_5076_;
}
else
{
size_t v___x_5126_; lean_object* v___x_5127_; 
v___x_5126_ = lean_usize_of_nat(v___x_5124_);
v___x_5127_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(v_a_5075_, v___x_5073_, v___x_5126_, v___x_5123_);
v___y_5077_ = v___x_5127_;
goto v___jp_5076_;
}
v___jp_5076_:
{
lean_object* v___x_5078_; lean_object* v___x_5079_; lean_object* v___x_5080_; 
v___x_5078_ = lean_st_ref_take(v_a_4876_);
lean_dec(v___x_5078_);
v___x_5079_ = lean_st_ref_put(v_a_4876_, v___y_5077_);
lean_inc(v_discr_5070_);
v___x_5080_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_discr_5070_, v_a_4875_, v_a_4876_);
if (lean_ptr_tag(v___x_5080_) == 0)
{
size_t v_sz_5081_; lean_object* v___x_5082_; 
lean_dec_ref_known(v___x_5080_, 1);
v_sz_5081_ = lean_array_size(v_a_5075_);
lean_inc(v_discr_5070_);
v___x_5082_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(v_discr_5070_, v_sz_5081_, v___x_5073_, v_a_5075_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
if (lean_ptr_tag(v___x_5082_) == 0)
{
lean_object* v_a_5083_; lean_object* v___x_5085_; uint8_t v_isShared_5086_; uint8_t v_isSharedCheck_5105_; 
v_a_5083_ = lean_ctor_get(v___x_5082_, 0);
v_isSharedCheck_5105_ = !lean_is_exclusive(v___x_5082_);
if (v_isSharedCheck_5105_ == 0)
{
v___x_5085_ = v___x_5082_;
v_isShared_5086_ = v_isSharedCheck_5105_;
goto v_resetjp_5084_;
}
else
{
lean_inc(v_a_5083_);
lean_dec(v___x_5082_);
v___x_5085_ = lean_box(0);
v_isShared_5086_ = v_isSharedCheck_5105_;
goto v_resetjp_5084_;
}
v_resetjp_5084_:
{
size_t v___x_5087_; size_t v___x_5088_; uint8_t v___x_5089_; 
v___x_5087_ = lean_ptr_addr(v_alts_5071_);
v___x_5088_ = lean_ptr_addr(v_a_5083_);
v___x_5089_ = lean_usize_dec_eq(v___x_5087_, v___x_5088_);
if (v___x_5089_ == 0)
{
lean_object* v___x_5091_; uint8_t v_isShared_5092_; uint8_t v_isSharedCheck_5100_; 
lean_inc(v_discr_5070_);
lean_inc_ref(v_resultType_5069_);
lean_inc(v_typeName_5068_);
v_isSharedCheck_5100_ = !lean_is_exclusive(v_code_4874_);
if (v_isSharedCheck_5100_ == 0)
{
lean_object* v_unused_5101_; 
v_unused_5101_ = lean_ctor_get(v_code_4874_, 0);
lean_dec(v_unused_5101_);
v___x_5091_ = v_code_4874_;
v_isShared_5092_ = v_isSharedCheck_5100_;
goto v_resetjp_5090_;
}
else
{
lean_dec(v_code_4874_);
v___x_5091_ = lean_box(0);
v_isShared_5092_ = v_isSharedCheck_5100_;
goto v_resetjp_5090_;
}
v_resetjp_5090_:
{
lean_object* v___x_5093_; lean_object* v___x_5095_; 
v___x_5093_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5093_, 0, v_typeName_5068_);
lean_ctor_set(v___x_5093_, 1, v_resultType_5069_);
lean_ctor_set(v___x_5093_, 2, v_discr_5070_);
lean_ctor_set(v___x_5093_, 3, v_a_5083_);
if (v_isShared_5092_ == 0)
{
lean_ctor_set(v___x_5091_, 0, v___x_5093_);
v___x_5095_ = v___x_5091_;
goto v_reusejp_5094_;
}
else
{
lean_object* v_reuseFailAlloc_5099_; 
v_reuseFailAlloc_5099_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5099_, 0, v___x_5093_);
v___x_5095_ = v_reuseFailAlloc_5099_;
goto v_reusejp_5094_;
}
v_reusejp_5094_:
{
lean_object* v___x_5097_; 
if (v_isShared_5086_ == 0)
{
lean_ctor_set(v___x_5085_, 0, v___x_5095_);
v___x_5097_ = v___x_5085_;
goto v_reusejp_5096_;
}
else
{
lean_object* v_reuseFailAlloc_5098_; 
v_reuseFailAlloc_5098_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5098_, 0, v___x_5095_);
v___x_5097_ = v_reuseFailAlloc_5098_;
goto v_reusejp_5096_;
}
v_reusejp_5096_:
{
return v___x_5097_;
}
}
}
}
else
{
lean_object* v___x_5103_; 
lean_dec(v_a_5083_);
if (v_isShared_5086_ == 0)
{
lean_ctor_set(v___x_5085_, 0, v_code_4874_);
v___x_5103_ = v___x_5085_;
goto v_reusejp_5102_;
}
else
{
lean_object* v_reuseFailAlloc_5104_; 
v_reuseFailAlloc_5104_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5104_, 0, v_code_4874_);
v___x_5103_ = v_reuseFailAlloc_5104_;
goto v_reusejp_5102_;
}
v_reusejp_5102_:
{
return v___x_5103_;
}
}
}
}
else
{
lean_object* v_a_5106_; lean_object* v___x_5108_; uint8_t v_isShared_5109_; uint8_t v_isSharedCheck_5113_; 
lean_dec_ref_known(v_code_4874_, 1);
v_a_5106_ = lean_ctor_get(v___x_5082_, 0);
v_isSharedCheck_5113_ = !lean_is_exclusive(v___x_5082_);
if (v_isSharedCheck_5113_ == 0)
{
v___x_5108_ = v___x_5082_;
v_isShared_5109_ = v_isSharedCheck_5113_;
goto v_resetjp_5107_;
}
else
{
lean_inc(v_a_5106_);
lean_dec(v___x_5082_);
v___x_5108_ = lean_box(0);
v_isShared_5109_ = v_isSharedCheck_5113_;
goto v_resetjp_5107_;
}
v_resetjp_5107_:
{
lean_object* v___x_5111_; 
if (v_isShared_5109_ == 0)
{
v___x_5111_ = v___x_5108_;
goto v_reusejp_5110_;
}
else
{
lean_object* v_reuseFailAlloc_5112_; 
v_reuseFailAlloc_5112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5112_, 0, v_a_5106_);
v___x_5111_ = v_reuseFailAlloc_5112_;
goto v_reusejp_5110_;
}
v_reusejp_5110_:
{
return v___x_5111_;
}
}
}
}
else
{
lean_object* v_a_5114_; lean_object* v___x_5116_; uint8_t v_isShared_5117_; uint8_t v_isSharedCheck_5121_; 
lean_dec(v_a_5075_);
lean_dec_ref_known(v_code_4874_, 1);
v_a_5114_ = lean_ctor_get(v___x_5080_, 0);
v_isSharedCheck_5121_ = !lean_is_exclusive(v___x_5080_);
if (v_isSharedCheck_5121_ == 0)
{
v___x_5116_ = v___x_5080_;
v_isShared_5117_ = v_isSharedCheck_5121_;
goto v_resetjp_5115_;
}
else
{
lean_inc(v_a_5114_);
lean_dec(v___x_5080_);
v___x_5116_ = lean_box(0);
v_isShared_5117_ = v_isSharedCheck_5121_;
goto v_resetjp_5115_;
}
v_resetjp_5115_:
{
lean_object* v___x_5119_; 
if (v_isShared_5117_ == 0)
{
v___x_5119_ = v___x_5116_;
goto v_reusejp_5118_;
}
else
{
lean_object* v_reuseFailAlloc_5120_; 
v_reuseFailAlloc_5120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5120_, 0, v_a_5114_);
v___x_5119_ = v_reuseFailAlloc_5120_;
goto v_reusejp_5118_;
}
v_reusejp_5118_:
{
return v___x_5119_;
}
}
}
}
}
else
{
lean_object* v_a_5128_; lean_object* v___x_5130_; uint8_t v_isShared_5131_; uint8_t v_isSharedCheck_5135_; 
lean_dec_ref_known(v_code_4874_, 1);
v_a_5128_ = lean_ctor_get(v___x_5074_, 0);
v_isSharedCheck_5135_ = !lean_is_exclusive(v___x_5074_);
if (v_isSharedCheck_5135_ == 0)
{
v___x_5130_ = v___x_5074_;
v_isShared_5131_ = v_isSharedCheck_5135_;
goto v_resetjp_5129_;
}
else
{
lean_inc(v_a_5128_);
lean_dec(v___x_5074_);
v___x_5130_ = lean_box(0);
v_isShared_5131_ = v_isSharedCheck_5135_;
goto v_resetjp_5129_;
}
v_resetjp_5129_:
{
lean_object* v___x_5133_; 
if (v_isShared_5131_ == 0)
{
v___x_5133_ = v___x_5130_;
goto v_reusejp_5132_;
}
else
{
lean_object* v_reuseFailAlloc_5134_; 
v_reuseFailAlloc_5134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5134_, 0, v_a_5128_);
v___x_5133_ = v_reuseFailAlloc_5134_;
goto v_reusejp_5132_;
}
v_reusejp_5132_:
{
return v___x_5133_;
}
}
}
}
case 5:
{
lean_object* v_fvarId_5136_; lean_object* v___x_5137_; lean_object* v___x_5138_; 
v_fvarId_5136_ = lean_ctor_get(v_code_4874_, 0);
v___x_5137_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5138_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_5137_, v_a_4875_);
if (lean_ptr_tag(v___x_5138_) == 0)
{
lean_object* v_a_5139_; lean_object* v___x_5140_; lean_object* v___x_5141_; lean_object* v_varMap_5142_; lean_object* v___x_5143_; lean_object* v___x_5144_; 
v_a_5139_ = lean_ctor_get(v___x_5138_, 0);
lean_inc(v_a_5139_);
lean_dec_ref_known(v___x_5138_, 1);
v___x_5140_ = lean_st_ref_take(v_a_4876_);
lean_dec(v___x_5140_);
v___x_5141_ = lean_st_ref_put(v_a_4876_, v_a_5139_);
v_varMap_5142_ = lean_ctor_get(v_a_4875_, 3);
v___x_5143_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_5142_, v_fvarId_5136_);
lean_inc(v_fvarId_5136_);
v___x_5144_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_5136_, v_a_4875_, v_a_4876_);
if (lean_ptr_tag(v___x_5144_) == 0)
{
lean_object* v___x_5146_; uint8_t v_isShared_5147_; uint8_t v_isSharedCheck_5168_; 
v_isSharedCheck_5168_ = !lean_is_exclusive(v___x_5144_);
if (v_isSharedCheck_5168_ == 0)
{
lean_object* v_unused_5169_; 
v_unused_5169_ = lean_ctor_get(v___x_5144_, 0);
lean_dec(v_unused_5169_);
v___x_5146_ = v___x_5144_;
v_isShared_5147_ = v_isSharedCheck_5168_;
goto v_resetjp_5145_;
}
else
{
lean_dec(v___x_5144_);
v___x_5146_ = lean_box(0);
v_isShared_5147_ = v_isSharedCheck_5168_;
goto v_resetjp_5145_;
}
v_resetjp_5145_:
{
lean_object* v___x_5148_; uint8_t v_isPossibleRef_5149_; 
v___x_5148_ = lean_st_ref_get(v_a_4876_);
v_isPossibleRef_5149_ = lean_ctor_get_uint8(v___x_5143_, sizeof(void*)*2);
if (v_isPossibleRef_5149_ == 0)
{
lean_object* v___x_5151_; 
lean_dec(v___x_5148_);
lean_dec_ref(v___x_5143_);
if (v_isShared_5147_ == 0)
{
lean_ctor_set(v___x_5146_, 0, v_code_4874_);
v___x_5151_ = v___x_5146_;
goto v_reusejp_5150_;
}
else
{
lean_object* v_reuseFailAlloc_5152_; 
v_reuseFailAlloc_5152_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5152_, 0, v_code_4874_);
v___x_5151_ = v_reuseFailAlloc_5152_;
goto v_reusejp_5150_;
}
v_reusejp_5150_:
{
return v___x_5151_;
}
}
else
{
uint8_t v_isDefiniteRef_5153_; uint8_t v_persistent_5154_; lean_object* v_borrows_5155_; uint8_t v___x_5156_; 
v_isDefiniteRef_5153_ = lean_ctor_get_uint8(v___x_5143_, sizeof(void*)*2 + 1);
v_persistent_5154_ = lean_ctor_get_uint8(v___x_5143_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_5143_);
v_borrows_5155_ = lean_ctor_get(v___x_5148_, 1);
lean_inc_ref(v_borrows_5155_);
lean_dec(v___x_5148_);
v___x_5156_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_5155_, v_fvarId_5136_);
lean_dec_ref(v_borrows_5155_);
if (v___x_5156_ == 0)
{
lean_object* v___x_5158_; 
if (v_isShared_5147_ == 0)
{
lean_ctor_set(v___x_5146_, 0, v_code_4874_);
v___x_5158_ = v___x_5146_;
goto v_reusejp_5157_;
}
else
{
lean_object* v_reuseFailAlloc_5159_; 
v_reuseFailAlloc_5159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5159_, 0, v_code_4874_);
v___x_5158_ = v_reuseFailAlloc_5159_;
goto v_reusejp_5157_;
}
v_reusejp_5157_:
{
return v___x_5158_;
}
}
else
{
lean_object* v___x_5160_; uint8_t v___y_5162_; 
lean_inc(v_fvarId_5136_);
v___x_5160_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_5153_ == 0)
{
v___y_5162_ = v___x_5156_;
goto v___jp_5161_;
}
else
{
uint8_t v___x_5167_; 
v___x_5167_ = 0;
v___y_5162_ = v___x_5167_;
goto v___jp_5161_;
}
v___jp_5161_:
{
lean_object* v___x_5163_; lean_object* v___x_5165_; 
v___x_5163_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_5163_, 0, v_fvarId_5136_);
lean_ctor_set(v___x_5163_, 1, v___x_5160_);
lean_ctor_set(v___x_5163_, 2, v_code_4874_);
lean_ctor_set_uint8(v___x_5163_, sizeof(void*)*3, v___y_5162_);
lean_ctor_set_uint8(v___x_5163_, sizeof(void*)*3 + 1, v_persistent_5154_);
if (v_isShared_5147_ == 0)
{
lean_ctor_set(v___x_5146_, 0, v___x_5163_);
v___x_5165_ = v___x_5146_;
goto v_reusejp_5164_;
}
else
{
lean_object* v_reuseFailAlloc_5166_; 
v_reuseFailAlloc_5166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5166_, 0, v___x_5163_);
v___x_5165_ = v_reuseFailAlloc_5166_;
goto v_reusejp_5164_;
}
v_reusejp_5164_:
{
return v___x_5165_;
}
}
}
}
}
}
else
{
lean_object* v_a_5170_; lean_object* v___x_5172_; uint8_t v_isShared_5173_; uint8_t v_isSharedCheck_5177_; 
lean_dec_ref(v___x_5143_);
lean_dec_ref_known(v_code_4874_, 1);
v_a_5170_ = lean_ctor_get(v___x_5144_, 0);
v_isSharedCheck_5177_ = !lean_is_exclusive(v___x_5144_);
if (v_isSharedCheck_5177_ == 0)
{
v___x_5172_ = v___x_5144_;
v_isShared_5173_ = v_isSharedCheck_5177_;
goto v_resetjp_5171_;
}
else
{
lean_inc(v_a_5170_);
lean_dec(v___x_5144_);
v___x_5172_ = lean_box(0);
v_isShared_5173_ = v_isSharedCheck_5177_;
goto v_resetjp_5171_;
}
v_resetjp_5171_:
{
lean_object* v___x_5175_; 
if (v_isShared_5173_ == 0)
{
v___x_5175_ = v___x_5172_;
goto v_reusejp_5174_;
}
else
{
lean_object* v_reuseFailAlloc_5176_; 
v_reuseFailAlloc_5176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5176_, 0, v_a_5170_);
v___x_5175_ = v_reuseFailAlloc_5176_;
goto v_reusejp_5174_;
}
v_reusejp_5174_:
{
return v___x_5175_;
}
}
}
}
else
{
lean_object* v_a_5178_; lean_object* v___x_5180_; uint8_t v_isShared_5181_; uint8_t v_isSharedCheck_5185_; 
lean_dec_ref_known(v_code_4874_, 1);
v_a_5178_ = lean_ctor_get(v___x_5138_, 0);
v_isSharedCheck_5185_ = !lean_is_exclusive(v___x_5138_);
if (v_isSharedCheck_5185_ == 0)
{
v___x_5180_ = v___x_5138_;
v_isShared_5181_ = v_isSharedCheck_5185_;
goto v_resetjp_5179_;
}
else
{
lean_inc(v_a_5178_);
lean_dec(v___x_5138_);
v___x_5180_ = lean_box(0);
v_isShared_5181_ = v_isSharedCheck_5185_;
goto v_resetjp_5179_;
}
v_resetjp_5179_:
{
lean_object* v___x_5183_; 
if (v_isShared_5181_ == 0)
{
v___x_5183_ = v___x_5180_;
goto v_reusejp_5182_;
}
else
{
lean_object* v_reuseFailAlloc_5184_; 
v_reuseFailAlloc_5184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5184_, 0, v_a_5178_);
v___x_5183_ = v_reuseFailAlloc_5184_;
goto v_reusejp_5182_;
}
v_reusejp_5182_:
{
return v___x_5183_;
}
}
}
}
case 6:
{
lean_object* v___x_5186_; lean_object* v___x_5187_; 
v___x_5186_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5187_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_5186_, v_a_4875_);
if (lean_ptr_tag(v___x_5187_) == 0)
{
lean_object* v_a_5188_; lean_object* v___x_5190_; uint8_t v_isShared_5191_; uint8_t v_isSharedCheck_5197_; 
v_a_5188_ = lean_ctor_get(v___x_5187_, 0);
v_isSharedCheck_5197_ = !lean_is_exclusive(v___x_5187_);
if (v_isSharedCheck_5197_ == 0)
{
v___x_5190_ = v___x_5187_;
v_isShared_5191_ = v_isSharedCheck_5197_;
goto v_resetjp_5189_;
}
else
{
lean_inc(v_a_5188_);
lean_dec(v___x_5187_);
v___x_5190_ = lean_box(0);
v_isShared_5191_ = v_isSharedCheck_5197_;
goto v_resetjp_5189_;
}
v_resetjp_5189_:
{
lean_object* v___x_5192_; lean_object* v___x_5193_; lean_object* v___x_5195_; 
v___x_5192_ = lean_st_ref_take(v_a_4876_);
lean_dec(v___x_5192_);
v___x_5193_ = lean_st_ref_put(v_a_4876_, v_a_5188_);
if (v_isShared_5191_ == 0)
{
lean_ctor_set(v___x_5190_, 0, v_code_4874_);
v___x_5195_ = v___x_5190_;
goto v_reusejp_5194_;
}
else
{
lean_object* v_reuseFailAlloc_5196_; 
v_reuseFailAlloc_5196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5196_, 0, v_code_4874_);
v___x_5195_ = v_reuseFailAlloc_5196_;
goto v_reusejp_5194_;
}
v_reusejp_5194_:
{
return v___x_5195_;
}
}
}
else
{
lean_object* v_a_5198_; lean_object* v___x_5200_; uint8_t v_isShared_5201_; uint8_t v_isSharedCheck_5205_; 
lean_dec_ref_known(v_code_4874_, 1);
v_a_5198_ = lean_ctor_get(v___x_5187_, 0);
v_isSharedCheck_5205_ = !lean_is_exclusive(v___x_5187_);
if (v_isSharedCheck_5205_ == 0)
{
v___x_5200_ = v___x_5187_;
v_isShared_5201_ = v_isSharedCheck_5205_;
goto v_resetjp_5199_;
}
else
{
lean_inc(v_a_5198_);
lean_dec(v___x_5187_);
v___x_5200_ = lean_box(0);
v_isShared_5201_ = v_isSharedCheck_5205_;
goto v_resetjp_5199_;
}
v_resetjp_5199_:
{
lean_object* v___x_5203_; 
if (v_isShared_5201_ == 0)
{
v___x_5203_ = v___x_5200_;
goto v_reusejp_5202_;
}
else
{
lean_object* v_reuseFailAlloc_5204_; 
v_reuseFailAlloc_5204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5204_, 0, v_a_5198_);
v___x_5203_ = v_reuseFailAlloc_5204_;
goto v_reusejp_5202_;
}
v_reusejp_5202_:
{
return v___x_5203_;
}
}
}
}
case 8:
{
lean_object* v_fvarId_5206_; lean_object* v_i_5207_; lean_object* v_y_5208_; lean_object* v_k_5209_; lean_object* v___x_5210_; 
v_fvarId_5206_ = lean_ctor_get(v_code_4874_, 0);
v_i_5207_ = lean_ctor_get(v_code_4874_, 1);
v_y_5208_ = lean_ctor_get(v_code_4874_, 2);
v_k_5209_ = lean_ctor_get(v_code_4874_, 3);
lean_inc_ref(v_k_5209_);
v___x_5210_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_5209_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
if (lean_ptr_tag(v___x_5210_) == 0)
{
lean_object* v_a_5211_; lean_object* v___x_5212_; 
v_a_5211_ = lean_ctor_get(v___x_5210_, 0);
lean_inc(v_a_5211_);
lean_dec_ref_known(v___x_5210_, 1);
lean_inc(v_fvarId_5206_);
v___x_5212_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_5206_, v_a_4875_, v_a_4876_);
if (lean_ptr_tag(v___x_5212_) == 0)
{
lean_object* v___x_5214_; uint8_t v_isShared_5215_; uint8_t v_isSharedCheck_5236_; 
v_isSharedCheck_5236_ = !lean_is_exclusive(v___x_5212_);
if (v_isSharedCheck_5236_ == 0)
{
lean_object* v_unused_5237_; 
v_unused_5237_ = lean_ctor_get(v___x_5212_, 0);
lean_dec(v_unused_5237_);
v___x_5214_ = v___x_5212_;
v_isShared_5215_ = v_isSharedCheck_5236_;
goto v_resetjp_5213_;
}
else
{
lean_dec(v___x_5212_);
v___x_5214_ = lean_box(0);
v_isShared_5215_ = v_isSharedCheck_5236_;
goto v_resetjp_5213_;
}
v_resetjp_5213_:
{
size_t v___x_5216_; size_t v___x_5217_; uint8_t v___x_5218_; 
v___x_5216_ = lean_ptr_addr(v_k_5209_);
v___x_5217_ = lean_ptr_addr(v_a_5211_);
v___x_5218_ = lean_usize_dec_eq(v___x_5216_, v___x_5217_);
if (v___x_5218_ == 0)
{
lean_object* v___x_5220_; uint8_t v_isShared_5221_; uint8_t v_isSharedCheck_5228_; 
lean_inc(v_y_5208_);
lean_inc(v_i_5207_);
lean_inc(v_fvarId_5206_);
v_isSharedCheck_5228_ = !lean_is_exclusive(v_code_4874_);
if (v_isSharedCheck_5228_ == 0)
{
lean_object* v_unused_5229_; lean_object* v_unused_5230_; lean_object* v_unused_5231_; lean_object* v_unused_5232_; 
v_unused_5229_ = lean_ctor_get(v_code_4874_, 3);
lean_dec(v_unused_5229_);
v_unused_5230_ = lean_ctor_get(v_code_4874_, 2);
lean_dec(v_unused_5230_);
v_unused_5231_ = lean_ctor_get(v_code_4874_, 1);
lean_dec(v_unused_5231_);
v_unused_5232_ = lean_ctor_get(v_code_4874_, 0);
lean_dec(v_unused_5232_);
v___x_5220_ = v_code_4874_;
v_isShared_5221_ = v_isSharedCheck_5228_;
goto v_resetjp_5219_;
}
else
{
lean_dec(v_code_4874_);
v___x_5220_ = lean_box(0);
v_isShared_5221_ = v_isSharedCheck_5228_;
goto v_resetjp_5219_;
}
v_resetjp_5219_:
{
lean_object* v___x_5223_; 
if (v_isShared_5221_ == 0)
{
lean_ctor_set(v___x_5220_, 3, v_a_5211_);
v___x_5223_ = v___x_5220_;
goto v_reusejp_5222_;
}
else
{
lean_object* v_reuseFailAlloc_5227_; 
v_reuseFailAlloc_5227_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5227_, 0, v_fvarId_5206_);
lean_ctor_set(v_reuseFailAlloc_5227_, 1, v_i_5207_);
lean_ctor_set(v_reuseFailAlloc_5227_, 2, v_y_5208_);
lean_ctor_set(v_reuseFailAlloc_5227_, 3, v_a_5211_);
v___x_5223_ = v_reuseFailAlloc_5227_;
goto v_reusejp_5222_;
}
v_reusejp_5222_:
{
lean_object* v___x_5225_; 
if (v_isShared_5215_ == 0)
{
lean_ctor_set(v___x_5214_, 0, v___x_5223_);
v___x_5225_ = v___x_5214_;
goto v_reusejp_5224_;
}
else
{
lean_object* v_reuseFailAlloc_5226_; 
v_reuseFailAlloc_5226_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5226_, 0, v___x_5223_);
v___x_5225_ = v_reuseFailAlloc_5226_;
goto v_reusejp_5224_;
}
v_reusejp_5224_:
{
return v___x_5225_;
}
}
}
}
else
{
lean_object* v___x_5234_; 
lean_dec(v_a_5211_);
if (v_isShared_5215_ == 0)
{
lean_ctor_set(v___x_5214_, 0, v_code_4874_);
v___x_5234_ = v___x_5214_;
goto v_reusejp_5233_;
}
else
{
lean_object* v_reuseFailAlloc_5235_; 
v_reuseFailAlloc_5235_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5235_, 0, v_code_4874_);
v___x_5234_ = v_reuseFailAlloc_5235_;
goto v_reusejp_5233_;
}
v_reusejp_5233_:
{
return v___x_5234_;
}
}
}
}
else
{
lean_object* v_a_5238_; lean_object* v___x_5240_; uint8_t v_isShared_5241_; uint8_t v_isSharedCheck_5245_; 
lean_dec(v_a_5211_);
lean_dec_ref_known(v_code_4874_, 4);
v_a_5238_ = lean_ctor_get(v___x_5212_, 0);
v_isSharedCheck_5245_ = !lean_is_exclusive(v___x_5212_);
if (v_isSharedCheck_5245_ == 0)
{
v___x_5240_ = v___x_5212_;
v_isShared_5241_ = v_isSharedCheck_5245_;
goto v_resetjp_5239_;
}
else
{
lean_inc(v_a_5238_);
lean_dec(v___x_5212_);
v___x_5240_ = lean_box(0);
v_isShared_5241_ = v_isSharedCheck_5245_;
goto v_resetjp_5239_;
}
v_resetjp_5239_:
{
lean_object* v___x_5243_; 
if (v_isShared_5241_ == 0)
{
v___x_5243_ = v___x_5240_;
goto v_reusejp_5242_;
}
else
{
lean_object* v_reuseFailAlloc_5244_; 
v_reuseFailAlloc_5244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5244_, 0, v_a_5238_);
v___x_5243_ = v_reuseFailAlloc_5244_;
goto v_reusejp_5242_;
}
v_reusejp_5242_:
{
return v___x_5243_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_4874_, 4);
return v___x_5210_;
}
}
case 9:
{
lean_object* v_fvarId_5246_; lean_object* v_i_5247_; lean_object* v_offset_5248_; lean_object* v_y_5249_; lean_object* v_ty_5250_; lean_object* v_k_5251_; lean_object* v___x_5252_; 
v_fvarId_5246_ = lean_ctor_get(v_code_4874_, 0);
v_i_5247_ = lean_ctor_get(v_code_4874_, 1);
v_offset_5248_ = lean_ctor_get(v_code_4874_, 2);
v_y_5249_ = lean_ctor_get(v_code_4874_, 3);
v_ty_5250_ = lean_ctor_get(v_code_4874_, 4);
v_k_5251_ = lean_ctor_get(v_code_4874_, 5);
lean_inc_ref(v_k_5251_);
v___x_5252_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_5251_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
if (lean_ptr_tag(v___x_5252_) == 0)
{
lean_object* v_a_5253_; lean_object* v___x_5254_; 
v_a_5253_ = lean_ctor_get(v___x_5252_, 0);
lean_inc(v_a_5253_);
lean_dec_ref_known(v___x_5252_, 1);
lean_inc(v_fvarId_5246_);
v___x_5254_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_5246_, v_a_4875_, v_a_4876_);
if (lean_ptr_tag(v___x_5254_) == 0)
{
lean_object* v___x_5256_; uint8_t v_isShared_5257_; uint8_t v_isSharedCheck_5280_; 
v_isSharedCheck_5280_ = !lean_is_exclusive(v___x_5254_);
if (v_isSharedCheck_5280_ == 0)
{
lean_object* v_unused_5281_; 
v_unused_5281_ = lean_ctor_get(v___x_5254_, 0);
lean_dec(v_unused_5281_);
v___x_5256_ = v___x_5254_;
v_isShared_5257_ = v_isSharedCheck_5280_;
goto v_resetjp_5255_;
}
else
{
lean_dec(v___x_5254_);
v___x_5256_ = lean_box(0);
v_isShared_5257_ = v_isSharedCheck_5280_;
goto v_resetjp_5255_;
}
v_resetjp_5255_:
{
size_t v___x_5258_; size_t v___x_5259_; uint8_t v___x_5260_; 
v___x_5258_ = lean_ptr_addr(v_k_5251_);
v___x_5259_ = lean_ptr_addr(v_a_5253_);
v___x_5260_ = lean_usize_dec_eq(v___x_5258_, v___x_5259_);
if (v___x_5260_ == 0)
{
lean_object* v___x_5262_; uint8_t v_isShared_5263_; uint8_t v_isSharedCheck_5270_; 
lean_inc_ref(v_ty_5250_);
lean_inc(v_y_5249_);
lean_inc(v_offset_5248_);
lean_inc(v_i_5247_);
lean_inc(v_fvarId_5246_);
v_isSharedCheck_5270_ = !lean_is_exclusive(v_code_4874_);
if (v_isSharedCheck_5270_ == 0)
{
lean_object* v_unused_5271_; lean_object* v_unused_5272_; lean_object* v_unused_5273_; lean_object* v_unused_5274_; lean_object* v_unused_5275_; lean_object* v_unused_5276_; 
v_unused_5271_ = lean_ctor_get(v_code_4874_, 5);
lean_dec(v_unused_5271_);
v_unused_5272_ = lean_ctor_get(v_code_4874_, 4);
lean_dec(v_unused_5272_);
v_unused_5273_ = lean_ctor_get(v_code_4874_, 3);
lean_dec(v_unused_5273_);
v_unused_5274_ = lean_ctor_get(v_code_4874_, 2);
lean_dec(v_unused_5274_);
v_unused_5275_ = lean_ctor_get(v_code_4874_, 1);
lean_dec(v_unused_5275_);
v_unused_5276_ = lean_ctor_get(v_code_4874_, 0);
lean_dec(v_unused_5276_);
v___x_5262_ = v_code_4874_;
v_isShared_5263_ = v_isSharedCheck_5270_;
goto v_resetjp_5261_;
}
else
{
lean_dec(v_code_4874_);
v___x_5262_ = lean_box(0);
v_isShared_5263_ = v_isSharedCheck_5270_;
goto v_resetjp_5261_;
}
v_resetjp_5261_:
{
lean_object* v___x_5265_; 
if (v_isShared_5263_ == 0)
{
lean_ctor_set(v___x_5262_, 5, v_a_5253_);
v___x_5265_ = v___x_5262_;
goto v_reusejp_5264_;
}
else
{
lean_object* v_reuseFailAlloc_5269_; 
v_reuseFailAlloc_5269_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5269_, 0, v_fvarId_5246_);
lean_ctor_set(v_reuseFailAlloc_5269_, 1, v_i_5247_);
lean_ctor_set(v_reuseFailAlloc_5269_, 2, v_offset_5248_);
lean_ctor_set(v_reuseFailAlloc_5269_, 3, v_y_5249_);
lean_ctor_set(v_reuseFailAlloc_5269_, 4, v_ty_5250_);
lean_ctor_set(v_reuseFailAlloc_5269_, 5, v_a_5253_);
v___x_5265_ = v_reuseFailAlloc_5269_;
goto v_reusejp_5264_;
}
v_reusejp_5264_:
{
lean_object* v___x_5267_; 
if (v_isShared_5257_ == 0)
{
lean_ctor_set(v___x_5256_, 0, v___x_5265_);
v___x_5267_ = v___x_5256_;
goto v_reusejp_5266_;
}
else
{
lean_object* v_reuseFailAlloc_5268_; 
v_reuseFailAlloc_5268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5268_, 0, v___x_5265_);
v___x_5267_ = v_reuseFailAlloc_5268_;
goto v_reusejp_5266_;
}
v_reusejp_5266_:
{
return v___x_5267_;
}
}
}
}
else
{
lean_object* v___x_5278_; 
lean_dec(v_a_5253_);
if (v_isShared_5257_ == 0)
{
lean_ctor_set(v___x_5256_, 0, v_code_4874_);
v___x_5278_ = v___x_5256_;
goto v_reusejp_5277_;
}
else
{
lean_object* v_reuseFailAlloc_5279_; 
v_reuseFailAlloc_5279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5279_, 0, v_code_4874_);
v___x_5278_ = v_reuseFailAlloc_5279_;
goto v_reusejp_5277_;
}
v_reusejp_5277_:
{
return v___x_5278_;
}
}
}
}
else
{
lean_object* v_a_5282_; lean_object* v___x_5284_; uint8_t v_isShared_5285_; uint8_t v_isSharedCheck_5289_; 
lean_dec(v_a_5253_);
lean_dec_ref_known(v_code_4874_, 6);
v_a_5282_ = lean_ctor_get(v___x_5254_, 0);
v_isSharedCheck_5289_ = !lean_is_exclusive(v___x_5254_);
if (v_isSharedCheck_5289_ == 0)
{
v___x_5284_ = v___x_5254_;
v_isShared_5285_ = v_isSharedCheck_5289_;
goto v_resetjp_5283_;
}
else
{
lean_inc(v_a_5282_);
lean_dec(v___x_5254_);
v___x_5284_ = lean_box(0);
v_isShared_5285_ = v_isSharedCheck_5289_;
goto v_resetjp_5283_;
}
v_resetjp_5283_:
{
lean_object* v___x_5287_; 
if (v_isShared_5285_ == 0)
{
v___x_5287_ = v___x_5284_;
goto v_reusejp_5286_;
}
else
{
lean_object* v_reuseFailAlloc_5288_; 
v_reuseFailAlloc_5288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5288_, 0, v_a_5282_);
v___x_5287_ = v_reuseFailAlloc_5288_;
goto v_reusejp_5286_;
}
v_reusejp_5286_:
{
return v___x_5287_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_4874_, 6);
return v___x_5252_;
}
}
case 14:
{
lean_object* v_results_5290_; lean_object* v_fn_5291_; lean_object* v_args_5292_; lean_object* v_k_5293_; lean_object* v___y_5295_; lean_object* v___y_5296_; lean_object* v___x_5316_; lean_object* v___x_5317_; uint8_t v___x_5318_; 
v_results_5290_ = lean_ctor_get(v_code_4874_, 0);
v_fn_5291_ = lean_ctor_get(v_code_4874_, 1);
v_args_5292_ = lean_ctor_get(v_code_4874_, 2);
lean_inc_ref(v_args_5292_);
v_k_5293_ = lean_ctor_get(v_code_4874_, 3);
v___x_5316_ = lean_unsigned_to_nat(0u);
v___x_5317_ = lean_array_get_size(v_results_5290_);
v___x_5318_ = lean_nat_dec_lt(v___x_5316_, v___x_5317_);
if (v___x_5318_ == 0)
{
lean_object* v___x_5319_; 
lean_inc_ref(v_k_5293_);
v___x_5319_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_5293_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
if (lean_ptr_tag(v___x_5319_) == 0)
{
lean_object* v_a_5320_; lean_object* v___x_5321_; 
v_a_5320_ = lean_ctor_get(v___x_5319_, 0);
lean_inc(v_a_5320_);
lean_dec_ref_known(v___x_5319_, 1);
v___x_5321_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_results_5290_, v_a_5320_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
if (lean_ptr_tag(v___x_5321_) == 0)
{
lean_object* v_a_5322_; lean_object* v___x_5323_; 
v_a_5322_ = lean_ctor_get(v___x_5321_, 0);
lean_inc(v_a_5322_);
lean_dec_ref_known(v___x_5321_, 1);
lean_inc(v_fn_5291_);
v___x_5323_ = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_5291_, v_a_4880_);
if (lean_ptr_tag(v___x_5323_) == 0)
{
lean_object* v_a_5324_; lean_object* v___y_5326_; 
v_a_5324_ = lean_ctor_get(v___x_5323_, 0);
lean_inc(v_a_5324_);
lean_dec_ref_known(v___x_5323_, 1);
if (!lean_is_scalar(v_a_5324_))
{
lean_object* v_val_5346_; 
v_val_5346_ = lean_ctor_get(v_a_5324_, 0);
lean_inc(v_val_5346_);
lean_dec_ref_known(v_a_5324_, 1);
v___y_5326_ = v_val_5346_;
goto v___jp_5325_;
}
else
{
lean_object* v___x_5344_; lean_object* v___x_5345_; 
v___x_5344_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11);
v___x_5345_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1(v___x_5344_);
v___y_5326_ = v___x_5345_;
goto v___jp_5325_;
}
v___jp_5325_:
{
lean_object* v_params_5327_; lean_object* v___x_5328_; 
v_params_5327_ = lean_ctor_get(v___y_5326_, 3);
lean_inc_ref_n(v_params_5327_, 2);
lean_dec_ref(v___y_5326_);
v___x_5328_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(v_args_5292_, v_params_5327_, v_a_5322_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
if (lean_ptr_tag(v___x_5328_) == 0)
{
lean_object* v_a_5329_; size_t v___x_5330_; size_t v___x_5331_; uint8_t v___x_5332_; 
v_a_5329_ = lean_ctor_get(v___x_5328_, 0);
lean_inc(v_a_5329_);
lean_dec_ref_known(v___x_5328_, 1);
v___x_5330_ = lean_ptr_addr(v_k_5293_);
v___x_5331_ = lean_ptr_addr(v_a_5329_);
v___x_5332_ = lean_usize_dec_eq(v___x_5330_, v___x_5331_);
if (v___x_5332_ == 0)
{
lean_object* v___x_5334_; uint8_t v_isShared_5335_; uint8_t v_isSharedCheck_5339_; 
lean_inc(v_fn_5291_);
lean_inc_ref(v_results_5290_);
v_isSharedCheck_5339_ = !lean_is_exclusive(v_code_4874_);
if (v_isSharedCheck_5339_ == 0)
{
lean_object* v_unused_5340_; lean_object* v_unused_5341_; lean_object* v_unused_5342_; lean_object* v_unused_5343_; 
v_unused_5340_ = lean_ctor_get(v_code_4874_, 3);
lean_dec(v_unused_5340_);
v_unused_5341_ = lean_ctor_get(v_code_4874_, 2);
lean_dec(v_unused_5341_);
v_unused_5342_ = lean_ctor_get(v_code_4874_, 1);
lean_dec(v_unused_5342_);
v_unused_5343_ = lean_ctor_get(v_code_4874_, 0);
lean_dec(v_unused_5343_);
v___x_5334_ = v_code_4874_;
v_isShared_5335_ = v_isSharedCheck_5339_;
goto v_resetjp_5333_;
}
else
{
lean_dec(v_code_4874_);
v___x_5334_ = lean_box(0);
v_isShared_5335_ = v_isSharedCheck_5339_;
goto v_resetjp_5333_;
}
v_resetjp_5333_:
{
lean_object* v___x_5337_; 
lean_inc_ref(v_args_5292_);
if (v_isShared_5335_ == 0)
{
lean_ctor_set(v___x_5334_, 3, v_a_5329_);
v___x_5337_ = v___x_5334_;
goto v_reusejp_5336_;
}
else
{
lean_object* v_reuseFailAlloc_5338_; 
v_reuseFailAlloc_5338_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5338_, 0, v_results_5290_);
lean_ctor_set(v_reuseFailAlloc_5338_, 1, v_fn_5291_);
lean_ctor_set(v_reuseFailAlloc_5338_, 2, v_args_5292_);
lean_ctor_set(v_reuseFailAlloc_5338_, 3, v_a_5329_);
v___x_5337_ = v_reuseFailAlloc_5338_;
goto v_reusejp_5336_;
}
v_reusejp_5336_:
{
v___y_5295_ = v_params_5327_;
v___y_5296_ = v___x_5337_;
goto v___jp_5294_;
}
}
}
else
{
lean_dec(v_a_5329_);
v___y_5295_ = v_params_5327_;
v___y_5296_ = v_code_4874_;
goto v___jp_5294_;
}
}
else
{
lean_dec_ref(v_params_5327_);
lean_dec_ref(v_args_5292_);
lean_dec_ref_known(v_code_4874_, 4);
return v___x_5328_;
}
}
}
else
{
lean_object* v_a_5347_; lean_object* v___x_5349_; uint8_t v_isShared_5350_; uint8_t v_isSharedCheck_5354_; 
lean_dec(v_a_5322_);
lean_dec_ref(v_args_5292_);
lean_dec_ref_known(v_code_4874_, 4);
v_a_5347_ = lean_ctor_get(v___x_5323_, 0);
v_isSharedCheck_5354_ = !lean_is_exclusive(v___x_5323_);
if (v_isSharedCheck_5354_ == 0)
{
v___x_5349_ = v___x_5323_;
v_isShared_5350_ = v_isSharedCheck_5354_;
goto v_resetjp_5348_;
}
else
{
lean_inc(v_a_5347_);
lean_dec(v___x_5323_);
v___x_5349_ = lean_box(0);
v_isShared_5350_ = v_isSharedCheck_5354_;
goto v_resetjp_5348_;
}
v_resetjp_5348_:
{
lean_object* v___x_5352_; 
if (v_isShared_5350_ == 0)
{
v___x_5352_ = v___x_5349_;
goto v_reusejp_5351_;
}
else
{
lean_object* v_reuseFailAlloc_5353_; 
v_reuseFailAlloc_5353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5353_, 0, v_a_5347_);
v___x_5352_ = v_reuseFailAlloc_5353_;
goto v_reusejp_5351_;
}
v_reusejp_5351_:
{
return v___x_5352_;
}
}
}
}
else
{
lean_dec_ref(v_args_5292_);
lean_dec_ref_known(v_code_4874_, 4);
return v___x_5321_;
}
}
else
{
lean_dec_ref(v_args_5292_);
lean_dec_ref_known(v_code_4874_, 4);
return v___x_5319_;
}
}
else
{
size_t v___x_5355_; size_t v___x_5356_; lean_object* v___x_5357_; lean_object* v___y_5359_; lean_object* v___y_5360_; lean_object* v___x_5380_; 
v___x_5355_ = ((size_t)0ULL);
v___x_5356_ = lean_usize_of_nat(v___x_5317_);
lean_inc_ref(v_a_4875_);
v___x_5357_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_results_5290_, v___x_5355_, v___x_5356_, v_a_4875_);
lean_inc_ref(v_k_5293_);
v___x_5380_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_5293_, v___x_5357_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
if (lean_ptr_tag(v___x_5380_) == 0)
{
lean_object* v_a_5381_; lean_object* v___x_5382_; 
v_a_5381_ = lean_ctor_get(v___x_5380_, 0);
lean_inc(v_a_5381_);
lean_dec_ref_known(v___x_5380_, 1);
v___x_5382_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_results_5290_, v_a_5381_, v___x_5357_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
if (lean_ptr_tag(v___x_5382_) == 0)
{
lean_object* v_a_5383_; lean_object* v___x_5384_; 
v_a_5383_ = lean_ctor_get(v___x_5382_, 0);
lean_inc(v_a_5383_);
lean_dec_ref_known(v___x_5382_, 1);
lean_inc(v_fn_5291_);
v___x_5384_ = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_5291_, v_a_4880_);
if (lean_ptr_tag(v___x_5384_) == 0)
{
lean_object* v_a_5385_; lean_object* v___y_5387_; 
v_a_5385_ = lean_ctor_get(v___x_5384_, 0);
lean_inc(v_a_5385_);
lean_dec_ref_known(v___x_5384_, 1);
if (!lean_is_scalar(v_a_5385_))
{
lean_object* v_val_5407_; 
v_val_5407_ = lean_ctor_get(v_a_5385_, 0);
lean_inc(v_val_5407_);
lean_dec_ref_known(v_a_5385_, 1);
v___y_5387_ = v_val_5407_;
goto v___jp_5386_;
}
else
{
lean_object* v___x_5405_; lean_object* v___x_5406_; 
v___x_5405_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11);
v___x_5406_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1(v___x_5405_);
v___y_5387_ = v___x_5406_;
goto v___jp_5386_;
}
v___jp_5386_:
{
lean_object* v_params_5388_; lean_object* v___x_5389_; 
v_params_5388_ = lean_ctor_get(v___y_5387_, 3);
lean_inc_ref_n(v_params_5388_, 2);
lean_dec_ref(v___y_5387_);
v___x_5389_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(v_args_5292_, v_params_5388_, v_a_5383_, v___x_5357_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
if (lean_ptr_tag(v___x_5389_) == 0)
{
lean_object* v_a_5390_; size_t v___x_5391_; size_t v___x_5392_; uint8_t v___x_5393_; 
v_a_5390_ = lean_ctor_get(v___x_5389_, 0);
lean_inc(v_a_5390_);
lean_dec_ref_known(v___x_5389_, 1);
v___x_5391_ = lean_ptr_addr(v_k_5293_);
v___x_5392_ = lean_ptr_addr(v_a_5390_);
v___x_5393_ = lean_usize_dec_eq(v___x_5391_, v___x_5392_);
if (v___x_5393_ == 0)
{
lean_object* v___x_5395_; uint8_t v_isShared_5396_; uint8_t v_isSharedCheck_5400_; 
lean_inc(v_fn_5291_);
lean_inc_ref(v_results_5290_);
v_isSharedCheck_5400_ = !lean_is_exclusive(v_code_4874_);
if (v_isSharedCheck_5400_ == 0)
{
lean_object* v_unused_5401_; lean_object* v_unused_5402_; lean_object* v_unused_5403_; lean_object* v_unused_5404_; 
v_unused_5401_ = lean_ctor_get(v_code_4874_, 3);
lean_dec(v_unused_5401_);
v_unused_5402_ = lean_ctor_get(v_code_4874_, 2);
lean_dec(v_unused_5402_);
v_unused_5403_ = lean_ctor_get(v_code_4874_, 1);
lean_dec(v_unused_5403_);
v_unused_5404_ = lean_ctor_get(v_code_4874_, 0);
lean_dec(v_unused_5404_);
v___x_5395_ = v_code_4874_;
v_isShared_5396_ = v_isSharedCheck_5400_;
goto v_resetjp_5394_;
}
else
{
lean_dec(v_code_4874_);
v___x_5395_ = lean_box(0);
v_isShared_5396_ = v_isSharedCheck_5400_;
goto v_resetjp_5394_;
}
v_resetjp_5394_:
{
lean_object* v___x_5398_; 
lean_inc_ref(v_args_5292_);
if (v_isShared_5396_ == 0)
{
lean_ctor_set(v___x_5395_, 3, v_a_5390_);
v___x_5398_ = v___x_5395_;
goto v_reusejp_5397_;
}
else
{
lean_object* v_reuseFailAlloc_5399_; 
v_reuseFailAlloc_5399_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5399_, 0, v_results_5290_);
lean_ctor_set(v_reuseFailAlloc_5399_, 1, v_fn_5291_);
lean_ctor_set(v_reuseFailAlloc_5399_, 2, v_args_5292_);
lean_ctor_set(v_reuseFailAlloc_5399_, 3, v_a_5390_);
v___x_5398_ = v_reuseFailAlloc_5399_;
goto v_reusejp_5397_;
}
v_reusejp_5397_:
{
v___y_5359_ = v_params_5388_;
v___y_5360_ = v___x_5398_;
goto v___jp_5358_;
}
}
}
else
{
lean_dec(v_a_5390_);
v___y_5359_ = v_params_5388_;
v___y_5360_ = v_code_4874_;
goto v___jp_5358_;
}
}
else
{
lean_dec_ref(v_params_5388_);
lean_dec_ref(v___x_5357_);
lean_dec_ref(v_args_5292_);
lean_dec_ref_known(v_code_4874_, 4);
return v___x_5389_;
}
}
}
else
{
lean_object* v_a_5408_; lean_object* v___x_5410_; uint8_t v_isShared_5411_; uint8_t v_isSharedCheck_5415_; 
lean_dec(v_a_5383_);
lean_dec_ref(v___x_5357_);
lean_dec_ref(v_args_5292_);
lean_dec_ref_known(v_code_4874_, 4);
v_a_5408_ = lean_ctor_get(v___x_5384_, 0);
v_isSharedCheck_5415_ = !lean_is_exclusive(v___x_5384_);
if (v_isSharedCheck_5415_ == 0)
{
v___x_5410_ = v___x_5384_;
v_isShared_5411_ = v_isSharedCheck_5415_;
goto v_resetjp_5409_;
}
else
{
lean_inc(v_a_5408_);
lean_dec(v___x_5384_);
v___x_5410_ = lean_box(0);
v_isShared_5411_ = v_isSharedCheck_5415_;
goto v_resetjp_5409_;
}
v_resetjp_5409_:
{
lean_object* v___x_5413_; 
if (v_isShared_5411_ == 0)
{
v___x_5413_ = v___x_5410_;
goto v_reusejp_5412_;
}
else
{
lean_object* v_reuseFailAlloc_5414_; 
v_reuseFailAlloc_5414_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5414_, 0, v_a_5408_);
v___x_5413_ = v_reuseFailAlloc_5414_;
goto v_reusejp_5412_;
}
v_reusejp_5412_:
{
return v___x_5413_;
}
}
}
}
else
{
lean_dec_ref(v___x_5357_);
lean_dec_ref(v_args_5292_);
lean_dec_ref_known(v_code_4874_, 4);
return v___x_5382_;
}
}
else
{
lean_dec_ref(v___x_5357_);
lean_dec_ref(v_args_5292_);
lean_dec_ref_known(v_code_4874_, 4);
return v___x_5380_;
}
v___jp_5358_:
{
lean_object* v___x_5361_; 
v___x_5361_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_5292_, v___y_5359_, v___y_5360_, v___x_5357_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
if (lean_ptr_tag(v___x_5361_) == 0)
{
lean_object* v_a_5362_; lean_object* v___x_5363_; 
v_a_5362_ = lean_ctor_get(v___x_5361_, 0);
lean_inc(v_a_5362_);
lean_dec_ref_known(v___x_5361_, 1);
v___x_5363_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_5292_, v___x_5357_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
lean_dec_ref(v___x_5357_);
lean_dec_ref(v_args_5292_);
if (lean_ptr_tag(v___x_5363_) == 0)
{
lean_object* v___x_5365_; uint8_t v_isShared_5366_; uint8_t v_isSharedCheck_5370_; 
v_isSharedCheck_5370_ = !lean_is_exclusive(v___x_5363_);
if (v_isSharedCheck_5370_ == 0)
{
lean_object* v_unused_5371_; 
v_unused_5371_ = lean_ctor_get(v___x_5363_, 0);
lean_dec(v_unused_5371_);
v___x_5365_ = v___x_5363_;
v_isShared_5366_ = v_isSharedCheck_5370_;
goto v_resetjp_5364_;
}
else
{
lean_dec(v___x_5363_);
v___x_5365_ = lean_box(0);
v_isShared_5366_ = v_isSharedCheck_5370_;
goto v_resetjp_5364_;
}
v_resetjp_5364_:
{
lean_object* v___x_5368_; 
if (v_isShared_5366_ == 0)
{
lean_ctor_set(v___x_5365_, 0, v_a_5362_);
v___x_5368_ = v___x_5365_;
goto v_reusejp_5367_;
}
else
{
lean_object* v_reuseFailAlloc_5369_; 
v_reuseFailAlloc_5369_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5369_, 0, v_a_5362_);
v___x_5368_ = v_reuseFailAlloc_5369_;
goto v_reusejp_5367_;
}
v_reusejp_5367_:
{
return v___x_5368_;
}
}
}
else
{
lean_object* v_a_5372_; lean_object* v___x_5374_; uint8_t v_isShared_5375_; uint8_t v_isSharedCheck_5379_; 
lean_dec(v_a_5362_);
v_a_5372_ = lean_ctor_get(v___x_5363_, 0);
v_isSharedCheck_5379_ = !lean_is_exclusive(v___x_5363_);
if (v_isSharedCheck_5379_ == 0)
{
v___x_5374_ = v___x_5363_;
v_isShared_5375_ = v_isSharedCheck_5379_;
goto v_resetjp_5373_;
}
else
{
lean_inc(v_a_5372_);
lean_dec(v___x_5363_);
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
else
{
lean_dec_ref(v___x_5357_);
lean_dec_ref(v_args_5292_);
return v___x_5361_;
}
}
}
v___jp_5294_:
{
lean_object* v___x_5297_; 
v___x_5297_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_5292_, v___y_5295_, v___y_5296_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
if (lean_ptr_tag(v___x_5297_) == 0)
{
lean_object* v_a_5298_; lean_object* v___x_5299_; 
v_a_5298_ = lean_ctor_get(v___x_5297_, 0);
lean_inc(v_a_5298_);
lean_dec_ref_known(v___x_5297_, 1);
v___x_5299_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_5292_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
lean_dec_ref(v_args_5292_);
if (lean_ptr_tag(v___x_5299_) == 0)
{
lean_object* v___x_5301_; uint8_t v_isShared_5302_; uint8_t v_isSharedCheck_5306_; 
v_isSharedCheck_5306_ = !lean_is_exclusive(v___x_5299_);
if (v_isSharedCheck_5306_ == 0)
{
lean_object* v_unused_5307_; 
v_unused_5307_ = lean_ctor_get(v___x_5299_, 0);
lean_dec(v_unused_5307_);
v___x_5301_ = v___x_5299_;
v_isShared_5302_ = v_isSharedCheck_5306_;
goto v_resetjp_5300_;
}
else
{
lean_dec(v___x_5299_);
v___x_5301_ = lean_box(0);
v_isShared_5302_ = v_isSharedCheck_5306_;
goto v_resetjp_5300_;
}
v_resetjp_5300_:
{
lean_object* v___x_5304_; 
if (v_isShared_5302_ == 0)
{
lean_ctor_set(v___x_5301_, 0, v_a_5298_);
v___x_5304_ = v___x_5301_;
goto v_reusejp_5303_;
}
else
{
lean_object* v_reuseFailAlloc_5305_; 
v_reuseFailAlloc_5305_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5305_, 0, v_a_5298_);
v___x_5304_ = v_reuseFailAlloc_5305_;
goto v_reusejp_5303_;
}
v_reusejp_5303_:
{
return v___x_5304_;
}
}
}
else
{
lean_object* v_a_5308_; lean_object* v___x_5310_; uint8_t v_isShared_5311_; uint8_t v_isSharedCheck_5315_; 
lean_dec(v_a_5298_);
v_a_5308_ = lean_ctor_get(v___x_5299_, 0);
v_isSharedCheck_5315_ = !lean_is_exclusive(v___x_5299_);
if (v_isSharedCheck_5315_ == 0)
{
v___x_5310_ = v___x_5299_;
v_isShared_5311_ = v_isSharedCheck_5315_;
goto v_resetjp_5309_;
}
else
{
lean_inc(v_a_5308_);
lean_dec(v___x_5299_);
v___x_5310_ = lean_box(0);
v_isShared_5311_ = v_isSharedCheck_5315_;
goto v_resetjp_5309_;
}
v_resetjp_5309_:
{
lean_object* v___x_5313_; 
if (v_isShared_5311_ == 0)
{
v___x_5313_ = v___x_5310_;
goto v_reusejp_5312_;
}
else
{
lean_object* v_reuseFailAlloc_5314_; 
v_reuseFailAlloc_5314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5314_, 0, v_a_5308_);
v___x_5313_ = v_reuseFailAlloc_5314_;
goto v_reusejp_5312_;
}
v_reusejp_5312_:
{
return v___x_5313_;
}
}
}
}
else
{
lean_dec_ref(v_args_5292_);
return v___x_5297_;
}
}
}
case 15:
{
lean_object* v_args_5416_; lean_object* v___x_5417_; lean_object* v___x_5418_; 
v_args_5416_ = lean_ctor_get(v_code_4874_, 0);
lean_inc_ref(v_args_5416_);
v___x_5417_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5418_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_5417_, v_a_4875_);
if (lean_ptr_tag(v___x_5418_) == 0)
{
lean_object* v_a_5419_; lean_object* v___x_5420_; lean_object* v___x_5421_; lean_object* v___x_5422_; 
v_a_5419_ = lean_ctor_get(v___x_5418_, 0);
lean_inc(v_a_5419_);
lean_dec_ref_known(v___x_5418_, 1);
v___x_5420_ = lean_st_ref_take(v_a_4876_);
lean_dec(v___x_5420_);
v___x_5421_ = lean_st_ref_put(v_a_4876_, v_a_5419_);
v___x_5422_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_5416_, v_code_4874_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
if (lean_ptr_tag(v___x_5422_) == 0)
{
lean_object* v_a_5423_; lean_object* v___x_5424_; 
v_a_5423_ = lean_ctor_get(v___x_5422_, 0);
lean_inc(v_a_5423_);
lean_dec_ref_known(v___x_5422_, 1);
v___x_5424_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_5416_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
lean_dec_ref(v_args_5416_);
if (lean_ptr_tag(v___x_5424_) == 0)
{
lean_object* v___x_5426_; uint8_t v_isShared_5427_; uint8_t v_isSharedCheck_5431_; 
v_isSharedCheck_5431_ = !lean_is_exclusive(v___x_5424_);
if (v_isSharedCheck_5431_ == 0)
{
lean_object* v_unused_5432_; 
v_unused_5432_ = lean_ctor_get(v___x_5424_, 0);
lean_dec(v_unused_5432_);
v___x_5426_ = v___x_5424_;
v_isShared_5427_ = v_isSharedCheck_5431_;
goto v_resetjp_5425_;
}
else
{
lean_dec(v___x_5424_);
v___x_5426_ = lean_box(0);
v_isShared_5427_ = v_isSharedCheck_5431_;
goto v_resetjp_5425_;
}
v_resetjp_5425_:
{
lean_object* v___x_5429_; 
if (v_isShared_5427_ == 0)
{
lean_ctor_set(v___x_5426_, 0, v_a_5423_);
v___x_5429_ = v___x_5426_;
goto v_reusejp_5428_;
}
else
{
lean_object* v_reuseFailAlloc_5430_; 
v_reuseFailAlloc_5430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5430_, 0, v_a_5423_);
v___x_5429_ = v_reuseFailAlloc_5430_;
goto v_reusejp_5428_;
}
v_reusejp_5428_:
{
return v___x_5429_;
}
}
}
else
{
lean_object* v_a_5433_; lean_object* v___x_5435_; uint8_t v_isShared_5436_; uint8_t v_isSharedCheck_5440_; 
lean_dec(v_a_5423_);
v_a_5433_ = lean_ctor_get(v___x_5424_, 0);
v_isSharedCheck_5440_ = !lean_is_exclusive(v___x_5424_);
if (v_isSharedCheck_5440_ == 0)
{
v___x_5435_ = v___x_5424_;
v_isShared_5436_ = v_isSharedCheck_5440_;
goto v_resetjp_5434_;
}
else
{
lean_inc(v_a_5433_);
lean_dec(v___x_5424_);
v___x_5435_ = lean_box(0);
v_isShared_5436_ = v_isSharedCheck_5440_;
goto v_resetjp_5434_;
}
v_resetjp_5434_:
{
lean_object* v___x_5438_; 
if (v_isShared_5436_ == 0)
{
v___x_5438_ = v___x_5435_;
goto v_reusejp_5437_;
}
else
{
lean_object* v_reuseFailAlloc_5439_; 
v_reuseFailAlloc_5439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5439_, 0, v_a_5433_);
v___x_5438_ = v_reuseFailAlloc_5439_;
goto v_reusejp_5437_;
}
v_reusejp_5437_:
{
return v___x_5438_;
}
}
}
}
else
{
lean_dec_ref(v_args_5416_);
return v___x_5422_;
}
}
else
{
lean_object* v_a_5441_; lean_object* v___x_5443_; uint8_t v_isShared_5444_; uint8_t v_isSharedCheck_5448_; 
lean_dec_ref_known(v_code_4874_, 1);
lean_dec_ref(v_args_5416_);
v_a_5441_ = lean_ctor_get(v___x_5418_, 0);
v_isSharedCheck_5448_ = !lean_is_exclusive(v___x_5418_);
if (v_isSharedCheck_5448_ == 0)
{
v___x_5443_ = v___x_5418_;
v_isShared_5444_ = v_isSharedCheck_5448_;
goto v_resetjp_5442_;
}
else
{
lean_inc(v_a_5441_);
lean_dec(v___x_5418_);
v___x_5443_ = lean_box(0);
v_isShared_5444_ = v_isSharedCheck_5448_;
goto v_resetjp_5442_;
}
v_resetjp_5442_:
{
lean_object* v___x_5446_; 
if (v_isShared_5444_ == 0)
{
v___x_5446_ = v___x_5443_;
goto v_reusejp_5445_;
}
else
{
lean_object* v_reuseFailAlloc_5447_; 
v_reuseFailAlloc_5447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5447_, 0, v_a_5441_);
v___x_5446_ = v_reuseFailAlloc_5447_;
goto v_reusejp_5445_;
}
v_reusejp_5445_:
{
return v___x_5446_;
}
}
}
}
default: 
{
lean_object* v___x_5449_; lean_object* v___x_5450_; 
lean_dec_ref(v_code_4874_);
v___x_5449_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1);
v___x_5450_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(v___x_5449_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_);
return v___x_5450_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(lean_object* v_cases_5451_, size_t v_sz_5452_, size_t v_i_5453_, lean_object* v_bs_5454_, lean_object* v___y_5455_, lean_object* v___y_5456_, lean_object* v___y_5457_, lean_object* v___y_5458_, lean_object* v___y_5459_, lean_object* v___y_5460_){
_start:
{
uint8_t v___x_5462_; 
v___x_5462_ = lean_usize_dec_lt(v_i_5453_, v_sz_5452_);
if (v___x_5462_ == 0)
{
lean_object* v___x_5463_; 
lean_dec_ref(v_cases_5451_);
v___x_5463_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5463_, 0, v_bs_5454_);
return v___x_5463_;
}
else
{
lean_object* v_v_5464_; lean_object* v___x_5465_; lean_object* v_bs_x27_5466_; lean_object* v___x_5467_; lean_object* v_a_5469_; lean_object* v___x_5478_; lean_object* v___x_5479_; lean_object* v___x_5480_; 
v_v_5464_ = lean_array_uget(v_bs_5454_, v_i_5453_);
v___x_5465_ = lean_unsigned_to_nat(0u);
v_bs_x27_5466_ = lean_array_uset(v_bs_5454_, v_i_5453_, v___x_5465_);
v___x_5467_ = lean_st_ref_get(v___y_5456_);
v___x_5478_ = lean_st_ref_take(v___y_5456_);
lean_dec(v___x_5478_);
v___x_5479_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5480_ = lean_st_ref_put(v___y_5456_, v___x_5479_);
if (lean_obj_tag(v_v_5464_) == 1)
{
lean_object* v_info_5481_; lean_object* v_code_5482_; lean_object* v_discr_5483_; lean_object* v_resetTargets_5484_; lean_object* v_unconditionalBorrows_5485_; lean_object* v_derivedValMap_5486_; lean_object* v_varMap_5487_; lean_object* v_jpLiveVarMap_5488_; lean_object* v_idx_5489_; lean_object* v___y_5491_; lean_object* v___x_5506_; 
v_info_5481_ = lean_ctor_get(v_v_5464_, 0);
v_code_5482_ = lean_ctor_get(v_v_5464_, 1);
v_discr_5483_ = lean_ctor_get(v_cases_5451_, 2);
v_resetTargets_5484_ = lean_ctor_get(v___y_5455_, 0);
v_unconditionalBorrows_5485_ = lean_ctor_get(v___y_5455_, 1);
v_derivedValMap_5486_ = lean_ctor_get(v___y_5455_, 2);
v_varMap_5487_ = lean_ctor_get(v___y_5455_, 3);
v_jpLiveVarMap_5488_ = lean_ctor_get(v___y_5455_, 4);
v_idx_5489_ = lean_ctor_get(v___y_5455_, 5);
v___x_5506_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_varMap_5487_, v_discr_5483_);
if (!lean_is_scalar(v___x_5506_))
{
lean_object* v_val_5507_; lean_object* v___x_5509_; uint8_t v_isShared_5510_; uint8_t v_isSharedCheck_5528_; 
v_val_5507_ = lean_ctor_get(v___x_5506_, 0);
v_isSharedCheck_5528_ = !lean_is_exclusive(v___x_5506_);
if (v_isSharedCheck_5528_ == 0)
{
v___x_5509_ = v___x_5506_;
v_isShared_5510_ = v_isSharedCheck_5528_;
goto v_resetjp_5508_;
}
else
{
lean_inc(v_val_5507_);
lean_dec(v___x_5506_);
v___x_5509_ = lean_box(0);
v_isShared_5510_ = v_isSharedCheck_5528_;
goto v_resetjp_5508_;
}
v_resetjp_5508_:
{
uint8_t v_persistent_5511_; lean_object* v___x_5513_; uint8_t v_isShared_5514_; uint8_t v_isSharedCheck_5525_; 
v_persistent_5511_ = lean_ctor_get_uint8(v_val_5507_, sizeof(void*)*2 + 2);
v_isSharedCheck_5525_ = !lean_is_exclusive(v_val_5507_);
if (v_isSharedCheck_5525_ == 0)
{
lean_object* v_unused_5526_; lean_object* v_unused_5527_; 
v_unused_5526_ = lean_ctor_get(v_val_5507_, 1);
lean_dec(v_unused_5526_);
v_unused_5527_ = lean_ctor_get(v_val_5507_, 0);
lean_dec(v_unused_5527_);
v___x_5513_ = v_val_5507_;
v_isShared_5514_ = v_isSharedCheck_5525_;
goto v_resetjp_5512_;
}
else
{
lean_dec(v_val_5507_);
v___x_5513_ = lean_box(0);
v_isShared_5514_ = v_isSharedCheck_5525_;
goto v_resetjp_5512_;
}
v_resetjp_5512_:
{
uint8_t v___x_5515_; lean_object* v___x_5516_; lean_object* v___x_5517_; lean_object* v___x_5519_; 
v___x_5515_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_info_5481_);
v___x_5516_ = lean_unsigned_to_nat(1u);
v___x_5517_ = lean_nat_add(v_idx_5489_, v___x_5516_);
lean_inc_ref(v_info_5481_);
if (v_isShared_5510_ == 0)
{
lean_ctor_set(v___x_5509_, 0, v_info_5481_);
v___x_5519_ = v___x_5509_;
goto v_reusejp_5518_;
}
else
{
lean_object* v_reuseFailAlloc_5524_; 
v_reuseFailAlloc_5524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5524_, 0, v_info_5481_);
v___x_5519_ = v_reuseFailAlloc_5524_;
goto v_reusejp_5518_;
}
v_reusejp_5518_:
{
lean_object* v___x_5521_; 
if (v_isShared_5514_ == 0)
{
lean_ctor_set(v___x_5513_, 1, v___x_5519_);
lean_ctor_set(v___x_5513_, 0, v___x_5517_);
v___x_5521_ = v___x_5513_;
goto v_reusejp_5520_;
}
else
{
lean_object* v_reuseFailAlloc_5523_; 
v_reuseFailAlloc_5523_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_5523_, 0, v___x_5517_);
lean_ctor_set(v_reuseFailAlloc_5523_, 1, v___x_5519_);
lean_ctor_set_uint8(v_reuseFailAlloc_5523_, sizeof(void*)*2 + 2, v_persistent_5511_);
v___x_5521_ = v_reuseFailAlloc_5523_;
goto v_reusejp_5520_;
}
v_reusejp_5520_:
{
lean_object* v___x_5522_; 
lean_ctor_set_uint8(v___x_5521_, sizeof(void*)*2, v___x_5515_);
lean_ctor_set_uint8(v___x_5521_, sizeof(void*)*2 + 1, v___x_5515_);
lean_inc(v_varMap_5487_);
lean_inc(v_discr_5483_);
v___x_5522_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_5483_, v___x_5521_, v_varMap_5487_);
v___y_5491_ = v___x_5522_;
goto v___jp_5490_;
}
}
}
}
}
else
{
lean_inc(v_varMap_5487_);
v___y_5491_ = v_varMap_5487_;
goto v___jp_5490_;
}
v___jp_5490_:
{
lean_object* v___x_5492_; lean_object* v___x_5493_; lean_object* v___x_5494_; lean_object* v___x_5495_; 
v___x_5492_ = lean_unsigned_to_nat(1u);
v___x_5493_ = lean_nat_add(v_idx_5489_, v___x_5492_);
lean_inc(v_jpLiveVarMap_5488_);
lean_inc(v_derivedValMap_5486_);
lean_inc(v_unconditionalBorrows_5485_);
lean_inc_ref(v_resetTargets_5484_);
v___x_5494_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5494_, 0, v_resetTargets_5484_);
lean_ctor_set(v___x_5494_, 1, v_unconditionalBorrows_5485_);
lean_ctor_set(v___x_5494_, 2, v_derivedValMap_5486_);
lean_ctor_set(v___x_5494_, 3, v___y_5491_);
lean_ctor_set(v___x_5494_, 4, v_jpLiveVarMap_5488_);
lean_ctor_set(v___x_5494_, 5, v___x_5493_);
lean_inc_ref(v_code_5482_);
v___x_5495_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5482_, v___x_5494_, v___y_5456_, v___y_5457_, v___y_5458_, v___y_5459_, v___y_5460_);
lean_dec_ref_known(v___x_5494_, 6);
if (lean_ptr_tag(v___x_5495_) == 0)
{
lean_object* v_a_5496_; lean_object* v___x_5497_; 
v_a_5496_ = lean_ctor_get(v___x_5495_, 0);
lean_inc(v_a_5496_);
lean_dec_ref_known(v___x_5495_, 1);
v___x_5497_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_5464_, v_a_5496_);
v_a_5469_ = v___x_5497_;
goto v___jp_5468_;
}
else
{
lean_object* v_a_5498_; lean_object* v___x_5500_; uint8_t v_isShared_5501_; uint8_t v_isSharedCheck_5505_; 
lean_dec_ref_known(v_v_5464_, 2);
lean_dec(v___x_5467_);
lean_dec_ref(v_bs_x27_5466_);
lean_dec_ref(v_cases_5451_);
v_a_5498_ = lean_ctor_get(v___x_5495_, 0);
v_isSharedCheck_5505_ = !lean_is_exclusive(v___x_5495_);
if (v_isSharedCheck_5505_ == 0)
{
v___x_5500_ = v___x_5495_;
v_isShared_5501_ = v_isSharedCheck_5505_;
goto v_resetjp_5499_;
}
else
{
lean_inc(v_a_5498_);
lean_dec(v___x_5495_);
v___x_5500_ = lean_box(0);
v_isShared_5501_ = v_isSharedCheck_5505_;
goto v_resetjp_5499_;
}
v_resetjp_5499_:
{
lean_object* v___x_5503_; 
if (v_isShared_5501_ == 0)
{
v___x_5503_ = v___x_5500_;
goto v_reusejp_5502_;
}
else
{
lean_object* v_reuseFailAlloc_5504_; 
v_reuseFailAlloc_5504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5504_, 0, v_a_5498_);
v___x_5503_ = v_reuseFailAlloc_5504_;
goto v_reusejp_5502_;
}
v_reusejp_5502_:
{
return v___x_5503_;
}
}
}
}
}
else
{
lean_object* v_code_5529_; lean_object* v___x_5530_; 
v_code_5529_ = lean_ctor_get(v_v_5464_, 0);
lean_inc_ref(v_code_5529_);
v___x_5530_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5529_, v___y_5455_, v___y_5456_, v___y_5457_, v___y_5458_, v___y_5459_, v___y_5460_);
if (lean_ptr_tag(v___x_5530_) == 0)
{
lean_object* v_a_5531_; lean_object* v___x_5532_; 
v_a_5531_ = lean_ctor_get(v___x_5530_, 0);
lean_inc(v_a_5531_);
lean_dec_ref_known(v___x_5530_, 1);
v___x_5532_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_5464_, v_a_5531_);
v_a_5469_ = v___x_5532_;
goto v___jp_5468_;
}
else
{
lean_object* v_a_5533_; lean_object* v___x_5535_; uint8_t v_isShared_5536_; uint8_t v_isSharedCheck_5540_; 
lean_dec_ref_known(v_v_5464_, 1);
lean_dec(v___x_5467_);
lean_dec_ref(v_bs_x27_5466_);
lean_dec_ref(v_cases_5451_);
v_a_5533_ = lean_ctor_get(v___x_5530_, 0);
v_isSharedCheck_5540_ = !lean_is_exclusive(v___x_5530_);
if (v_isSharedCheck_5540_ == 0)
{
v___x_5535_ = v___x_5530_;
v_isShared_5536_ = v_isSharedCheck_5540_;
goto v_resetjp_5534_;
}
else
{
lean_inc(v_a_5533_);
lean_dec(v___x_5530_);
v___x_5535_ = lean_box(0);
v_isShared_5536_ = v_isSharedCheck_5540_;
goto v_resetjp_5534_;
}
v_resetjp_5534_:
{
lean_object* v___x_5538_; 
if (v_isShared_5536_ == 0)
{
v___x_5538_ = v___x_5535_;
goto v_reusejp_5537_;
}
else
{
lean_object* v_reuseFailAlloc_5539_; 
v_reuseFailAlloc_5539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5539_, 0, v_a_5533_);
v___x_5538_ = v_reuseFailAlloc_5539_;
goto v_reusejp_5537_;
}
v_reusejp_5537_:
{
return v___x_5538_;
}
}
}
}
v___jp_5468_:
{
lean_object* v___x_5470_; lean_object* v___x_5471_; lean_object* v___x_5472_; lean_object* v___x_5473_; size_t v___x_5474_; size_t v___x_5475_; lean_object* v___x_5476_; 
v___x_5470_ = lean_st_ref_get(v___y_5456_);
v___x_5471_ = lean_st_ref_take(v___y_5456_);
lean_dec(v___x_5471_);
v___x_5472_ = lean_st_ref_put(v___y_5456_, v___x_5467_);
v___x_5473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5473_, 0, v_a_5469_);
lean_ctor_set(v___x_5473_, 1, v___x_5470_);
v___x_5474_ = ((size_t)1ULL);
v___x_5475_ = lean_usize_add(v_i_5453_, v___x_5474_);
v___x_5476_ = lean_array_uset(v_bs_x27_5466_, v_i_5453_, v___x_5473_);
v_i_5453_ = v___x_5475_;
v_bs_5454_ = v___x_5476_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6___boxed(lean_object* v_cases_5541_, lean_object* v_sz_5542_, lean_object* v_i_5543_, lean_object* v_bs_5544_, lean_object* v___y_5545_, lean_object* v___y_5546_, lean_object* v___y_5547_, lean_object* v___y_5548_, lean_object* v___y_5549_, lean_object* v___y_5550_, lean_object* v___y_5551_){
_start:
{
size_t v_sz_boxed_5552_; size_t v_i_boxed_5553_; lean_object* v_res_5554_; 
v_sz_boxed_5552_ = lean_unbox_usize(v_sz_5542_);
lean_dec(v_sz_5542_);
v_i_boxed_5553_ = lean_unbox_usize(v_i_5543_);
lean_dec(v_i_5543_);
v_res_5554_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(v_cases_5541_, v_sz_boxed_5552_, v_i_boxed_5553_, v_bs_5544_, v___y_5545_, v___y_5546_, v___y_5547_, v___y_5548_, v___y_5549_, v___y_5550_);
lean_dec(v___y_5550_);
lean_dec_ref(v___y_5549_);
lean_dec(v___y_5548_);
lean_dec_ref(v___y_5547_);
lean_dec(v___y_5546_);
lean_dec_ref(v___y_5545_);
return v_res_5554_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___boxed(lean_object* v_code_5555_, lean_object* v_a_5556_, lean_object* v_a_5557_, lean_object* v_a_5558_, lean_object* v_a_5559_, lean_object* v_a_5560_, lean_object* v_a_5561_, lean_object* v_a_5562_){
_start:
{
lean_object* v_res_5563_; 
v_res_5563_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5555_, v_a_5556_, v_a_5557_, v_a_5558_, v_a_5559_, v_a_5560_, v_a_5561_);
lean_dec(v_a_5561_);
lean_dec_ref(v_a_5560_);
lean_dec(v_a_5559_);
lean_dec_ref(v_a_5558_);
lean_dec(v_a_5557_);
lean_dec_ref(v_a_5556_);
return v_res_5563_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1(lean_object* v_00_u03b2_5564_, lean_object* v_m_5565_, lean_object* v_a_5566_, lean_object* v_b_5567_){
_start:
{
lean_object* v___x_5568_; 
v___x_5568_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(v_m_5565_, v_a_5566_, v_b_5567_);
return v___x_5568_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_5569_, lean_object* v_a_5570_, lean_object* v_b_5571_, lean_object* v_x_5572_){
_start:
{
lean_object* v___x_5573_; 
v___x_5573_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(v_a_5570_, v_b_5571_, v_x_5572_);
return v___x_5573_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(lean_object* v_decl_5574_, lean_object* v_code_5575_, lean_object* v_a_5576_, lean_object* v_a_5577_, lean_object* v_a_5578_, lean_object* v_a_5579_, lean_object* v_a_5580_, lean_object* v_a_5581_){
_start:
{
lean_object* v_toSignature_5583_; lean_object* v_params_5584_; lean_object* v___x_5585_; lean_object* v___x_5586_; uint8_t v___x_5587_; 
v_toSignature_5583_ = lean_ctor_get(v_decl_5574_, 0);
v_params_5584_ = lean_ctor_get(v_toSignature_5583_, 3);
v___x_5585_ = lean_unsigned_to_nat(0u);
v___x_5586_ = lean_array_get_size(v_params_5584_);
v___x_5587_ = lean_nat_dec_lt(v___x_5585_, v___x_5586_);
if (v___x_5587_ == 0)
{
lean_object* v___x_5588_; 
v___x_5588_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5575_, v_a_5576_, v_a_5577_, v_a_5578_, v_a_5579_, v_a_5580_, v_a_5581_);
if (lean_ptr_tag(v___x_5588_) == 0)
{
lean_object* v_a_5589_; lean_object* v___x_5590_; 
v_a_5589_ = lean_ctor_get(v___x_5588_, 0);
lean_inc(v_a_5589_);
lean_dec_ref_known(v___x_5588_, 1);
v___x_5590_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_5584_, v_a_5589_, v_a_5576_, v_a_5577_, v_a_5578_, v_a_5579_, v_a_5580_, v_a_5581_);
return v___x_5590_;
}
else
{
return v___x_5588_;
}
}
else
{
size_t v___x_5591_; size_t v___x_5592_; lean_object* v___x_5593_; lean_object* v___x_5594_; 
v___x_5591_ = ((size_t)0ULL);
v___x_5592_ = lean_usize_of_nat(v___x_5586_);
lean_inc_ref(v_a_5576_);
v___x_5593_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_params_5584_, v___x_5591_, v___x_5592_, v_a_5576_);
v___x_5594_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5575_, v___x_5593_, v_a_5577_, v_a_5578_, v_a_5579_, v_a_5580_, v_a_5581_);
if (lean_ptr_tag(v___x_5594_) == 0)
{
lean_object* v_a_5595_; lean_object* v___x_5596_; 
v_a_5595_ = lean_ctor_get(v___x_5594_, 0);
lean_inc(v_a_5595_);
lean_dec_ref_known(v___x_5594_, 1);
v___x_5596_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_5584_, v_a_5595_, v___x_5593_, v_a_5577_, v_a_5578_, v_a_5579_, v_a_5580_, v_a_5581_);
lean_dec_ref(v___x_5593_);
return v___x_5596_;
}
else
{
lean_dec_ref(v___x_5593_);
return v___x_5594_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go___boxed(lean_object* v_decl_5597_, lean_object* v_code_5598_, lean_object* v_a_5599_, lean_object* v_a_5600_, lean_object* v_a_5601_, lean_object* v_a_5602_, lean_object* v_a_5603_, lean_object* v_a_5604_, lean_object* v_a_5605_){
_start:
{
lean_object* v_res_5606_; 
v_res_5606_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(v_decl_5597_, v_code_5598_, v_a_5599_, v_a_5600_, v_a_5601_, v_a_5602_, v_a_5603_, v_a_5604_);
lean_dec(v_a_5604_);
lean_dec_ref(v_a_5603_);
lean_dec(v_a_5602_);
lean_dec_ref(v_a_5601_);
lean_dec(v_a_5600_);
lean_dec_ref(v_a_5599_);
lean_dec_ref(v_decl_5597_);
return v_res_5606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(lean_object* v_f_5607_, lean_object* v_v_5608_, lean_object* v___y_5609_, lean_object* v___y_5610_, lean_object* v___y_5611_, lean_object* v___y_5612_){
_start:
{
if (lean_ptr_tag(v_v_5608_) == 0)
{
lean_object* v_code_5614_; lean_object* v___x_5616_; uint8_t v_isShared_5617_; uint8_t v_isSharedCheck_5638_; 
v_code_5614_ = lean_ctor_get(v_v_5608_, 0);
v_isSharedCheck_5638_ = !lean_is_exclusive(v_v_5608_);
if (v_isSharedCheck_5638_ == 0)
{
v___x_5616_ = v_v_5608_;
v_isShared_5617_ = v_isSharedCheck_5638_;
goto v_resetjp_5615_;
}
else
{
lean_inc(v_code_5614_);
lean_dec(v_v_5608_);
v___x_5616_ = lean_box(0);
v_isShared_5617_ = v_isSharedCheck_5638_;
goto v_resetjp_5615_;
}
v_resetjp_5615_:
{
lean_object* v___x_5618_; 
lean_inc(v___y_5612_);
lean_inc_ref(v___y_5611_);
lean_inc(v___y_5610_);
lean_inc_ref(v___y_5609_);
v___x_5618_ = lean_apply_6(v_f_5607_, v_code_5614_, v___y_5609_, v___y_5610_, v___y_5611_, v___y_5612_, lean_box(0));
if (lean_ptr_tag(v___x_5618_) == 0)
{
lean_object* v_a_5619_; lean_object* v___x_5621_; uint8_t v_isShared_5622_; uint8_t v_isSharedCheck_5629_; 
v_a_5619_ = lean_ctor_get(v___x_5618_, 0);
v_isSharedCheck_5629_ = !lean_is_exclusive(v___x_5618_);
if (v_isSharedCheck_5629_ == 0)
{
v___x_5621_ = v___x_5618_;
v_isShared_5622_ = v_isSharedCheck_5629_;
goto v_resetjp_5620_;
}
else
{
lean_inc(v_a_5619_);
lean_dec(v___x_5618_);
v___x_5621_ = lean_box(0);
v_isShared_5622_ = v_isSharedCheck_5629_;
goto v_resetjp_5620_;
}
v_resetjp_5620_:
{
lean_object* v___x_5624_; 
if (v_isShared_5617_ == 0)
{
lean_ctor_set(v___x_5616_, 0, v_a_5619_);
v___x_5624_ = v___x_5616_;
goto v_reusejp_5623_;
}
else
{
lean_object* v_reuseFailAlloc_5628_; 
v_reuseFailAlloc_5628_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5628_, 0, v_a_5619_);
v___x_5624_ = v_reuseFailAlloc_5628_;
goto v_reusejp_5623_;
}
v_reusejp_5623_:
{
lean_object* v___x_5626_; 
if (v_isShared_5622_ == 0)
{
lean_ctor_set(v___x_5621_, 0, v___x_5624_);
v___x_5626_ = v___x_5621_;
goto v_reusejp_5625_;
}
else
{
lean_object* v_reuseFailAlloc_5627_; 
v_reuseFailAlloc_5627_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5627_, 0, v___x_5624_);
v___x_5626_ = v_reuseFailAlloc_5627_;
goto v_reusejp_5625_;
}
v_reusejp_5625_:
{
return v___x_5626_;
}
}
}
}
else
{
lean_object* v_a_5630_; lean_object* v___x_5632_; uint8_t v_isShared_5633_; uint8_t v_isSharedCheck_5637_; 
lean_del_object(v___x_5616_);
v_a_5630_ = lean_ctor_get(v___x_5618_, 0);
v_isSharedCheck_5637_ = !lean_is_exclusive(v___x_5618_);
if (v_isSharedCheck_5637_ == 0)
{
v___x_5632_ = v___x_5618_;
v_isShared_5633_ = v_isSharedCheck_5637_;
goto v_resetjp_5631_;
}
else
{
lean_inc(v_a_5630_);
lean_dec(v___x_5618_);
v___x_5632_ = lean_box(0);
v_isShared_5633_ = v_isSharedCheck_5637_;
goto v_resetjp_5631_;
}
v_resetjp_5631_:
{
lean_object* v___x_5635_; 
if (v_isShared_5633_ == 0)
{
v___x_5635_ = v___x_5632_;
goto v_reusejp_5634_;
}
else
{
lean_object* v_reuseFailAlloc_5636_; 
v_reuseFailAlloc_5636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5636_, 0, v_a_5630_);
v___x_5635_ = v_reuseFailAlloc_5636_;
goto v_reusejp_5634_;
}
v_reusejp_5634_:
{
return v___x_5635_;
}
}
}
}
}
else
{
lean_object* v___x_5639_; 
lean_dec_ref(v_f_5607_);
v___x_5639_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5639_, 0, v_v_5608_);
return v___x_5639_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg___boxed(lean_object* v_f_5640_, lean_object* v_v_5641_, lean_object* v___y_5642_, lean_object* v___y_5643_, lean_object* v___y_5644_, lean_object* v___y_5645_, lean_object* v___y_5646_){
_start:
{
lean_object* v_res_5647_; 
v_res_5647_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(v_f_5640_, v_v_5641_, v___y_5642_, v___y_5643_, v___y_5644_, v___y_5645_);
lean_dec(v___y_5645_);
lean_dec_ref(v___y_5644_);
lean_dec(v___y_5643_);
lean_dec_ref(v___y_5642_);
return v_res_5647_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0(uint8_t v_pu_5648_, lean_object* v_f_5649_, lean_object* v_v_5650_, lean_object* v___y_5651_, lean_object* v___y_5652_, lean_object* v___y_5653_, lean_object* v___y_5654_){
_start:
{
lean_object* v___x_5656_; 
v___x_5656_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(v_f_5649_, v_v_5650_, v___y_5651_, v___y_5652_, v___y_5653_, v___y_5654_);
return v___x_5656_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___boxed(lean_object* v_pu_5657_, lean_object* v_f_5658_, lean_object* v_v_5659_, lean_object* v___y_5660_, lean_object* v___y_5661_, lean_object* v___y_5662_, lean_object* v___y_5663_, lean_object* v___y_5664_){
_start:
{
uint8_t v_pu_boxed_5665_; lean_object* v_res_5666_; 
v_pu_boxed_5665_ = lean_unbox(v_pu_5657_);
v_res_5666_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0(v_pu_boxed_5665_, v_f_5658_, v_v_5659_, v___y_5660_, v___y_5661_, v___y_5662_, v___y_5663_);
lean_dec(v___y_5663_);
lean_dec_ref(v___y_5662_);
lean_dec(v___y_5661_);
lean_dec_ref(v___y_5660_);
return v_res_5666_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0(lean_object* v_decl_5667_, lean_object* v_code_5668_, lean_object* v___y_5669_, lean_object* v___y_5670_, lean_object* v___y_5671_, lean_object* v___y_5672_){
_start:
{
lean_object* v___x_5674_; lean_object* v___x_5675_; lean_object* v___x_5676_; lean_object* v___x_5677_; lean_object* v___x_5678_; lean_object* v___x_5679_; lean_object* v___x_5680_; lean_object* v___x_5681_; 
lean_inc_ref(v_code_5668_);
v___x_5674_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets(v_code_5668_);
v___x_5675_ = lean_box(0);
v___x_5676_ = lean_box(1);
v___x_5677_ = lean_unsigned_to_nat(0u);
v___x_5678_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5678_, 0, v___x_5674_);
lean_ctor_set(v___x_5678_, 1, v___x_5675_);
lean_ctor_set(v___x_5678_, 2, v___x_5676_);
lean_ctor_set(v___x_5678_, 3, v___x_5676_);
lean_ctor_set(v___x_5678_, 4, v___x_5676_);
lean_ctor_set(v___x_5678_, 5, v___x_5677_);
v___x_5679_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5680_ = lean_st_mk_ref(v___x_5679_);
v___x_5681_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(v_decl_5667_, v_code_5668_, v___x_5678_, v___x_5680_, v___y_5669_, v___y_5670_, v___y_5671_, v___y_5672_);
lean_dec_ref_known(v___x_5678_, 6);
if (lean_ptr_tag(v___x_5681_) == 0)
{
lean_object* v_a_5682_; lean_object* v___x_5684_; uint8_t v_isShared_5685_; uint8_t v_isSharedCheck_5690_; 
v_a_5682_ = lean_ctor_get(v___x_5681_, 0);
v_isSharedCheck_5690_ = !lean_is_exclusive(v___x_5681_);
if (v_isSharedCheck_5690_ == 0)
{
v___x_5684_ = v___x_5681_;
v_isShared_5685_ = v_isSharedCheck_5690_;
goto v_resetjp_5683_;
}
else
{
lean_inc(v_a_5682_);
lean_dec(v___x_5681_);
v___x_5684_ = lean_box(0);
v_isShared_5685_ = v_isSharedCheck_5690_;
goto v_resetjp_5683_;
}
v_resetjp_5683_:
{
lean_object* v___x_5686_; lean_object* v___x_5688_; 
v___x_5686_ = lean_st_ref_get(v___x_5680_);
lean_dec(v___x_5680_);
lean_dec(v___x_5686_);
if (v_isShared_5685_ == 0)
{
v___x_5688_ = v___x_5684_;
goto v_reusejp_5687_;
}
else
{
lean_object* v_reuseFailAlloc_5689_; 
v_reuseFailAlloc_5689_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5689_, 0, v_a_5682_);
v___x_5688_ = v_reuseFailAlloc_5689_;
goto v_reusejp_5687_;
}
v_reusejp_5687_:
{
return v___x_5688_;
}
}
}
else
{
lean_dec(v___x_5680_);
return v___x_5681_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0___boxed(lean_object* v_decl_5691_, lean_object* v_code_5692_, lean_object* v___y_5693_, lean_object* v___y_5694_, lean_object* v___y_5695_, lean_object* v___y_5696_, lean_object* v___y_5697_){
_start:
{
lean_object* v_res_5698_; 
v_res_5698_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0(v_decl_5691_, v_code_5692_, v___y_5693_, v___y_5694_, v___y_5695_, v___y_5696_);
lean_dec(v___y_5696_);
lean_dec_ref(v___y_5695_);
lean_dec(v___y_5694_);
lean_dec_ref(v___y_5693_);
lean_dec_ref(v_decl_5691_);
return v_res_5698_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(lean_object* v_decl_5699_, lean_object* v_a_5700_, lean_object* v_a_5701_, lean_object* v_a_5702_, lean_object* v_a_5703_){
_start:
{
lean_object* v_toSignature_5705_; lean_object* v_value_5706_; uint8_t v_recursive_5707_; lean_object* v_inlineAttr_x3f_5708_; lean_object* v___f_5709_; lean_object* v___x_5710_; 
v_toSignature_5705_ = lean_ctor_get(v_decl_5699_, 0);
lean_inc_ref(v_toSignature_5705_);
v_value_5706_ = lean_ctor_get(v_decl_5699_, 1);
lean_inc_ref(v_value_5706_);
v_recursive_5707_ = lean_ctor_get_uint8(v_decl_5699_, sizeof(void*)*3);
v_inlineAttr_x3f_5708_ = lean_ctor_get(v_decl_5699_, 2);
lean_inc(v_inlineAttr_x3f_5708_);
v___f_5709_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0___boxed), 7, 1);
lean_closure_set(v___f_5709_, 0, v_decl_5699_);
v___x_5710_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(v___f_5709_, v_value_5706_, v_a_5700_, v_a_5701_, v_a_5702_, v_a_5703_);
if (lean_ptr_tag(v___x_5710_) == 0)
{
lean_object* v_a_5711_; lean_object* v___x_5713_; uint8_t v_isShared_5714_; uint8_t v_isSharedCheck_5719_; 
v_a_5711_ = lean_ctor_get(v___x_5710_, 0);
v_isSharedCheck_5719_ = !lean_is_exclusive(v___x_5710_);
if (v_isSharedCheck_5719_ == 0)
{
v___x_5713_ = v___x_5710_;
v_isShared_5714_ = v_isSharedCheck_5719_;
goto v_resetjp_5712_;
}
else
{
lean_inc(v_a_5711_);
lean_dec(v___x_5710_);
v___x_5713_ = lean_box(0);
v_isShared_5714_ = v_isSharedCheck_5719_;
goto v_resetjp_5712_;
}
v_resetjp_5712_:
{
lean_object* v___x_5715_; lean_object* v___x_5717_; 
v___x_5715_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_5715_, 0, v_toSignature_5705_);
lean_ctor_set(v___x_5715_, 1, v_a_5711_);
lean_ctor_set(v___x_5715_, 2, v_inlineAttr_x3f_5708_);
lean_ctor_set_uint8(v___x_5715_, sizeof(void*)*3, v_recursive_5707_);
if (v_isShared_5714_ == 0)
{
lean_ctor_set(v___x_5713_, 0, v___x_5715_);
v___x_5717_ = v___x_5713_;
goto v_reusejp_5716_;
}
else
{
lean_object* v_reuseFailAlloc_5718_; 
v_reuseFailAlloc_5718_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5718_, 0, v___x_5715_);
v___x_5717_ = v_reuseFailAlloc_5718_;
goto v_reusejp_5716_;
}
v_reusejp_5716_:
{
return v___x_5717_;
}
}
}
else
{
lean_object* v_a_5720_; lean_object* v___x_5722_; uint8_t v_isShared_5723_; uint8_t v_isSharedCheck_5727_; 
lean_dec(v_inlineAttr_x3f_5708_);
lean_dec_ref(v_toSignature_5705_);
v_a_5720_ = lean_ctor_get(v___x_5710_, 0);
v_isSharedCheck_5727_ = !lean_is_exclusive(v___x_5710_);
if (v_isSharedCheck_5727_ == 0)
{
v___x_5722_ = v___x_5710_;
v_isShared_5723_ = v_isSharedCheck_5727_;
goto v_resetjp_5721_;
}
else
{
lean_inc(v_a_5720_);
lean_dec(v___x_5710_);
v___x_5722_ = lean_box(0);
v_isShared_5723_ = v_isSharedCheck_5727_;
goto v_resetjp_5721_;
}
v_resetjp_5721_:
{
lean_object* v___x_5725_; 
if (v_isShared_5723_ == 0)
{
v___x_5725_ = v___x_5722_;
goto v_reusejp_5724_;
}
else
{
lean_object* v_reuseFailAlloc_5726_; 
v_reuseFailAlloc_5726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5726_, 0, v_a_5720_);
v___x_5725_ = v_reuseFailAlloc_5726_;
goto v_reusejp_5724_;
}
v_reusejp_5724_:
{
return v___x_5725_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___boxed(lean_object* v_decl_5728_, lean_object* v_a_5729_, lean_object* v_a_5730_, lean_object* v_a_5731_, lean_object* v_a_5732_, lean_object* v_a_5733_){
_start:
{
lean_object* v_res_5734_; 
v_res_5734_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(v_decl_5728_, v_a_5729_, v_a_5730_, v_a_5731_, v_a_5732_);
lean_dec(v_a_5732_);
lean_dec_ref(v_a_5731_);
lean_dec(v_a_5730_);
lean_dec_ref(v_a_5729_);
return v_res_5734_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(size_t v_sz_5735_, size_t v_i_5736_, lean_object* v_bs_5737_, lean_object* v___y_5738_, lean_object* v___y_5739_, lean_object* v___y_5740_, lean_object* v___y_5741_){
_start:
{
uint8_t v___x_5743_; 
v___x_5743_ = lean_usize_dec_lt(v_i_5736_, v_sz_5735_);
if (v___x_5743_ == 0)
{
lean_object* v___x_5744_; 
v___x_5744_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5744_, 0, v_bs_5737_);
return v___x_5744_;
}
else
{
lean_object* v_v_5745_; lean_object* v___x_5746_; lean_object* v_bs_x27_5747_; lean_object* v___x_5748_; 
v_v_5745_ = lean_array_uget(v_bs_5737_, v_i_5736_);
v___x_5746_ = lean_unsigned_to_nat(0u);
v_bs_x27_5747_ = lean_array_uset(v_bs_5737_, v_i_5736_, v___x_5746_);
v___x_5748_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(v_v_5745_, v___y_5738_, v___y_5739_, v___y_5740_, v___y_5741_);
if (lean_ptr_tag(v___x_5748_) == 0)
{
lean_object* v_a_5749_; size_t v___x_5750_; size_t v___x_5751_; lean_object* v___x_5752_; 
v_a_5749_ = lean_ctor_get(v___x_5748_, 0);
lean_inc(v_a_5749_);
lean_dec_ref_known(v___x_5748_, 1);
v___x_5750_ = ((size_t)1ULL);
v___x_5751_ = lean_usize_add(v_i_5736_, v___x_5750_);
v___x_5752_ = lean_array_uset(v_bs_x27_5747_, v_i_5736_, v_a_5749_);
v_i_5736_ = v___x_5751_;
v_bs_5737_ = v___x_5752_;
goto _start;
}
else
{
lean_object* v_a_5754_; lean_object* v___x_5756_; uint8_t v_isShared_5757_; uint8_t v_isSharedCheck_5761_; 
lean_dec_ref(v_bs_x27_5747_);
v_a_5754_ = lean_ctor_get(v___x_5748_, 0);
v_isSharedCheck_5761_ = !lean_is_exclusive(v___x_5748_);
if (v_isSharedCheck_5761_ == 0)
{
v___x_5756_ = v___x_5748_;
v_isShared_5757_ = v_isSharedCheck_5761_;
goto v_resetjp_5755_;
}
else
{
lean_inc(v_a_5754_);
lean_dec(v___x_5748_);
v___x_5756_ = lean_box(0);
v_isShared_5757_ = v_isSharedCheck_5761_;
goto v_resetjp_5755_;
}
v_resetjp_5755_:
{
lean_object* v___x_5759_; 
if (v_isShared_5757_ == 0)
{
v___x_5759_ = v___x_5756_;
goto v_reusejp_5758_;
}
else
{
lean_object* v_reuseFailAlloc_5760_; 
v_reuseFailAlloc_5760_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5760_, 0, v_a_5754_);
v___x_5759_ = v_reuseFailAlloc_5760_;
goto v_reusejp_5758_;
}
v_reusejp_5758_:
{
return v___x_5759_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0___boxed(lean_object* v_sz_5762_, lean_object* v_i_5763_, lean_object* v_bs_5764_, lean_object* v___y_5765_, lean_object* v___y_5766_, lean_object* v___y_5767_, lean_object* v___y_5768_, lean_object* v___y_5769_){
_start:
{
size_t v_sz_boxed_5770_; size_t v_i_boxed_5771_; lean_object* v_res_5772_; 
v_sz_boxed_5770_ = lean_unbox_usize(v_sz_5762_);
lean_dec(v_sz_5762_);
v_i_boxed_5771_ = lean_unbox_usize(v_i_5763_);
lean_dec(v_i_5763_);
v_res_5772_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(v_sz_boxed_5770_, v_i_boxed_5771_, v_bs_5764_, v___y_5765_, v___y_5766_, v___y_5767_, v___y_5768_);
lean_dec(v___y_5768_);
lean_dec_ref(v___y_5767_);
lean_dec(v___y_5766_);
lean_dec_ref(v___y_5765_);
return v_res_5772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runExplicitRc(lean_object* v_decls_5773_, lean_object* v_a_5774_, lean_object* v_a_5775_, lean_object* v_a_5776_, lean_object* v_a_5777_){
_start:
{
size_t v_sz_5779_; size_t v___x_5780_; lean_object* v___x_5781_; 
v_sz_5779_ = lean_array_size(v_decls_5773_);
v___x_5780_ = ((size_t)0ULL);
v___x_5781_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(v_sz_5779_, v___x_5780_, v_decls_5773_, v_a_5774_, v_a_5775_, v_a_5776_, v_a_5777_);
return v___x_5781_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runExplicitRc___boxed(lean_object* v_decls_5782_, lean_object* v_a_5783_, lean_object* v_a_5784_, lean_object* v_a_5785_, lean_object* v_a_5786_, lean_object* v_a_5787_){
_start:
{
lean_object* v_res_5788_; 
v_res_5788_ = l_Lean_Compiler_LCNF_runExplicitRc(v_decls_5782_, v_a_5783_, v_a_5784_, v_a_5785_, v_a_5786_);
lean_dec(v_a_5786_);
lean_dec_ref(v_a_5785_);
lean_dec(v_a_5784_);
lean_dec_ref(v_a_5783_);
return v_res_5788_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_explicitRc___closed__3(void){
_start:
{
lean_object* v___x_5793_; lean_object* v___x_5794_; uint8_t v___x_5795_; lean_object* v___x_5796_; lean_object* v___x_5797_; 
v___x_5793_ = lean_unsigned_to_nat(0u);
v___x_5794_ = ((lean_object*)(l_Lean_Compiler_LCNF_explicitRc___closed__2));
v___x_5795_ = 2;
v___x_5796_ = ((lean_object*)(l_Lean_Compiler_LCNF_explicitRc___closed__1));
v___x_5797_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_5796_, v___x_5795_, v___x_5794_, v___x_5793_);
return v___x_5797_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_explicitRc(void){
_start:
{
lean_object* v___x_5798_; 
v___x_5798_ = lean_obj_once(&l_Lean_Compiler_LCNF_explicitRc___closed__3, &l_Lean_Compiler_LCNF_explicitRc___closed__3_once, _init_l_Lean_Compiler_LCNF_explicitRc___closed__3);
return v___x_5798_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5854_; lean_object* v___x_5855_; lean_object* v___x_5856_; 
v___x_5854_ = lean_unsigned_to_nat(3791338971u);
v___x_5855_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5856_ = l_Lean_Name_num___override(v___x_5855_, v___x_5854_);
return v___x_5856_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5858_; lean_object* v___x_5859_; lean_object* v___x_5860_; 
v___x_5858_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5859_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5860_ = l_Lean_Name_str___override(v___x_5859_, v___x_5858_);
return v___x_5860_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5862_; lean_object* v___x_5863_; lean_object* v___x_5864_; 
v___x_5862_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5863_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5864_ = l_Lean_Name_str___override(v___x_5863_, v___x_5862_);
return v___x_5864_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5865_; lean_object* v___x_5866_; lean_object* v___x_5867_; 
v___x_5865_ = lean_unsigned_to_nat(2u);
v___x_5866_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5867_ = l_Lean_Name_num___override(v___x_5866_, v___x_5865_);
return v___x_5867_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5869_; uint8_t v___x_5870_; lean_object* v___x_5871_; lean_object* v___x_5872_; 
v___x_5869_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5870_ = 1;
v___x_5871_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5872_ = l_Lean_registerTraceClass(v___x_5869_, v___x_5870_, v___x_5871_);
return v___x_5872_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2____boxed(lean_object* v_a_5873_){
_start:
{
lean_object* v_res_5874_; 
v_res_5874_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_();
return v_res_5874_;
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
