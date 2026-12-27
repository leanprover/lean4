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
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__0_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__0_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
default: 
{
lean_object* v_code_161_; 
v_code_161_ = lean_ctor_get(v___x_158_, 0);
lean_inc_ref(v_code_161_);
v___y_152_ = v_code_161_;
goto v___jp_151_;
}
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
default: 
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
default: 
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
default: 
{
v_t_970_ = v_r_975_;
goto _start;
}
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
default: 
{
v_t_1744_ = v_r_1749_;
goto _start;
}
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
default: 
{
v_t_2676_ = v_r_2681_;
goto _start;
}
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
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0(lean_object* v_x_2748_, lean_object* v_x_2749_){
_start:
{
lean_object* v_snd_2750_; lean_object* v_snd_2751_; uint8_t v___x_2752_; 
v_snd_2750_ = lean_ctor_get(v_x_2748_, 1);
v_snd_2751_ = lean_ctor_get(v_x_2749_, 1);
v___x_2752_ = lean_nat_dec_lt(v_snd_2750_, v_snd_2751_);
return v___x_2752_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0___boxed(lean_object* v_x_2753_, lean_object* v_x_2754_){
_start:
{
uint8_t v_res_2755_; lean_object* v_r_2756_; 
v_res_2755_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0(v_x_2753_, v_x_2754_);
lean_dec_ref(v_x_2754_);
lean_dec_ref(v_x_2753_);
v_r_2756_ = lean_box(v_res_2755_);
return v_r_2756_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___redArg(lean_object* v_hi_2757_, lean_object* v_pivot_2758_, lean_object* v_as_2759_, lean_object* v_i_2760_, lean_object* v_k_2761_){
_start:
{
uint8_t v___x_2762_; 
v___x_2762_ = lean_nat_dec_lt(v_k_2761_, v_hi_2757_);
if (v___x_2762_ == 0)
{
lean_object* v___x_2763_; lean_object* v___x_2764_; 
lean_dec(v_k_2761_);
v___x_2763_ = lean_array_fswap(v_as_2759_, v_i_2760_, v_hi_2757_);
v___x_2764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2764_, 0, v_i_2760_);
lean_ctor_set(v___x_2764_, 1, v___x_2763_);
return v___x_2764_;
}
else
{
lean_object* v___x_2765_; lean_object* v_snd_2766_; lean_object* v_snd_2767_; uint8_t v___x_2768_; 
v___x_2765_ = lean_array_fget_borrowed(v_as_2759_, v_k_2761_);
v_snd_2766_ = lean_ctor_get(v___x_2765_, 1);
v_snd_2767_ = lean_ctor_get(v_pivot_2758_, 1);
v___x_2768_ = lean_nat_dec_lt(v_snd_2766_, v_snd_2767_);
if (v___x_2768_ == 0)
{
lean_object* v___x_2769_; lean_object* v___x_2770_; 
v___x_2769_ = lean_unsigned_to_nat(1u);
v___x_2770_ = lean_nat_add(v_k_2761_, v___x_2769_);
lean_dec(v_k_2761_);
v_k_2761_ = v___x_2770_;
goto _start;
}
else
{
lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; 
v___x_2772_ = lean_array_fswap(v_as_2759_, v_i_2760_, v_k_2761_);
v___x_2773_ = lean_unsigned_to_nat(1u);
v___x_2774_ = lean_nat_add(v_i_2760_, v___x_2773_);
lean_dec(v_i_2760_);
v___x_2775_ = lean_nat_add(v_k_2761_, v___x_2773_);
lean_dec(v_k_2761_);
v_as_2759_ = v___x_2772_;
v_i_2760_ = v___x_2774_;
v_k_2761_ = v___x_2775_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___redArg___boxed(lean_object* v_hi_2777_, lean_object* v_pivot_2778_, lean_object* v_as_2779_, lean_object* v_i_2780_, lean_object* v_k_2781_){
_start:
{
lean_object* v_res_2782_; 
v_res_2782_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___redArg(v_hi_2777_, v_pivot_2778_, v_as_2779_, v_i_2780_, v_k_2781_);
lean_dec_ref(v_pivot_2778_);
lean_dec(v_hi_2777_);
return v_res_2782_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(lean_object* v_n_2783_, lean_object* v_as_2784_, lean_object* v_lo_2785_, lean_object* v_hi_2786_){
_start:
{
lean_object* v___y_2788_; uint8_t v___x_2798_; 
v___x_2798_ = lean_nat_dec_lt(v_lo_2785_, v_hi_2786_);
if (v___x_2798_ == 0)
{
lean_dec(v_lo_2785_);
return v_as_2784_;
}
else
{
lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v_mid_2801_; lean_object* v___y_2803_; lean_object* v___y_2809_; lean_object* v___x_2814_; lean_object* v___x_2815_; uint8_t v___x_2816_; 
v___x_2799_ = lean_nat_add(v_lo_2785_, v_hi_2786_);
v___x_2800_ = lean_unsigned_to_nat(1u);
v_mid_2801_ = lean_nat_shiftr(v___x_2799_, v___x_2800_);
lean_dec(v___x_2799_);
v___x_2814_ = lean_array_fget_borrowed(v_as_2784_, v_mid_2801_);
v___x_2815_ = lean_array_fget_borrowed(v_as_2784_, v_lo_2785_);
v___x_2816_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0(v___x_2814_, v___x_2815_);
if (v___x_2816_ == 0)
{
v___y_2809_ = v_as_2784_;
goto v___jp_2808_;
}
else
{
lean_object* v___x_2817_; 
v___x_2817_ = lean_array_fswap(v_as_2784_, v_lo_2785_, v_mid_2801_);
v___y_2809_ = v___x_2817_;
goto v___jp_2808_;
}
v___jp_2802_:
{
lean_object* v___x_2804_; lean_object* v___x_2805_; uint8_t v___x_2806_; 
v___x_2804_ = lean_array_fget_borrowed(v___y_2803_, v_mid_2801_);
v___x_2805_ = lean_array_fget_borrowed(v___y_2803_, v_hi_2786_);
v___x_2806_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0(v___x_2804_, v___x_2805_);
if (v___x_2806_ == 0)
{
lean_dec(v_mid_2801_);
v___y_2788_ = v___y_2803_;
goto v___jp_2787_;
}
else
{
lean_object* v___x_2807_; 
v___x_2807_ = lean_array_fswap(v___y_2803_, v_mid_2801_, v_hi_2786_);
lean_dec(v_mid_2801_);
v___y_2788_ = v___x_2807_;
goto v___jp_2787_;
}
}
v___jp_2808_:
{
lean_object* v___x_2810_; lean_object* v___x_2811_; uint8_t v___x_2812_; 
v___x_2810_ = lean_array_fget_borrowed(v___y_2809_, v_hi_2786_);
v___x_2811_ = lean_array_fget_borrowed(v___y_2809_, v_lo_2785_);
v___x_2812_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0(v___x_2810_, v___x_2811_);
if (v___x_2812_ == 0)
{
v___y_2803_ = v___y_2809_;
goto v___jp_2802_;
}
else
{
lean_object* v___x_2813_; 
v___x_2813_ = lean_array_fswap(v___y_2809_, v_lo_2785_, v_hi_2786_);
v___y_2803_ = v___x_2813_;
goto v___jp_2802_;
}
}
}
v___jp_2787_:
{
lean_object* v_pivot_2789_; lean_object* v___x_2790_; lean_object* v_fst_2791_; lean_object* v_snd_2792_; uint8_t v___x_2793_; 
v_pivot_2789_ = lean_array_fget(v___y_2788_, v_hi_2786_);
lean_inc_n(v_lo_2785_, 2);
v___x_2790_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___redArg(v_hi_2786_, v_pivot_2789_, v___y_2788_, v_lo_2785_, v_lo_2785_);
lean_dec(v_pivot_2789_);
v_fst_2791_ = lean_ctor_get(v___x_2790_, 0);
lean_inc(v_fst_2791_);
v_snd_2792_ = lean_ctor_get(v___x_2790_, 1);
lean_inc(v_snd_2792_);
lean_dec_ref(v___x_2790_);
v___x_2793_ = lean_nat_dec_le(v_hi_2786_, v_fst_2791_);
if (v___x_2793_ == 0)
{
lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; 
v___x_2794_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_n_2783_, v_snd_2792_, v_lo_2785_, v_fst_2791_);
v___x_2795_ = lean_unsigned_to_nat(1u);
v___x_2796_ = lean_nat_add(v_fst_2791_, v___x_2795_);
lean_dec(v_fst_2791_);
v_as_2784_ = v___x_2794_;
v_lo_2785_ = v___x_2796_;
goto _start;
}
else
{
lean_dec(v_fst_2791_);
lean_dec(v_lo_2785_);
return v_snd_2792_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___boxed(lean_object* v_n_2818_, lean_object* v_as_2819_, lean_object* v_lo_2820_, lean_object* v_hi_2821_){
_start:
{
lean_object* v_res_2822_; 
v_res_2822_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_n_2818_, v_as_2819_, v_lo_2820_, v_hi_2821_);
lean_dec(v_hi_2821_);
lean_dec(v_n_2818_);
return v_res_2822_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(lean_object* v_altLiveVars_2823_, lean_object* v_a_2824_, lean_object* v_a_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_){
_start:
{
if (!lean_is_scalar(v_a_2824_))
{
lean_object* v_key_2831_; lean_object* v_tail_2832_; lean_object* v_fst_2833_; lean_object* v_snd_2834_; lean_object* v___x_2836_; uint8_t v_isShared_2837_; uint8_t v_isSharedCheck_2885_; 
v_key_2831_ = lean_ctor_get(v_a_2824_, 0);
v_tail_2832_ = lean_ctor_get(v_a_2824_, 2);
v_fst_2833_ = lean_ctor_get(v_a_2825_, 0);
v_snd_2834_ = lean_ctor_get(v_a_2825_, 1);
v_isSharedCheck_2885_ = !lean_is_exclusive(v_a_2825_);
if (v_isSharedCheck_2885_ == 0)
{
v___x_2836_ = v_a_2825_;
v_isShared_2837_ = v_isSharedCheck_2885_;
goto v_resetjp_2835_;
}
else
{
lean_inc(v_snd_2834_);
lean_inc(v_fst_2833_);
lean_dec(v_a_2825_);
v___x_2836_ = lean_box(0);
v_isShared_2837_ = v_isSharedCheck_2885_;
goto v_resetjp_2835_;
}
v_resetjp_2835_:
{
lean_object* v_varMap_2838_; lean_object* v_vars_2839_; lean_object* v_borrows_2840_; lean_object* v___x_2841_; uint8_t v___x_2842_; 
v_varMap_2838_ = lean_ctor_get(v___y_2826_, 3);
v_vars_2839_ = lean_ctor_get(v_altLiveVars_2823_, 0);
v_borrows_2840_ = lean_ctor_get(v_altLiveVars_2823_, 1);
v___x_2841_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_2838_, v_key_2831_);
v___x_2842_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2839_, v_key_2831_);
if (v___x_2842_ == 0)
{
lean_object* v___x_2843_; uint8_t v_isPossibleRef_2849_; 
v___x_2843_ = lean_st_ref_get(v___y_2827_);
v_isPossibleRef_2849_ = lean_ctor_get_uint8(v___x_2841_, sizeof(void*)*2);
if (v_isPossibleRef_2849_ == 0)
{
lean_dec(v___x_2843_);
lean_dec_ref(v___x_2841_);
goto v___jp_2844_;
}
else
{
lean_object* v_idx_2850_; lean_object* v_borrows_2851_; lean_object* v___x_2853_; uint8_t v_isShared_2854_; uint8_t v_isSharedCheck_2862_; 
v_idx_2850_ = lean_ctor_get(v___x_2841_, 0);
lean_inc(v_idx_2850_);
lean_dec_ref(v___x_2841_);
v_borrows_2851_ = lean_ctor_get(v___x_2843_, 1);
v_isSharedCheck_2862_ = !lean_is_exclusive(v___x_2843_);
if (v_isSharedCheck_2862_ == 0)
{
lean_object* v_unused_2863_; 
v_unused_2863_ = lean_ctor_get(v___x_2843_, 0);
lean_dec(v_unused_2863_);
v___x_2853_ = v___x_2843_;
v_isShared_2854_ = v_isSharedCheck_2862_;
goto v_resetjp_2852_;
}
else
{
lean_inc(v_borrows_2851_);
lean_dec(v___x_2843_);
v___x_2853_ = lean_box(0);
v_isShared_2854_ = v_isSharedCheck_2862_;
goto v_resetjp_2852_;
}
v_resetjp_2852_:
{
uint8_t v___x_2855_; 
v___x_2855_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_2851_, v_key_2831_);
lean_dec_ref(v_borrows_2851_);
if (v___x_2855_ == 0)
{
lean_object* v___x_2857_; 
lean_del_object(v___x_2836_);
lean_inc(v_key_2831_);
if (v_isShared_2854_ == 0)
{
lean_ctor_set(v___x_2853_, 1, v_idx_2850_);
lean_ctor_set(v___x_2853_, 0, v_key_2831_);
v___x_2857_ = v___x_2853_;
goto v_reusejp_2856_;
}
else
{
lean_object* v_reuseFailAlloc_2861_; 
v_reuseFailAlloc_2861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2861_, 0, v_key_2831_);
lean_ctor_set(v_reuseFailAlloc_2861_, 1, v_idx_2850_);
v___x_2857_ = v_reuseFailAlloc_2861_;
goto v_reusejp_2856_;
}
v_reusejp_2856_:
{
lean_object* v___x_2858_; lean_object* v___x_2859_; 
v___x_2858_ = lean_array_push(v_snd_2834_, v___x_2857_);
v___x_2859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2859_, 0, v_fst_2833_);
lean_ctor_set(v___x_2859_, 1, v___x_2858_);
v_a_2824_ = v_tail_2832_;
v_a_2825_ = v___x_2859_;
goto _start;
}
}
else
{
lean_del_object(v___x_2853_);
lean_dec(v_idx_2850_);
goto v___jp_2844_;
}
}
}
v___jp_2844_:
{
lean_object* v___x_2846_; 
if (v_isShared_2837_ == 0)
{
v___x_2846_ = v___x_2836_;
goto v_reusejp_2845_;
}
else
{
lean_object* v_reuseFailAlloc_2848_; 
v_reuseFailAlloc_2848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2848_, 0, v_fst_2833_);
lean_ctor_set(v_reuseFailAlloc_2848_, 1, v_snd_2834_);
v___x_2846_ = v_reuseFailAlloc_2848_;
goto v_reusejp_2845_;
}
v_reusejp_2845_:
{
v_a_2824_ = v_tail_2832_;
v_a_2825_ = v___x_2846_;
goto _start;
}
}
}
else
{
lean_object* v___x_2864_; lean_object* v_borrows_2870_; lean_object* v___x_2872_; uint8_t v_isShared_2873_; uint8_t v_isSharedCheck_2883_; 
v___x_2864_ = lean_st_ref_get(v___y_2827_);
v_borrows_2870_ = lean_ctor_get(v___x_2864_, 1);
v_isSharedCheck_2883_ = !lean_is_exclusive(v___x_2864_);
if (v_isSharedCheck_2883_ == 0)
{
lean_object* v_unused_2884_; 
v_unused_2884_ = lean_ctor_get(v___x_2864_, 0);
lean_dec(v_unused_2884_);
v___x_2872_ = v___x_2864_;
v_isShared_2873_ = v_isSharedCheck_2883_;
goto v_resetjp_2871_;
}
else
{
lean_inc(v_borrows_2870_);
lean_dec(v___x_2864_);
v___x_2872_ = lean_box(0);
v_isShared_2873_ = v_isSharedCheck_2883_;
goto v_resetjp_2871_;
}
v___jp_2865_:
{
lean_object* v___x_2867_; 
if (v_isShared_2837_ == 0)
{
v___x_2867_ = v___x_2836_;
goto v_reusejp_2866_;
}
else
{
lean_object* v_reuseFailAlloc_2869_; 
v_reuseFailAlloc_2869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2869_, 0, v_fst_2833_);
lean_ctor_set(v_reuseFailAlloc_2869_, 1, v_snd_2834_);
v___x_2867_ = v_reuseFailAlloc_2869_;
goto v_reusejp_2866_;
}
v_reusejp_2866_:
{
v_a_2824_ = v_tail_2832_;
v_a_2825_ = v___x_2867_;
goto _start;
}
}
v_resetjp_2871_:
{
uint8_t v___x_2874_; 
v___x_2874_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_2870_, v_key_2831_);
lean_dec_ref(v_borrows_2870_);
if (v___x_2874_ == 0)
{
lean_del_object(v___x_2872_);
lean_dec_ref(v___x_2841_);
goto v___jp_2865_;
}
else
{
uint8_t v___x_2875_; 
v___x_2875_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_2840_, v_key_2831_);
if (v___x_2875_ == 0)
{
lean_object* v_idx_2876_; lean_object* v___x_2878_; 
lean_del_object(v___x_2836_);
v_idx_2876_ = lean_ctor_get(v___x_2841_, 0);
lean_inc(v_idx_2876_);
lean_dec_ref(v___x_2841_);
lean_inc(v_key_2831_);
if (v_isShared_2873_ == 0)
{
lean_ctor_set(v___x_2872_, 1, v_idx_2876_);
lean_ctor_set(v___x_2872_, 0, v_key_2831_);
v___x_2878_ = v___x_2872_;
goto v_reusejp_2877_;
}
else
{
lean_object* v_reuseFailAlloc_2882_; 
v_reuseFailAlloc_2882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2882_, 0, v_key_2831_);
lean_ctor_set(v_reuseFailAlloc_2882_, 1, v_idx_2876_);
v___x_2878_ = v_reuseFailAlloc_2882_;
goto v_reusejp_2877_;
}
v_reusejp_2877_:
{
lean_object* v___x_2879_; lean_object* v___x_2880_; 
v___x_2879_ = lean_array_push(v_fst_2833_, v___x_2878_);
v___x_2880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2880_, 0, v___x_2879_);
lean_ctor_set(v___x_2880_, 1, v_snd_2834_);
v_a_2824_ = v_tail_2832_;
v_a_2825_ = v___x_2880_;
goto _start;
}
}
else
{
lean_del_object(v___x_2872_);
lean_dec_ref(v___x_2841_);
goto v___jp_2865_;
}
}
}
}
}
}
else
{
lean_object* v___x_2829_; lean_object* v___x_2830_; 
v___x_2829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2829_, 0, v_a_2825_);
v___x_2830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2830_, 0, v___x_2829_);
return v___x_2830_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg___boxed(lean_object* v_altLiveVars_2886_, lean_object* v_a_2887_, lean_object* v_a_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_){
_start:
{
lean_object* v_res_2892_; 
v_res_2892_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(v_altLiveVars_2886_, v_a_2887_, v_a_2888_, v___y_2889_, v___y_2890_);
lean_dec(v___y_2890_);
lean_dec_ref(v___y_2889_);
lean_dec(v_a_2887_);
lean_dec_ref(v_altLiveVars_2886_);
return v_res_2892_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(lean_object* v_altLiveVars_2893_, lean_object* v_as_2894_, size_t v_sz_2895_, size_t v_i_2896_, lean_object* v_b_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_, lean_object* v___y_2902_, lean_object* v___y_2903_){
_start:
{
uint8_t v___x_2905_; 
v___x_2905_ = lean_usize_dec_lt(v_i_2896_, v_sz_2895_);
if (v___x_2905_ == 0)
{
lean_object* v___x_2906_; 
v___x_2906_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2906_, 0, v_b_2897_);
return v___x_2906_;
}
else
{
lean_object* v_a_2907_; lean_object* v___x_2908_; 
v_a_2907_ = lean_array_uget_borrowed(v_as_2894_, v_i_2896_);
v___x_2908_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(v_altLiveVars_2893_, v_a_2907_, v_b_2897_, v___y_2898_, v___y_2899_);
if (lean_ptr_tag(v___x_2908_) == 0)
{
lean_object* v_a_2909_; lean_object* v___x_2911_; uint8_t v_isShared_2912_; uint8_t v_isSharedCheck_2921_; 
v_a_2909_ = lean_ctor_get(v___x_2908_, 0);
v_isSharedCheck_2921_ = !lean_is_exclusive(v___x_2908_);
if (v_isSharedCheck_2921_ == 0)
{
v___x_2911_ = v___x_2908_;
v_isShared_2912_ = v_isSharedCheck_2921_;
goto v_resetjp_2910_;
}
else
{
lean_inc(v_a_2909_);
lean_dec(v___x_2908_);
v___x_2911_ = lean_box(0);
v_isShared_2912_ = v_isSharedCheck_2921_;
goto v_resetjp_2910_;
}
v_resetjp_2910_:
{
if (lean_obj_tag(v_a_2909_) == 0)
{
lean_object* v_a_2913_; lean_object* v___x_2915_; 
v_a_2913_ = lean_ctor_get(v_a_2909_, 0);
lean_inc(v_a_2913_);
lean_dec_ref_known(v_a_2909_, 1);
if (v_isShared_2912_ == 0)
{
lean_ctor_set(v___x_2911_, 0, v_a_2913_);
v___x_2915_ = v___x_2911_;
goto v_reusejp_2914_;
}
else
{
lean_object* v_reuseFailAlloc_2916_; 
v_reuseFailAlloc_2916_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2916_, 0, v_a_2913_);
v___x_2915_ = v_reuseFailAlloc_2916_;
goto v_reusejp_2914_;
}
v_reusejp_2914_:
{
return v___x_2915_;
}
}
else
{
lean_object* v_a_2917_; size_t v___x_2918_; size_t v___x_2919_; 
lean_del_object(v___x_2911_);
v_a_2917_ = lean_ctor_get(v_a_2909_, 0);
lean_inc(v_a_2917_);
lean_dec_ref_known(v_a_2909_, 1);
v___x_2918_ = ((size_t)1ULL);
v___x_2919_ = lean_usize_add(v_i_2896_, v___x_2918_);
v_i_2896_ = v___x_2919_;
v_b_2897_ = v_a_2917_;
goto _start;
}
}
}
else
{
lean_object* v_a_2922_; lean_object* v___x_2924_; uint8_t v_isShared_2925_; uint8_t v_isSharedCheck_2929_; 
v_a_2922_ = lean_ctor_get(v___x_2908_, 0);
v_isSharedCheck_2929_ = !lean_is_exclusive(v___x_2908_);
if (v_isSharedCheck_2929_ == 0)
{
v___x_2924_ = v___x_2908_;
v_isShared_2925_ = v_isSharedCheck_2929_;
goto v_resetjp_2923_;
}
else
{
lean_inc(v_a_2922_);
lean_dec(v___x_2908_);
v___x_2924_ = lean_box(0);
v_isShared_2925_ = v_isSharedCheck_2929_;
goto v_resetjp_2923_;
}
v_resetjp_2923_:
{
lean_object* v___x_2927_; 
if (v_isShared_2925_ == 0)
{
v___x_2927_ = v___x_2924_;
goto v_reusejp_2926_;
}
else
{
lean_object* v_reuseFailAlloc_2928_; 
v_reuseFailAlloc_2928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2928_, 0, v_a_2922_);
v___x_2927_ = v_reuseFailAlloc_2928_;
goto v_reusejp_2926_;
}
v_reusejp_2926_:
{
return v___x_2927_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1___boxed(lean_object* v_altLiveVars_2930_, lean_object* v_as_2931_, lean_object* v_sz_2932_, lean_object* v_i_2933_, lean_object* v_b_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_, lean_object* v___y_2940_, lean_object* v___y_2941_){
_start:
{
size_t v_sz_boxed_2942_; size_t v_i_boxed_2943_; lean_object* v_res_2944_; 
v_sz_boxed_2942_ = lean_unbox_usize(v_sz_2932_);
lean_dec(v_sz_2932_);
v_i_boxed_2943_ = lean_unbox_usize(v_i_2933_);
lean_dec(v_i_2933_);
v_res_2944_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(v_altLiveVars_2930_, v_as_2931_, v_sz_boxed_2942_, v_i_boxed_2943_, v_b_2934_, v___y_2935_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_, v___y_2940_);
lean_dec(v___y_2940_);
lean_dec_ref(v___y_2939_);
lean_dec(v___y_2938_);
lean_dec_ref(v___y_2937_);
lean_dec(v___y_2936_);
lean_dec_ref(v___y_2935_);
lean_dec_ref(v_as_2931_);
lean_dec_ref(v_altLiveVars_2930_);
return v_res_2944_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(lean_object* v_as_2945_, size_t v_i_2946_, size_t v_stop_2947_, lean_object* v_b_2948_, lean_object* v___y_2949_){
_start:
{
uint8_t v___x_2951_; 
v___x_2951_ = lean_usize_dec_eq(v_i_2946_, v_stop_2947_);
if (v___x_2951_ == 0)
{
lean_object* v___x_2952_; lean_object* v_fst_2953_; lean_object* v___x_2954_; 
v___x_2952_ = lean_array_uget_borrowed(v_as_2945_, v_i_2946_);
v_fst_2953_ = lean_ctor_get(v___x_2952_, 0);
lean_inc(v_fst_2953_);
v___x_2954_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fst_2953_, v_b_2948_, v___y_2949_);
if (lean_ptr_tag(v___x_2954_) == 0)
{
lean_object* v_a_2955_; size_t v___x_2956_; size_t v___x_2957_; 
v_a_2955_ = lean_ctor_get(v___x_2954_, 0);
lean_inc(v_a_2955_);
lean_dec_ref_known(v___x_2954_, 1);
v___x_2956_ = ((size_t)1ULL);
v___x_2957_ = lean_usize_add(v_i_2946_, v___x_2956_);
v_i_2946_ = v___x_2957_;
v_b_2948_ = v_a_2955_;
goto _start;
}
else
{
return v___x_2954_;
}
}
else
{
lean_object* v___x_2959_; 
v___x_2959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2959_, 0, v_b_2948_);
return v___x_2959_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg___boxed(lean_object* v_as_2960_, lean_object* v_i_2961_, lean_object* v_stop_2962_, lean_object* v_b_2963_, lean_object* v___y_2964_, lean_object* v___y_2965_){
_start:
{
size_t v_i_boxed_2966_; size_t v_stop_boxed_2967_; lean_object* v_res_2968_; 
v_i_boxed_2966_ = lean_unbox_usize(v_i_2961_);
lean_dec(v_i_2961_);
v_stop_boxed_2967_ = lean_unbox_usize(v_stop_2962_);
lean_dec(v_stop_2962_);
v_res_2968_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(v_as_2960_, v_i_boxed_2966_, v_stop_boxed_2967_, v_b_2963_, v___y_2964_);
lean_dec_ref(v___y_2964_);
lean_dec_ref(v_as_2960_);
return v_res_2968_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(lean_object* v_as_2969_, size_t v_i_2970_, size_t v_stop_2971_, lean_object* v_b_2972_, lean_object* v___y_2973_){
_start:
{
uint8_t v___x_2975_; 
v___x_2975_ = lean_usize_dec_eq(v_i_2970_, v_stop_2971_);
if (v___x_2975_ == 0)
{
lean_object* v___x_2976_; lean_object* v_fst_2977_; lean_object* v_varMap_2978_; lean_object* v___x_2979_; uint8_t v_isDefiniteRef_2980_; uint8_t v_persistent_2981_; lean_object* v___x_2982_; uint8_t v___y_2984_; 
v___x_2976_ = lean_array_uget_borrowed(v_as_2969_, v_i_2970_);
v_fst_2977_ = lean_ctor_get(v___x_2976_, 0);
v_varMap_2978_ = lean_ctor_get(v___y_2973_, 3);
v___x_2979_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_2978_, v_fst_2977_);
v_isDefiniteRef_2980_ = lean_ctor_get_uint8(v___x_2979_, sizeof(void*)*2 + 1);
v_persistent_2981_ = lean_ctor_get_uint8(v___x_2979_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_2979_);
v___x_2982_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_2980_ == 0)
{
uint8_t v___x_2989_; 
v___x_2989_ = 1;
v___y_2984_ = v___x_2989_;
goto v___jp_2983_;
}
else
{
v___y_2984_ = v___x_2975_;
goto v___jp_2983_;
}
v___jp_2983_:
{
lean_object* v___x_2985_; size_t v___x_2986_; size_t v___x_2987_; 
lean_inc(v_fst_2977_);
v___x_2985_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_2985_, 0, v_fst_2977_);
lean_ctor_set(v___x_2985_, 1, v___x_2982_);
lean_ctor_set(v___x_2985_, 2, v_b_2972_);
lean_ctor_set_uint8(v___x_2985_, sizeof(void*)*3, v___y_2984_);
lean_ctor_set_uint8(v___x_2985_, sizeof(void*)*3 + 1, v_persistent_2981_);
v___x_2986_ = ((size_t)1ULL);
v___x_2987_ = lean_usize_add(v_i_2970_, v___x_2986_);
v_i_2970_ = v___x_2987_;
v_b_2972_ = v___x_2985_;
goto _start;
}
}
else
{
lean_object* v___x_2990_; 
v___x_2990_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2990_, 0, v_b_2972_);
return v___x_2990_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg___boxed(lean_object* v_as_2991_, lean_object* v_i_2992_, lean_object* v_stop_2993_, lean_object* v_b_2994_, lean_object* v___y_2995_, lean_object* v___y_2996_){
_start:
{
size_t v_i_boxed_2997_; size_t v_stop_boxed_2998_; lean_object* v_res_2999_; 
v_i_boxed_2997_ = lean_unbox_usize(v_i_2992_);
lean_dec(v_i_2992_);
v_stop_boxed_2998_ = lean_unbox_usize(v_stop_2993_);
lean_dec(v_stop_2993_);
v_res_2999_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(v_as_2991_, v_i_boxed_2997_, v_stop_boxed_2998_, v_b_2994_, v___y_2995_);
lean_dec_ref(v___y_2995_);
lean_dec_ref(v_as_2991_);
return v_res_2999_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(lean_object* v_altLiveVars_3004_, lean_object* v_k_3005_, lean_object* v_a_3006_, lean_object* v_a_3007_, lean_object* v_a_3008_, lean_object* v_a_3009_, lean_object* v_a_3010_, lean_object* v_a_3011_){
_start:
{
lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v_vars_3015_; lean_object* v___x_3016_; lean_object* v_buckets_3017_; size_t v_sz_3018_; size_t v___x_3019_; lean_object* v___y_3021_; lean_object* v___y_3022_; lean_object* v___y_3023_; lean_object* v___x_3028_; 
v___x_3013_ = lean_unsigned_to_nat(0u);
v___x_3014_ = lean_st_ref_get(v_a_3007_);
v_vars_3015_ = lean_ctor_get(v___x_3014_, 0);
lean_inc_ref(v_vars_3015_);
lean_dec(v___x_3014_);
v___x_3016_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__1));
v_buckets_3017_ = lean_ctor_get(v_vars_3015_, 1);
lean_inc_ref(v_buckets_3017_);
lean_dec_ref(v_vars_3015_);
v_sz_3018_ = lean_array_size(v_buckets_3017_);
v___x_3019_ = ((size_t)0ULL);
v___x_3028_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(v_altLiveVars_3004_, v_buckets_3017_, v_sz_3018_, v___x_3019_, v___x_3016_, v_a_3006_, v_a_3007_, v_a_3008_, v_a_3009_, v_a_3010_, v_a_3011_);
lean_dec_ref(v_buckets_3017_);
if (lean_ptr_tag(v___x_3028_) == 0)
{
lean_object* v_a_3029_; lean_object* v___x_3031_; uint8_t v_isShared_3032_; uint8_t v_isSharedCheck_3078_; 
v_a_3029_ = lean_ctor_get(v___x_3028_, 0);
v_isSharedCheck_3078_ = !lean_is_exclusive(v___x_3028_);
if (v_isSharedCheck_3078_ == 0)
{
v___x_3031_ = v___x_3028_;
v_isShared_3032_ = v_isSharedCheck_3078_;
goto v_resetjp_3030_;
}
else
{
lean_inc(v_a_3029_);
lean_dec(v___x_3028_);
v___x_3031_ = lean_box(0);
v_isShared_3032_ = v_isSharedCheck_3078_;
goto v_resetjp_3030_;
}
v_resetjp_3030_:
{
lean_object* v_fst_3033_; lean_object* v_snd_3034_; lean_object* v___y_3036_; lean_object* v___y_3037_; lean_object* v___y_3038_; lean_object* v___y_3039_; lean_object* v___y_3040_; lean_object* v___y_3043_; lean_object* v___y_3044_; lean_object* v___y_3045_; lean_object* v___y_3046_; lean_object* v___y_3047_; lean_object* v___x_3049_; lean_object* v___y_3051_; lean_object* v_a_3052_; lean_object* v___y_3058_; lean_object* v___x_3067_; lean_object* v___y_3069_; lean_object* v___y_3070_; uint8_t v___x_3072_; 
v_fst_3033_ = lean_ctor_get(v_a_3029_, 0);
lean_inc(v_fst_3033_);
v_snd_3034_ = lean_ctor_get(v_a_3029_, 1);
lean_inc(v_snd_3034_);
lean_dec(v_a_3029_);
v___x_3049_ = lean_unsigned_to_nat(1u);
v___x_3067_ = lean_array_get_size(v_snd_3034_);
v___x_3072_ = lean_nat_dec_eq(v___x_3067_, v___x_3013_);
if (v___x_3072_ == 0)
{
lean_object* v___x_3073_; lean_object* v___y_3075_; uint8_t v___x_3077_; 
v___x_3073_ = lean_nat_sub(v___x_3067_, v___x_3049_);
v___x_3077_ = lean_nat_dec_le(v___x_3013_, v___x_3073_);
if (v___x_3077_ == 0)
{
lean_inc(v___x_3073_);
v___y_3075_ = v___x_3073_;
goto v___jp_3074_;
}
else
{
v___y_3075_ = v___x_3013_;
goto v___jp_3074_;
}
v___jp_3074_:
{
uint8_t v___x_3076_; 
v___x_3076_ = lean_nat_dec_le(v___y_3075_, v___x_3073_);
if (v___x_3076_ == 0)
{
lean_dec(v___x_3073_);
lean_inc(v___y_3075_);
v___y_3069_ = v___y_3075_;
v___y_3070_ = v___y_3075_;
goto v___jp_3068_;
}
else
{
v___y_3069_ = v___y_3075_;
v___y_3070_ = v___x_3073_;
goto v___jp_3068_;
}
}
}
else
{
v___y_3058_ = v_snd_3034_;
goto v___jp_3057_;
}
v___jp_3035_:
{
lean_object* v___x_3041_; 
v___x_3041_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v___y_3037_, v_fst_3033_, v___y_3036_, v___y_3040_);
lean_dec(v___y_3040_);
lean_dec(v___y_3037_);
v___y_3021_ = v___y_3038_;
v___y_3022_ = v___y_3039_;
v___y_3023_ = v___x_3041_;
goto v___jp_3020_;
}
v___jp_3042_:
{
uint8_t v___x_3048_; 
v___x_3048_ = lean_nat_dec_le(v___y_3047_, v___y_3045_);
if (v___x_3048_ == 0)
{
lean_dec(v___y_3045_);
lean_inc(v___y_3047_);
v___y_3036_ = v___y_3047_;
v___y_3037_ = v___y_3043_;
v___y_3038_ = v___y_3044_;
v___y_3039_ = v___y_3046_;
v___y_3040_ = v___y_3047_;
goto v___jp_3035_;
}
else
{
v___y_3036_ = v___y_3047_;
v___y_3037_ = v___y_3043_;
v___y_3038_ = v___y_3044_;
v___y_3039_ = v___y_3046_;
v___y_3040_ = v___y_3045_;
goto v___jp_3035_;
}
}
v___jp_3050_:
{
lean_object* v___x_3053_; uint8_t v___x_3054_; 
v___x_3053_ = lean_array_get_size(v_fst_3033_);
v___x_3054_ = lean_nat_dec_eq(v___x_3053_, v___x_3013_);
if (v___x_3054_ == 0)
{
lean_object* v___x_3055_; uint8_t v___x_3056_; 
v___x_3055_ = lean_nat_sub(v___x_3053_, v___x_3049_);
v___x_3056_ = lean_nat_dec_le(v___x_3013_, v___x_3055_);
if (v___x_3056_ == 0)
{
lean_inc(v___x_3055_);
v___y_3043_ = v___x_3053_;
v___y_3044_ = v___y_3051_;
v___y_3045_ = v___x_3055_;
v___y_3046_ = v_a_3052_;
v___y_3047_ = v___x_3055_;
goto v___jp_3042_;
}
else
{
v___y_3043_ = v___x_3053_;
v___y_3044_ = v___y_3051_;
v___y_3045_ = v___x_3055_;
v___y_3046_ = v_a_3052_;
v___y_3047_ = v___x_3013_;
goto v___jp_3042_;
}
}
else
{
v___y_3021_ = v___y_3051_;
v___y_3022_ = v_a_3052_;
v___y_3023_ = v_fst_3033_;
goto v___jp_3020_;
}
}
v___jp_3057_:
{
lean_object* v___x_3059_; uint8_t v___x_3060_; 
v___x_3059_ = lean_array_get_size(v___y_3058_);
v___x_3060_ = lean_nat_dec_lt(v___x_3013_, v___x_3059_);
if (v___x_3060_ == 0)
{
lean_object* v___x_3062_; 
lean_dec_ref(v___y_3058_);
lean_inc_ref(v_k_3005_);
if (v_isShared_3032_ == 0)
{
lean_ctor_set(v___x_3031_, 0, v_k_3005_);
v___x_3062_ = v___x_3031_;
goto v_reusejp_3061_;
}
else
{
lean_object* v_reuseFailAlloc_3063_; 
v_reuseFailAlloc_3063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3063_, 0, v_k_3005_);
v___x_3062_ = v_reuseFailAlloc_3063_;
goto v_reusejp_3061_;
}
v_reusejp_3061_:
{
v___y_3051_ = v___x_3062_;
v_a_3052_ = v_k_3005_;
goto v___jp_3050_;
}
}
else
{
size_t v___x_3064_; lean_object* v___x_3065_; 
lean_del_object(v___x_3031_);
v___x_3064_ = lean_usize_of_nat(v___x_3059_);
v___x_3065_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(v___y_3058_, v___x_3019_, v___x_3064_, v_k_3005_, v_a_3006_);
lean_dec_ref(v___y_3058_);
if (lean_ptr_tag(v___x_3065_) == 0)
{
lean_object* v_a_3066_; 
v_a_3066_ = lean_ctor_get(v___x_3065_, 0);
lean_inc(v_a_3066_);
v___y_3051_ = v___x_3065_;
v_a_3052_ = v_a_3066_;
goto v___jp_3050_;
}
else
{
lean_dec(v_fst_3033_);
return v___x_3065_;
}
}
}
v___jp_3068_:
{
lean_object* v___x_3071_; 
v___x_3071_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v___x_3067_, v_snd_3034_, v___y_3069_, v___y_3070_);
lean_dec(v___y_3070_);
v___y_3058_ = v___x_3071_;
goto v___jp_3057_;
}
}
}
else
{
lean_object* v_a_3079_; lean_object* v___x_3081_; uint8_t v_isShared_3082_; uint8_t v_isSharedCheck_3086_; 
lean_dec_ref(v_k_3005_);
v_a_3079_ = lean_ctor_get(v___x_3028_, 0);
v_isSharedCheck_3086_ = !lean_is_exclusive(v___x_3028_);
if (v_isSharedCheck_3086_ == 0)
{
v___x_3081_ = v___x_3028_;
v_isShared_3082_ = v_isSharedCheck_3086_;
goto v_resetjp_3080_;
}
else
{
lean_inc(v_a_3079_);
lean_dec(v___x_3028_);
v___x_3081_ = lean_box(0);
v_isShared_3082_ = v_isSharedCheck_3086_;
goto v_resetjp_3080_;
}
v_resetjp_3080_:
{
lean_object* v___x_3084_; 
if (v_isShared_3082_ == 0)
{
v___x_3084_ = v___x_3081_;
goto v_reusejp_3083_;
}
else
{
lean_object* v_reuseFailAlloc_3085_; 
v_reuseFailAlloc_3085_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3085_, 0, v_a_3079_);
v___x_3084_ = v_reuseFailAlloc_3085_;
goto v_reusejp_3083_;
}
v_reusejp_3083_:
{
return v___x_3084_;
}
}
}
v___jp_3020_:
{
lean_object* v___x_3024_; uint8_t v___x_3025_; 
v___x_3024_ = lean_array_get_size(v___y_3023_);
v___x_3025_ = lean_nat_dec_lt(v___x_3013_, v___x_3024_);
if (v___x_3025_ == 0)
{
lean_dec_ref(v___y_3023_);
lean_dec_ref(v___y_3022_);
return v___y_3021_;
}
else
{
size_t v___x_3026_; lean_object* v___x_3027_; 
lean_dec_ref(v___y_3021_);
v___x_3026_ = lean_usize_of_nat(v___x_3024_);
v___x_3027_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(v___y_3023_, v___x_3019_, v___x_3026_, v___y_3022_, v_a_3006_);
lean_dec_ref(v___y_3023_);
return v___x_3027_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___boxed(lean_object* v_altLiveVars_3087_, lean_object* v_k_3088_, lean_object* v_a_3089_, lean_object* v_a_3090_, lean_object* v_a_3091_, lean_object* v_a_3092_, lean_object* v_a_3093_, lean_object* v_a_3094_, lean_object* v_a_3095_){
_start:
{
lean_object* v_res_3096_; 
v_res_3096_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(v_altLiveVars_3087_, v_k_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_, v_a_3093_, v_a_3094_);
lean_dec(v_a_3094_);
lean_dec_ref(v_a_3093_);
lean_dec(v_a_3092_);
lean_dec_ref(v_a_3091_);
lean_dec(v_a_3090_);
lean_dec_ref(v_a_3089_);
lean_dec_ref(v_altLiveVars_3087_);
return v_res_3096_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0(lean_object* v_altLiveVars_3097_, lean_object* v_a_3098_, lean_object* v_a_3099_, lean_object* v___y_3100_, lean_object* v___y_3101_, lean_object* v___y_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_, lean_object* v___y_3105_){
_start:
{
lean_object* v___x_3107_; 
v___x_3107_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(v_altLiveVars_3097_, v_a_3098_, v_a_3099_, v___y_3100_, v___y_3101_);
return v___x_3107_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___boxed(lean_object* v_altLiveVars_3108_, lean_object* v_a_3109_, lean_object* v_a_3110_, lean_object* v___y_3111_, lean_object* v___y_3112_, lean_object* v___y_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_, lean_object* v___y_3116_, lean_object* v___y_3117_){
_start:
{
lean_object* v_res_3118_; 
v_res_3118_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0(v_altLiveVars_3108_, v_a_3109_, v_a_3110_, v___y_3111_, v___y_3112_, v___y_3113_, v___y_3114_, v___y_3115_, v___y_3116_);
lean_dec(v___y_3116_);
lean_dec_ref(v___y_3115_);
lean_dec(v___y_3114_);
lean_dec_ref(v___y_3113_);
lean_dec(v___y_3112_);
lean_dec_ref(v___y_3111_);
lean_dec(v_a_3109_);
lean_dec_ref(v_altLiveVars_3108_);
return v_res_3118_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2(lean_object* v_as_3119_, size_t v_i_3120_, size_t v_stop_3121_, lean_object* v_b_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_, lean_object* v___y_3127_, lean_object* v___y_3128_){
_start:
{
lean_object* v___x_3130_; 
v___x_3130_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(v_as_3119_, v_i_3120_, v_stop_3121_, v_b_3122_, v___y_3123_);
return v___x_3130_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___boxed(lean_object* v_as_3131_, lean_object* v_i_3132_, lean_object* v_stop_3133_, lean_object* v_b_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_, lean_object* v___y_3139_, lean_object* v___y_3140_, lean_object* v___y_3141_){
_start:
{
size_t v_i_boxed_3142_; size_t v_stop_boxed_3143_; lean_object* v_res_3144_; 
v_i_boxed_3142_ = lean_unbox_usize(v_i_3132_);
lean_dec(v_i_3132_);
v_stop_boxed_3143_ = lean_unbox_usize(v_stop_3133_);
lean_dec(v_stop_3133_);
v_res_3144_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2(v_as_3131_, v_i_boxed_3142_, v_stop_boxed_3143_, v_b_3134_, v___y_3135_, v___y_3136_, v___y_3137_, v___y_3138_, v___y_3139_, v___y_3140_);
lean_dec(v___y_3140_);
lean_dec_ref(v___y_3139_);
lean_dec(v___y_3138_);
lean_dec_ref(v___y_3137_);
lean_dec(v___y_3136_);
lean_dec_ref(v___y_3135_);
lean_dec_ref(v_as_3131_);
return v_res_3144_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3(lean_object* v_n_3145_, lean_object* v_as_3146_, lean_object* v_lo_3147_, lean_object* v_hi_3148_, lean_object* v_w_3149_, lean_object* v_hlo_3150_, lean_object* v_hhi_3151_){
_start:
{
lean_object* v___x_3152_; 
v___x_3152_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_n_3145_, v_as_3146_, v_lo_3147_, v_hi_3148_);
return v___x_3152_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___boxed(lean_object* v_n_3153_, lean_object* v_as_3154_, lean_object* v_lo_3155_, lean_object* v_hi_3156_, lean_object* v_w_3157_, lean_object* v_hlo_3158_, lean_object* v_hhi_3159_){
_start:
{
lean_object* v_res_3160_; 
v_res_3160_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3(v_n_3153_, v_as_3154_, v_lo_3155_, v_hi_3156_, v_w_3157_, v_hlo_3158_, v_hhi_3159_);
lean_dec(v_hi_3156_);
lean_dec(v_n_3153_);
return v_res_3160_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4(lean_object* v_as_3161_, size_t v_i_3162_, size_t v_stop_3163_, lean_object* v_b_3164_, lean_object* v___y_3165_, lean_object* v___y_3166_, lean_object* v___y_3167_, lean_object* v___y_3168_, lean_object* v___y_3169_, lean_object* v___y_3170_){
_start:
{
lean_object* v___x_3172_; 
v___x_3172_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(v_as_3161_, v_i_3162_, v_stop_3163_, v_b_3164_, v___y_3165_);
return v___x_3172_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___boxed(lean_object* v_as_3173_, lean_object* v_i_3174_, lean_object* v_stop_3175_, lean_object* v_b_3176_, lean_object* v___y_3177_, lean_object* v___y_3178_, lean_object* v___y_3179_, lean_object* v___y_3180_, lean_object* v___y_3181_, lean_object* v___y_3182_, lean_object* v___y_3183_){
_start:
{
size_t v_i_boxed_3184_; size_t v_stop_boxed_3185_; lean_object* v_res_3186_; 
v_i_boxed_3184_ = lean_unbox_usize(v_i_3174_);
lean_dec(v_i_3174_);
v_stop_boxed_3185_ = lean_unbox_usize(v_stop_3175_);
lean_dec(v_stop_3175_);
v_res_3186_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4(v_as_3173_, v_i_boxed_3184_, v_stop_boxed_3185_, v_b_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_, v___y_3181_, v___y_3182_);
lean_dec(v___y_3182_);
lean_dec_ref(v___y_3181_);
lean_dec(v___y_3180_);
lean_dec_ref(v___y_3179_);
lean_dec(v___y_3178_);
lean_dec_ref(v___y_3177_);
lean_dec_ref(v_as_3173_);
return v_res_3186_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3(lean_object* v_n_3187_, lean_object* v_lo_3188_, lean_object* v_hi_3189_, lean_object* v_hhi_3190_, lean_object* v_pivot_3191_, lean_object* v_as_3192_, lean_object* v_i_3193_, lean_object* v_k_3194_, lean_object* v_ilo_3195_, lean_object* v_ik_3196_, lean_object* v_w_3197_){
_start:
{
lean_object* v___x_3198_; 
v___x_3198_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___redArg(v_hi_3189_, v_pivot_3191_, v_as_3192_, v_i_3193_, v_k_3194_);
return v___x_3198_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___boxed(lean_object* v_n_3199_, lean_object* v_lo_3200_, lean_object* v_hi_3201_, lean_object* v_hhi_3202_, lean_object* v_pivot_3203_, lean_object* v_as_3204_, lean_object* v_i_3205_, lean_object* v_k_3206_, lean_object* v_ilo_3207_, lean_object* v_ik_3208_, lean_object* v_w_3209_){
_start:
{
lean_object* v_res_3210_; 
v_res_3210_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3(v_n_3199_, v_lo_3200_, v_hi_3201_, v_hhi_3202_, v_pivot_3203_, v_as_3204_, v_i_3205_, v_k_3206_, v_ilo_3207_, v_ik_3208_, v_w_3209_);
lean_dec_ref(v_pivot_3203_);
lean_dec(v_hi_3201_);
lean_dec(v_lo_3200_);
lean_dec(v_n_3199_);
return v_res_3210_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(lean_object* v_args_3211_, lean_object* v_x_3212_, lean_object* v_n_3213_, lean_object* v_i_3214_){
_start:
{
lean_object* v_zero_3215_; uint8_t v_isZero_3216_; 
v_zero_3215_ = lean_unsigned_to_nat(0u);
v_isZero_3216_ = lean_nat_dec_eq(v_i_3214_, v_zero_3215_);
if (v_isZero_3216_ == 1)
{
lean_dec(v_i_3214_);
return v_isZero_3216_;
}
else
{
lean_object* v___x_3217_; lean_object* v___x_3218_; lean_object* v___x_3219_; uint8_t v___x_3220_; 
v___x_3217_ = lean_box(0);
v___x_3218_ = lean_nat_sub(v_n_3213_, v_i_3214_);
v___x_3219_ = lean_array_get_borrowed(v___x_3217_, v_args_3211_, v___x_3218_);
lean_dec(v___x_3218_);
v___x_3220_ = l_Lean_Compiler_LCNF_instBEqArg_beq___redArg(v___x_3219_, v_x_3212_);
if (v___x_3220_ == 0)
{
lean_object* v_one_3221_; lean_object* v_n_3222_; 
v_one_3221_ = lean_unsigned_to_nat(1u);
v_n_3222_ = lean_nat_sub(v_i_3214_, v_one_3221_);
lean_dec(v_i_3214_);
v_i_3214_ = v_n_3222_;
goto _start;
}
else
{
lean_dec(v_i_3214_);
return v_isZero_3216_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg___boxed(lean_object* v_args_3224_, lean_object* v_x_3225_, lean_object* v_n_3226_, lean_object* v_i_3227_){
_start:
{
uint8_t v_res_3228_; lean_object* v_r_3229_; 
v_res_3228_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(v_args_3224_, v_x_3225_, v_n_3226_, v_i_3227_);
lean_dec(v_n_3226_);
lean_dec(v_x_3225_);
lean_dec_ref(v_args_3224_);
v_r_3229_ = lean_box(v_res_3228_);
return v_r_3229_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(lean_object* v_args_3230_, lean_object* v_i_3231_){
_start:
{
lean_object* v___x_3232_; lean_object* v_x_3233_; uint8_t v___x_3234_; 
v___x_3232_ = lean_box(0);
v_x_3233_ = lean_array_get_borrowed(v___x_3232_, v_args_3230_, v_i_3231_);
lean_inc(v_i_3231_);
v___x_3234_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(v_args_3230_, v_x_3233_, v_i_3231_, v_i_3231_);
lean_dec(v_i_3231_);
return v___x_3234_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc___boxed(lean_object* v_args_3235_, lean_object* v_i_3236_){
_start:
{
uint8_t v_res_3237_; lean_object* v_r_3238_; 
v_res_3237_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(v_args_3235_, v_i_3236_);
lean_dec_ref(v_args_3235_);
v_r_3238_ = lean_box(v_res_3237_);
return v_r_3238_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0(lean_object* v_args_3239_, lean_object* v_x_3240_, lean_object* v_n_3241_, lean_object* v_i_3242_, lean_object* v_a_3243_){
_start:
{
uint8_t v___x_3244_; 
v___x_3244_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(v_args_3239_, v_x_3240_, v_n_3241_, v_i_3242_);
return v___x_3244_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___boxed(lean_object* v_args_3245_, lean_object* v_x_3246_, lean_object* v_n_3247_, lean_object* v_i_3248_, lean_object* v_a_3249_){
_start:
{
uint8_t v_res_3250_; lean_object* v_r_3251_; 
v_res_3250_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0(v_args_3245_, v_x_3246_, v_n_3247_, v_i_3248_, v_a_3249_);
lean_dec(v_n_3247_);
lean_dec(v_x_3246_);
lean_dec_ref(v_args_3245_);
v_r_3251_ = lean_box(v_res_3250_);
return v_r_3251_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(lean_object* v_args_3252_, lean_object* v_arg_3253_, lean_object* v_consumeParamPred_3254_, lean_object* v_n_3255_, lean_object* v_i_3256_){
_start:
{
lean_object* v_zero_3257_; uint8_t v_isZero_3258_; 
v_zero_3257_ = lean_unsigned_to_nat(0u);
v_isZero_3258_ = lean_nat_dec_eq(v_i_3256_, v_zero_3257_);
if (v_isZero_3258_ == 1)
{
uint8_t v___x_3259_; 
lean_dec(v_i_3256_);
lean_dec_ref(v_consumeParamPred_3254_);
v___x_3259_ = 0;
return v___x_3259_;
}
else
{
lean_object* v_one_3260_; lean_object* v_n_3261_; lean_object* v___x_3262_; lean_object* v_arg_x27_3263_; 
v_one_3260_ = lean_unsigned_to_nat(1u);
v_n_3261_ = lean_nat_sub(v_i_3256_, v_one_3260_);
v___x_3262_ = lean_nat_sub(v_n_3255_, v_i_3256_);
lean_dec(v_i_3256_);
v_arg_x27_3263_ = lean_array_fget_borrowed(v_args_3252_, v___x_3262_);
if (!lean_is_scalar(v_arg_x27_3263_))
{
lean_object* v_fvarId_3265_; uint8_t v___x_3266_; 
v_fvarId_3265_ = lean_ctor_get(v_arg_x27_3263_, 0);
v___x_3266_ = l_Lean_instBEqFVarId_beq(v_arg_3253_, v_fvarId_3265_);
if (v___x_3266_ == 0)
{
lean_dec(v___x_3262_);
v_i_3256_ = v_n_3261_;
goto _start;
}
else
{
lean_object* v___x_3268_; uint8_t v___x_3269_; 
lean_inc_ref(v_consumeParamPred_3254_);
v___x_3268_ = lean_apply_1(v_consumeParamPred_3254_, v___x_3262_);
v___x_3269_ = lean_unbox(v___x_3268_);
if (v___x_3269_ == 0)
{
lean_dec(v_n_3261_);
lean_dec_ref(v_consumeParamPred_3254_);
return v___x_3266_;
}
else
{
v_i_3256_ = v_n_3261_;
goto _start;
}
}
}
else
{
lean_dec(v___x_3262_);
v_i_3256_ = v_n_3261_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg___boxed(lean_object* v_args_3271_, lean_object* v_arg_3272_, lean_object* v_consumeParamPred_3273_, lean_object* v_n_3274_, lean_object* v_i_3275_){
_start:
{
uint8_t v_res_3276_; lean_object* v_r_3277_; 
v_res_3276_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(v_args_3271_, v_arg_3272_, v_consumeParamPred_3273_, v_n_3274_, v_i_3275_);
lean_dec(v_n_3274_);
lean_dec(v_arg_3272_);
lean_dec_ref(v_args_3271_);
v_r_3277_ = lean_box(v_res_3276_);
return v_r_3277_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(lean_object* v_arg_3278_, lean_object* v_args_3279_, lean_object* v_consumeParamPred_3280_){
_start:
{
lean_object* v___x_3281_; uint8_t v___x_3282_; 
v___x_3281_ = lean_array_get_size(v_args_3279_);
v___x_3282_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(v_args_3279_, v_arg_3278_, v_consumeParamPred_3280_, v___x_3281_, v___x_3281_);
return v___x_3282_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux___boxed(lean_object* v_arg_3283_, lean_object* v_args_3284_, lean_object* v_consumeParamPred_3285_){
_start:
{
uint8_t v_res_3286_; lean_object* v_r_3287_; 
v_res_3286_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(v_arg_3283_, v_args_3284_, v_consumeParamPred_3285_);
lean_dec_ref(v_args_3284_);
lean_dec(v_arg_3283_);
v_r_3287_ = lean_box(v_res_3286_);
return v_r_3287_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0(lean_object* v_args_3288_, lean_object* v_arg_3289_, lean_object* v_consumeParamPred_3290_, lean_object* v_n_3291_, lean_object* v_i_3292_, lean_object* v_a_3293_){
_start:
{
uint8_t v___x_3294_; 
v___x_3294_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(v_args_3288_, v_arg_3289_, v_consumeParamPred_3290_, v_n_3291_, v_i_3292_);
return v___x_3294_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___boxed(lean_object* v_args_3295_, lean_object* v_arg_3296_, lean_object* v_consumeParamPred_3297_, lean_object* v_n_3298_, lean_object* v_i_3299_, lean_object* v_a_3300_){
_start:
{
uint8_t v_res_3301_; lean_object* v_r_3302_; 
v_res_3301_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0(v_args_3295_, v_arg_3296_, v_consumeParamPred_3297_, v_n_3298_, v_i_3299_, v_a_3300_);
lean_dec(v_n_3298_);
lean_dec(v_arg_3296_);
lean_dec_ref(v_args_3295_);
v_r_3302_ = lean_box(v_res_3301_);
return v_r_3302_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3303_; 
v___x_3303_ = l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
return v___x_3303_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0(lean_object* v_ps_3304_, lean_object* v_i_3305_){
_start:
{
lean_object* v___x_3306_; lean_object* v___x_3307_; uint8_t v_borrow_3308_; 
v___x_3306_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0);
v___x_3307_ = lean_array_get_borrowed(v___x_3306_, v_ps_3304_, v_i_3305_);
v_borrow_3308_ = lean_ctor_get_uint8(v___x_3307_, sizeof(void*)*3);
if (v_borrow_3308_ == 0)
{
uint8_t v___x_3309_; 
v___x_3309_ = 1;
return v___x_3309_;
}
else
{
uint8_t v___x_3310_; 
v___x_3310_ = 0;
return v___x_3310_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed(lean_object* v_ps_3311_, lean_object* v_i_3312_){
_start:
{
uint8_t v_res_3313_; lean_object* v_r_3314_; 
v_res_3313_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0(v_ps_3311_, v_i_3312_);
lean_dec(v_i_3312_);
lean_dec_ref(v_ps_3311_);
v_r_3314_ = lean_box(v_res_3313_);
return v_r_3314_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(lean_object* v_arg_3315_, lean_object* v_args_3316_, lean_object* v_ps_3317_){
_start:
{
lean_object* v___f_3318_; uint8_t v___x_3319_; 
v___f_3318_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3318_, 0, v_ps_3317_);
v___x_3319_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(v_arg_3315_, v_args_3316_, v___f_3318_);
return v___x_3319_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___boxed(lean_object* v_arg_3320_, lean_object* v_args_3321_, lean_object* v_ps_3322_){
_start:
{
uint8_t v_res_3323_; lean_object* v_r_3324_; 
v_res_3323_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(v_arg_3320_, v_args_3321_, v_ps_3322_);
lean_dec_ref(v_args_3321_);
lean_dec(v_arg_3320_);
v_r_3324_ = lean_box(v_res_3323_);
return v_r_3324_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(lean_object* v_upperBound_3325_, lean_object* v_args_3326_, lean_object* v_arg_3327_, lean_object* v_consumeParamPred_3328_, lean_object* v_a_3329_, lean_object* v_b_3330_){
_start:
{
lean_object* v_a_3332_; uint8_t v___x_3336_; 
v___x_3336_ = lean_nat_dec_lt(v_a_3329_, v_upperBound_3325_);
if (v___x_3336_ == 0)
{
lean_dec(v_a_3329_);
lean_dec_ref(v_consumeParamPred_3328_);
return v_b_3330_;
}
else
{
lean_object* v___x_3337_; 
v___x_3337_ = lean_array_fget_borrowed(v_args_3326_, v_a_3329_);
if (lean_obj_tag(v___x_3337_) == 1)
{
lean_object* v_fvarId_3338_; uint8_t v___x_3339_; 
v_fvarId_3338_ = lean_ctor_get(v___x_3337_, 0);
v___x_3339_ = l_Lean_instBEqFVarId_beq(v_arg_3327_, v_fvarId_3338_);
if (v___x_3339_ == 0)
{
v_a_3332_ = v_b_3330_;
goto v___jp_3331_;
}
else
{
lean_object* v___x_3340_; uint8_t v___x_3341_; 
lean_inc_ref(v_consumeParamPred_3328_);
lean_inc(v_a_3329_);
v___x_3340_ = lean_apply_1(v_consumeParamPred_3328_, v_a_3329_);
v___x_3341_ = lean_unbox(v___x_3340_);
if (v___x_3341_ == 0)
{
v_a_3332_ = v_b_3330_;
goto v___jp_3331_;
}
else
{
lean_object* v___x_3342_; lean_object* v___x_3343_; 
v___x_3342_ = lean_unsigned_to_nat(1u);
v___x_3343_ = lean_nat_add(v_b_3330_, v___x_3342_);
lean_dec(v_b_3330_);
v_a_3332_ = v___x_3343_;
goto v___jp_3331_;
}
}
}
else
{
v_a_3332_ = v_b_3330_;
goto v___jp_3331_;
}
}
v___jp_3331_:
{
lean_object* v___x_3333_; lean_object* v___x_3334_; 
v___x_3333_ = lean_unsigned_to_nat(1u);
v___x_3334_ = lean_nat_add(v_a_3329_, v___x_3333_);
lean_dec(v_a_3329_);
v_a_3329_ = v___x_3334_;
v_b_3330_ = v_a_3332_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg___boxed(lean_object* v_upperBound_3344_, lean_object* v_args_3345_, lean_object* v_arg_3346_, lean_object* v_consumeParamPred_3347_, lean_object* v_a_3348_, lean_object* v_b_3349_){
_start:
{
lean_object* v_res_3350_; 
v_res_3350_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(v_upperBound_3344_, v_args_3345_, v_arg_3346_, v_consumeParamPred_3347_, v_a_3348_, v_b_3349_);
lean_dec(v_arg_3346_);
lean_dec_ref(v_args_3345_);
lean_dec(v_upperBound_3344_);
return v_res_3350_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(lean_object* v_arg_3351_, lean_object* v_args_3352_, lean_object* v_consumeParamPred_3353_){
_start:
{
lean_object* v_num_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; 
v_num_3354_ = lean_unsigned_to_nat(0u);
v___x_3355_ = lean_array_get_size(v_args_3352_);
v___x_3356_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(v___x_3355_, v_args_3352_, v_arg_3351_, v_consumeParamPred_3353_, v_num_3354_, v_num_3354_);
return v___x_3356_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions___boxed(lean_object* v_arg_3357_, lean_object* v_args_3358_, lean_object* v_consumeParamPred_3359_){
_start:
{
lean_object* v_res_3360_; 
v_res_3360_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(v_arg_3357_, v_args_3358_, v_consumeParamPred_3359_);
lean_dec_ref(v_args_3358_);
lean_dec(v_arg_3357_);
return v_res_3360_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0(lean_object* v_upperBound_3361_, lean_object* v_args_3362_, lean_object* v_arg_3363_, lean_object* v_consumeParamPred_3364_, lean_object* v_inst_3365_, lean_object* v_R_3366_, lean_object* v_a_3367_, lean_object* v_b_3368_, lean_object* v_c_3369_){
_start:
{
lean_object* v___x_3370_; 
v___x_3370_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(v_upperBound_3361_, v_args_3362_, v_arg_3363_, v_consumeParamPred_3364_, v_a_3367_, v_b_3368_);
return v___x_3370_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___boxed(lean_object* v_upperBound_3371_, lean_object* v_args_3372_, lean_object* v_arg_3373_, lean_object* v_consumeParamPred_3374_, lean_object* v_inst_3375_, lean_object* v_R_3376_, lean_object* v_a_3377_, lean_object* v_b_3378_, lean_object* v_c_3379_){
_start:
{
lean_object* v_res_3380_; 
v_res_3380_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0(v_upperBound_3371_, v_args_3372_, v_arg_3373_, v_consumeParamPred_3374_, v_inst_3375_, v_R_3376_, v_a_3377_, v_b_3378_, v_c_3379_);
lean_dec(v_arg_3373_);
lean_dec_ref(v_args_3372_);
lean_dec(v_upperBound_3371_);
return v_res_3380_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(lean_object* v_fvarId_3381_, lean_object* v_b_3382_, uint8_t v___x_3383_, lean_object* v_numIncs_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_, lean_object* v___y_3390_){
_start:
{
lean_object* v_a_3393_; lean_object* v___x_3396_; uint8_t v___x_3397_; 
v___x_3396_ = lean_unsigned_to_nat(0u);
v___x_3397_ = lean_nat_dec_eq(v_numIncs_3384_, v___x_3396_);
if (v___x_3397_ == 0)
{
lean_object* v_varMap_3398_; lean_object* v___x_3399_; uint8_t v_isDefiniteRef_3400_; uint8_t v_persistent_3401_; uint8_t v___y_3403_; 
v_varMap_3398_ = lean_ctor_get(v___y_3385_, 3);
v___x_3399_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3398_, v_fvarId_3381_);
v_isDefiniteRef_3400_ = lean_ctor_get_uint8(v___x_3399_, sizeof(void*)*2 + 1);
v_persistent_3401_ = lean_ctor_get_uint8(v___x_3399_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_3399_);
if (v_isDefiniteRef_3400_ == 0)
{
v___y_3403_ = v___x_3383_;
goto v___jp_3402_;
}
else
{
v___y_3403_ = v___x_3397_;
goto v___jp_3402_;
}
v___jp_3402_:
{
lean_object* v___x_3404_; 
v___x_3404_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_3404_, 0, v_fvarId_3381_);
lean_ctor_set(v___x_3404_, 1, v_numIncs_3384_);
lean_ctor_set(v___x_3404_, 2, v_b_3382_);
lean_ctor_set_uint8(v___x_3404_, sizeof(void*)*3, v___y_3403_);
lean_ctor_set_uint8(v___x_3404_, sizeof(void*)*3 + 1, v_persistent_3401_);
v_a_3393_ = v___x_3404_;
goto v___jp_3392_;
}
}
else
{
lean_dec(v_numIncs_3384_);
lean_dec(v_fvarId_3381_);
v_a_3393_ = v_b_3382_;
goto v___jp_3392_;
}
v___jp_3392_:
{
lean_object* v___x_3394_; lean_object* v___x_3395_; 
v___x_3394_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3394_, 0, v_a_3393_);
v___x_3395_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3395_, 0, v___x_3394_);
return v___x_3395_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0___boxed(lean_object* v_fvarId_3405_, lean_object* v_b_3406_, lean_object* v___x_3407_, lean_object* v_numIncs_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_){
_start:
{
uint8_t v___x_6142__boxed_3416_; lean_object* v_res_3417_; 
v___x_6142__boxed_3416_ = lean_unbox(v___x_3407_);
v_res_3417_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(v_fvarId_3405_, v_b_3406_, v___x_6142__boxed_3416_, v_numIncs_3408_, v___y_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_, v___y_3414_);
lean_dec(v___y_3414_);
lean_dec_ref(v___y_3413_);
lean_dec(v___y_3412_);
lean_dec_ref(v___y_3411_);
lean_dec(v___y_3410_);
lean_dec_ref(v___y_3409_);
return v_res_3417_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(lean_object* v_upperBound_3418_, lean_object* v_args_3419_, lean_object* v_consumeParamPred_3420_, lean_object* v_a_3421_, lean_object* v_b_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_){
_start:
{
lean_object* v_a_3431_; lean_object* v___y_3436_; uint8_t v___x_3455_; 
v___x_3455_ = lean_nat_dec_lt(v_a_3421_, v_upperBound_3418_);
if (v___x_3455_ == 0)
{
lean_object* v___x_3456_; 
lean_dec(v_a_3421_);
lean_dec_ref(v_consumeParamPred_3420_);
v___x_3456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3456_, 0, v_b_3422_);
return v___x_3456_;
}
else
{
lean_object* v___x_3457_; 
v___x_3457_ = lean_array_fget_borrowed(v_args_3419_, v_a_3421_);
if (lean_obj_tag(v___x_3457_) == 1)
{
lean_object* v_fvarId_3458_; lean_object* v_varMap_3459_; lean_object* v___x_3460_; uint8_t v_isPossibleRef_3461_; 
v_fvarId_3458_ = lean_ctor_get(v___x_3457_, 0);
v_varMap_3459_ = lean_ctor_get(v___y_3423_, 3);
v___x_3460_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3459_, v_fvarId_3458_);
v_isPossibleRef_3461_ = lean_ctor_get_uint8(v___x_3460_, sizeof(void*)*2);
lean_dec_ref(v___x_3460_);
if (v_isPossibleRef_3461_ == 0)
{
v_a_3431_ = v_b_3422_;
goto v___jp_3430_;
}
else
{
uint8_t v___x_3462_; 
lean_inc(v_a_3421_);
v___x_3462_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(v_args_3419_, v_a_3421_);
if (v___x_3462_ == 0)
{
v_a_3431_ = v_b_3422_;
goto v___jp_3430_;
}
else
{
lean_object* v___x_3463_; lean_object* v___x_3464_; lean_object* v_vars_3465_; uint8_t v___x_3466_; lean_object* v___x_3467_; 
lean_inc_ref(v_consumeParamPred_3420_);
v___x_3463_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(v_fvarId_3458_, v_args_3419_, v_consumeParamPred_3420_);
v___x_3464_ = lean_st_ref_get(v___y_3424_);
v_vars_3465_ = lean_ctor_get(v___x_3464_, 0);
lean_inc_ref(v_vars_3465_);
lean_dec(v___x_3464_);
v___x_3466_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_3465_, v_fvarId_3458_);
lean_dec_ref(v_vars_3465_);
v___x_3467_ = lean_st_ref_get(v___y_3424_);
if (v___x_3466_ == 0)
{
lean_object* v_borrows_3470_; uint8_t v___x_3471_; 
v_borrows_3470_ = lean_ctor_get(v___x_3467_, 1);
lean_inc_ref(v_borrows_3470_);
lean_dec(v___x_3467_);
v___x_3471_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_3470_, v_fvarId_3458_);
lean_dec_ref(v_borrows_3470_);
if (v___x_3471_ == 0)
{
uint8_t v___x_3472_; 
lean_inc_ref(v_consumeParamPred_3420_);
v___x_3472_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(v_fvarId_3458_, v_args_3419_, v_consumeParamPred_3420_);
if (v___x_3472_ == 0)
{
lean_object* v___x_3473_; lean_object* v___x_3474_; lean_object* v___x_3475_; 
v___x_3473_ = lean_unsigned_to_nat(1u);
v___x_3474_ = lean_nat_sub(v___x_3463_, v___x_3473_);
lean_dec(v___x_3463_);
lean_inc(v_fvarId_3458_);
v___x_3475_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(v_fvarId_3458_, v_b_3422_, v___x_3455_, v___x_3474_, v___y_3423_, v___y_3424_, v___y_3425_, v___y_3426_, v___y_3427_, v___y_3428_);
v___y_3436_ = v___x_3475_;
goto v___jp_3435_;
}
else
{
goto v___jp_3468_;
}
}
else
{
goto v___jp_3468_;
}
}
else
{
lean_dec(v___x_3467_);
goto v___jp_3468_;
}
v___jp_3468_:
{
lean_object* v___x_3469_; 
lean_inc(v_fvarId_3458_);
v___x_3469_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(v_fvarId_3458_, v_b_3422_, v___x_3455_, v___x_3463_, v___y_3423_, v___y_3424_, v___y_3425_, v___y_3426_, v___y_3427_, v___y_3428_);
v___y_3436_ = v___x_3469_;
goto v___jp_3435_;
}
}
}
}
else
{
v_a_3431_ = v_b_3422_;
goto v___jp_3430_;
}
}
v___jp_3430_:
{
lean_object* v___x_3432_; lean_object* v___x_3433_; 
v___x_3432_ = lean_unsigned_to_nat(1u);
v___x_3433_ = lean_nat_add(v_a_3421_, v___x_3432_);
lean_dec(v_a_3421_);
v_a_3421_ = v___x_3433_;
v_b_3422_ = v_a_3431_;
goto _start;
}
v___jp_3435_:
{
if (lean_ptr_tag(v___y_3436_) == 0)
{
lean_object* v_a_3437_; lean_object* v___x_3439_; uint8_t v_isShared_3440_; uint8_t v_isSharedCheck_3446_; 
v_a_3437_ = lean_ctor_get(v___y_3436_, 0);
v_isSharedCheck_3446_ = !lean_is_exclusive(v___y_3436_);
if (v_isSharedCheck_3446_ == 0)
{
v___x_3439_ = v___y_3436_;
v_isShared_3440_ = v_isSharedCheck_3446_;
goto v_resetjp_3438_;
}
else
{
lean_inc(v_a_3437_);
lean_dec(v___y_3436_);
v___x_3439_ = lean_box(0);
v_isShared_3440_ = v_isSharedCheck_3446_;
goto v_resetjp_3438_;
}
v_resetjp_3438_:
{
if (lean_obj_tag(v_a_3437_) == 0)
{
lean_object* v_a_3441_; lean_object* v___x_3443_; 
lean_dec(v_a_3421_);
lean_dec_ref(v_consumeParamPred_3420_);
v_a_3441_ = lean_ctor_get(v_a_3437_, 0);
lean_inc(v_a_3441_);
lean_dec_ref_known(v_a_3437_, 1);
if (v_isShared_3440_ == 0)
{
lean_ctor_set(v___x_3439_, 0, v_a_3441_);
v___x_3443_ = v___x_3439_;
goto v_reusejp_3442_;
}
else
{
lean_object* v_reuseFailAlloc_3444_; 
v_reuseFailAlloc_3444_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3444_, 0, v_a_3441_);
v___x_3443_ = v_reuseFailAlloc_3444_;
goto v_reusejp_3442_;
}
v_reusejp_3442_:
{
return v___x_3443_;
}
}
else
{
lean_object* v_a_3445_; 
lean_del_object(v___x_3439_);
v_a_3445_ = lean_ctor_get(v_a_3437_, 0);
lean_inc(v_a_3445_);
lean_dec_ref_known(v_a_3437_, 1);
v_a_3431_ = v_a_3445_;
goto v___jp_3430_;
}
}
}
else
{
lean_object* v_a_3447_; lean_object* v___x_3449_; uint8_t v_isShared_3450_; uint8_t v_isSharedCheck_3454_; 
lean_dec(v_a_3421_);
lean_dec_ref(v_consumeParamPred_3420_);
v_a_3447_ = lean_ctor_get(v___y_3436_, 0);
v_isSharedCheck_3454_ = !lean_is_exclusive(v___y_3436_);
if (v_isSharedCheck_3454_ == 0)
{
v___x_3449_ = v___y_3436_;
v_isShared_3450_ = v_isSharedCheck_3454_;
goto v_resetjp_3448_;
}
else
{
lean_inc(v_a_3447_);
lean_dec(v___y_3436_);
v___x_3449_ = lean_box(0);
v_isShared_3450_ = v_isSharedCheck_3454_;
goto v_resetjp_3448_;
}
v_resetjp_3448_:
{
lean_object* v___x_3452_; 
if (v_isShared_3450_ == 0)
{
v___x_3452_ = v___x_3449_;
goto v_reusejp_3451_;
}
else
{
lean_object* v_reuseFailAlloc_3453_; 
v_reuseFailAlloc_3453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3453_, 0, v_a_3447_);
v___x_3452_ = v_reuseFailAlloc_3453_;
goto v_reusejp_3451_;
}
v_reusejp_3451_:
{
return v___x_3452_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___boxed(lean_object* v_upperBound_3476_, lean_object* v_args_3477_, lean_object* v_consumeParamPred_3478_, lean_object* v_a_3479_, lean_object* v_b_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_){
_start:
{
lean_object* v_res_3488_; 
v_res_3488_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(v_upperBound_3476_, v_args_3477_, v_consumeParamPred_3478_, v_a_3479_, v_b_3480_, v___y_3481_, v___y_3482_, v___y_3483_, v___y_3484_, v___y_3485_, v___y_3486_);
lean_dec(v___y_3486_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3484_);
lean_dec_ref(v___y_3483_);
lean_dec(v___y_3482_);
lean_dec_ref(v___y_3481_);
lean_dec_ref(v_args_3477_);
lean_dec(v_upperBound_3476_);
return v_res_3488_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(lean_object* v_args_3489_, lean_object* v_consumeParamPred_3490_, lean_object* v_k_3491_, lean_object* v_a_3492_, lean_object* v_a_3493_, lean_object* v_a_3494_, lean_object* v_a_3495_, lean_object* v_a_3496_, lean_object* v_a_3497_){
_start:
{
lean_object* v___x_3499_; lean_object* v___x_3500_; lean_object* v___x_3501_; 
v___x_3499_ = lean_unsigned_to_nat(0u);
v___x_3500_ = lean_array_get_size(v_args_3489_);
v___x_3501_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(v___x_3500_, v_args_3489_, v_consumeParamPred_3490_, v___x_3499_, v_k_3491_, v_a_3492_, v_a_3493_, v_a_3494_, v_a_3495_, v_a_3496_, v_a_3497_);
return v___x_3501_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux___boxed(lean_object* v_args_3502_, lean_object* v_consumeParamPred_3503_, lean_object* v_k_3504_, lean_object* v_a_3505_, lean_object* v_a_3506_, lean_object* v_a_3507_, lean_object* v_a_3508_, lean_object* v_a_3509_, lean_object* v_a_3510_, lean_object* v_a_3511_){
_start:
{
lean_object* v_res_3512_; 
v_res_3512_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(v_args_3502_, v_consumeParamPred_3503_, v_k_3504_, v_a_3505_, v_a_3506_, v_a_3507_, v_a_3508_, v_a_3509_, v_a_3510_);
lean_dec(v_a_3510_);
lean_dec_ref(v_a_3509_);
lean_dec(v_a_3508_);
lean_dec_ref(v_a_3507_);
lean_dec(v_a_3506_);
lean_dec_ref(v_a_3505_);
lean_dec_ref(v_args_3502_);
return v_res_3512_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0(lean_object* v_upperBound_3513_, lean_object* v_args_3514_, lean_object* v_consumeParamPred_3515_, lean_object* v_inst_3516_, lean_object* v_R_3517_, lean_object* v_a_3518_, lean_object* v_b_3519_, lean_object* v_c_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_, lean_object* v___y_3524_, lean_object* v___y_3525_, lean_object* v___y_3526_){
_start:
{
lean_object* v___x_3528_; 
v___x_3528_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(v_upperBound_3513_, v_args_3514_, v_consumeParamPred_3515_, v_a_3518_, v_b_3519_, v___y_3521_, v___y_3522_, v___y_3523_, v___y_3524_, v___y_3525_, v___y_3526_);
return v___x_3528_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___boxed(lean_object* v_upperBound_3529_, lean_object* v_args_3530_, lean_object* v_consumeParamPred_3531_, lean_object* v_inst_3532_, lean_object* v_R_3533_, lean_object* v_a_3534_, lean_object* v_b_3535_, lean_object* v_c_3536_, lean_object* v___y_3537_, lean_object* v___y_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_, lean_object* v___y_3542_, lean_object* v___y_3543_){
_start:
{
lean_object* v_res_3544_; 
v_res_3544_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0(v_upperBound_3529_, v_args_3530_, v_consumeParamPred_3531_, v_inst_3532_, v_R_3533_, v_a_3534_, v_b_3535_, v_c_3536_, v___y_3537_, v___y_3538_, v___y_3539_, v___y_3540_, v___y_3541_, v___y_3542_);
lean_dec(v___y_3542_);
lean_dec_ref(v___y_3541_);
lean_dec(v___y_3540_);
lean_dec_ref(v___y_3539_);
lean_dec(v___y_3538_);
lean_dec_ref(v___y_3537_);
lean_dec_ref(v_args_3530_);
lean_dec(v_upperBound_3529_);
return v_res_3544_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(lean_object* v_args_3545_, lean_object* v_ps_3546_, lean_object* v_k_3547_, lean_object* v_a_3548_, lean_object* v_a_3549_, lean_object* v_a_3550_, lean_object* v_a_3551_, lean_object* v_a_3552_, lean_object* v_a_3553_){
_start:
{
lean_object* v___f_3555_; lean_object* v___x_3556_; 
v___f_3555_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3555_, 0, v_ps_3546_);
v___x_3556_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(v_args_3545_, v___f_3555_, v_k_3547_, v_a_3548_, v_a_3549_, v_a_3550_, v_a_3551_, v_a_3552_, v_a_3553_);
return v___x_3556_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore___boxed(lean_object* v_args_3557_, lean_object* v_ps_3558_, lean_object* v_k_3559_, lean_object* v_a_3560_, lean_object* v_a_3561_, lean_object* v_a_3562_, lean_object* v_a_3563_, lean_object* v_a_3564_, lean_object* v_a_3565_, lean_object* v_a_3566_){
_start:
{
lean_object* v_res_3567_; 
v_res_3567_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_3557_, v_ps_3558_, v_k_3559_, v_a_3560_, v_a_3561_, v_a_3562_, v_a_3563_, v_a_3564_, v_a_3565_);
lean_dec(v_a_3565_);
lean_dec_ref(v_a_3564_);
lean_dec(v_a_3563_);
lean_dec_ref(v_a_3562_);
lean_dec(v_a_3561_);
lean_dec_ref(v_a_3560_);
lean_dec_ref(v_args_3557_);
return v_res_3567_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0(lean_object* v_x_3568_){
_start:
{
uint8_t v___x_3569_; 
v___x_3569_ = 1;
return v___x_3569_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0___boxed(lean_object* v_x_3570_){
_start:
{
uint8_t v_res_3571_; lean_object* v_r_3572_; 
v_res_3571_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0(v_x_3570_);
lean_dec(v_x_3570_);
v_r_3572_ = lean_box(v_res_3571_);
return v_r_3572_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(lean_object* v_args_3574_, lean_object* v_k_3575_, lean_object* v_a_3576_, lean_object* v_a_3577_, lean_object* v_a_3578_, lean_object* v_a_3579_, lean_object* v_a_3580_, lean_object* v_a_3581_){
_start:
{
lean_object* v___f_3583_; lean_object* v___x_3584_; 
v___f_3583_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___closed__0));
v___x_3584_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(v_args_3574_, v___f_3583_, v_k_3575_, v_a_3576_, v_a_3577_, v_a_3578_, v_a_3579_, v_a_3580_, v_a_3581_);
return v___x_3584_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___boxed(lean_object* v_args_3585_, lean_object* v_k_3586_, lean_object* v_a_3587_, lean_object* v_a_3588_, lean_object* v_a_3589_, lean_object* v_a_3590_, lean_object* v_a_3591_, lean_object* v_a_3592_, lean_object* v_a_3593_){
_start:
{
lean_object* v_res_3594_; 
v_res_3594_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_3585_, v_k_3586_, v_a_3587_, v_a_3588_, v_a_3589_, v_a_3590_, v_a_3591_, v_a_3592_);
lean_dec(v_a_3592_);
lean_dec_ref(v_a_3591_);
lean_dec(v_a_3590_);
lean_dec_ref(v_a_3589_);
lean_dec(v_a_3588_);
lean_dec_ref(v_a_3587_);
lean_dec_ref(v_args_3585_);
return v_res_3594_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(lean_object* v_upperBound_3595_, lean_object* v_args_3596_, lean_object* v_ps_3597_, lean_object* v_a_3598_, lean_object* v_b_3599_, lean_object* v___y_3600_, lean_object* v___y_3601_){
_start:
{
lean_object* v_a_3604_; uint8_t v___x_3608_; 
v___x_3608_ = lean_nat_dec_lt(v_a_3598_, v_upperBound_3595_);
if (v___x_3608_ == 0)
{
lean_object* v___x_3609_; 
lean_dec(v_a_3598_);
lean_dec_ref(v_ps_3597_);
v___x_3609_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3609_, 0, v_b_3599_);
return v___x_3609_;
}
else
{
lean_object* v___x_3610_; 
v___x_3610_ = lean_array_fget_borrowed(v_args_3596_, v_a_3598_);
if (!lean_is_scalar(v___x_3610_))
{
lean_object* v_fvarId_3611_; lean_object* v_varMap_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v_vars_3615_; uint8_t v___x_3616_; lean_object* v___x_3617_; uint8_t v_isPossibleRef_3618_; 
v_fvarId_3611_ = lean_ctor_get(v___x_3610_, 0);
v_varMap_3612_ = lean_ctor_get(v___y_3600_, 3);
v___x_3613_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3612_, v_fvarId_3611_);
v___x_3614_ = lean_st_ref_get(v___y_3601_);
v_vars_3615_ = lean_ctor_get(v___x_3614_, 0);
lean_inc_ref(v_vars_3615_);
lean_dec(v___x_3614_);
v___x_3616_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_3615_, v_fvarId_3611_);
lean_dec_ref(v_vars_3615_);
v___x_3617_ = lean_st_ref_get(v___y_3601_);
v_isPossibleRef_3618_ = lean_ctor_get_uint8(v___x_3613_, sizeof(void*)*2);
lean_dec_ref(v___x_3613_);
if (v_isPossibleRef_3618_ == 0)
{
lean_dec(v___x_3617_);
v_a_3604_ = v_b_3599_;
goto v___jp_3603_;
}
else
{
uint8_t v___x_3619_; 
lean_inc(v_a_3598_);
v___x_3619_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(v_args_3596_, v_a_3598_);
if (v___x_3619_ == 0)
{
lean_dec(v___x_3617_);
v_a_3604_ = v_b_3599_;
goto v___jp_3603_;
}
else
{
uint8_t v___x_3620_; 
lean_inc_ref(v_ps_3597_);
v___x_3620_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(v_fvarId_3611_, v_args_3596_, v_ps_3597_);
if (v___x_3620_ == 0)
{
lean_dec(v___x_3617_);
v_a_3604_ = v_b_3599_;
goto v___jp_3603_;
}
else
{
if (v___x_3616_ == 0)
{
lean_object* v_borrows_3621_; uint8_t v___x_3622_; 
v_borrows_3621_ = lean_ctor_get(v___x_3617_, 1);
lean_inc_ref(v_borrows_3621_);
lean_dec(v___x_3617_);
v___x_3622_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_3621_, v_fvarId_3611_);
lean_dec_ref(v_borrows_3621_);
if (v___x_3622_ == 0)
{
lean_object* v___x_3623_; 
lean_inc(v_fvarId_3611_);
v___x_3623_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_3611_, v_b_3599_, v___y_3600_);
if (lean_ptr_tag(v___x_3623_) == 0)
{
lean_object* v_a_3624_; 
v_a_3624_ = lean_ctor_get(v___x_3623_, 0);
lean_inc(v_a_3624_);
lean_dec_ref_known(v___x_3623_, 1);
v_a_3604_ = v_a_3624_;
goto v___jp_3603_;
}
else
{
lean_dec(v_a_3598_);
lean_dec_ref(v_ps_3597_);
return v___x_3623_;
}
}
else
{
v_a_3604_ = v_b_3599_;
goto v___jp_3603_;
}
}
else
{
lean_dec(v___x_3617_);
v_a_3604_ = v_b_3599_;
goto v___jp_3603_;
}
}
}
}
}
else
{
v_a_3604_ = v_b_3599_;
goto v___jp_3603_;
}
}
v___jp_3603_:
{
lean_object* v___x_3605_; lean_object* v___x_3606_; 
v___x_3605_ = lean_unsigned_to_nat(1u);
v___x_3606_ = lean_nat_add(v_a_3598_, v___x_3605_);
lean_dec(v_a_3598_);
v_a_3598_ = v___x_3606_;
v_b_3599_ = v_a_3604_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg___boxed(lean_object* v_upperBound_3625_, lean_object* v_args_3626_, lean_object* v_ps_3627_, lean_object* v_a_3628_, lean_object* v_b_3629_, lean_object* v___y_3630_, lean_object* v___y_3631_, lean_object* v___y_3632_){
_start:
{
lean_object* v_res_3633_; 
v_res_3633_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(v_upperBound_3625_, v_args_3626_, v_ps_3627_, v_a_3628_, v_b_3629_, v___y_3630_, v___y_3631_);
lean_dec(v___y_3631_);
lean_dec_ref(v___y_3630_);
lean_dec_ref(v_args_3626_);
lean_dec(v_upperBound_3625_);
return v_res_3633_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(lean_object* v_args_3634_, lean_object* v_ps_3635_, lean_object* v_k_3636_, lean_object* v_a_3637_, lean_object* v_a_3638_, lean_object* v_a_3639_, lean_object* v_a_3640_, lean_object* v_a_3641_, lean_object* v_a_3642_){
_start:
{
lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; 
v___x_3644_ = lean_unsigned_to_nat(0u);
v___x_3645_ = lean_array_get_size(v_args_3634_);
v___x_3646_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(v___x_3645_, v_args_3634_, v_ps_3635_, v___x_3644_, v_k_3636_, v_a_3637_, v_a_3638_);
return v___x_3646_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp___boxed(lean_object* v_args_3647_, lean_object* v_ps_3648_, lean_object* v_k_3649_, lean_object* v_a_3650_, lean_object* v_a_3651_, lean_object* v_a_3652_, lean_object* v_a_3653_, lean_object* v_a_3654_, lean_object* v_a_3655_, lean_object* v_a_3656_){
_start:
{
lean_object* v_res_3657_; 
v_res_3657_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(v_args_3647_, v_ps_3648_, v_k_3649_, v_a_3650_, v_a_3651_, v_a_3652_, v_a_3653_, v_a_3654_, v_a_3655_);
lean_dec(v_a_3655_);
lean_dec_ref(v_a_3654_);
lean_dec(v_a_3653_);
lean_dec_ref(v_a_3652_);
lean_dec(v_a_3651_);
lean_dec_ref(v_a_3650_);
lean_dec_ref(v_args_3647_);
return v_res_3657_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0(lean_object* v_upperBound_3658_, lean_object* v_args_3659_, lean_object* v_ps_3660_, lean_object* v_inst_3661_, lean_object* v_R_3662_, lean_object* v_a_3663_, lean_object* v_b_3664_, lean_object* v_c_3665_, lean_object* v___y_3666_, lean_object* v___y_3667_, lean_object* v___y_3668_, lean_object* v___y_3669_, lean_object* v___y_3670_, lean_object* v___y_3671_){
_start:
{
lean_object* v___x_3673_; 
v___x_3673_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(v_upperBound_3658_, v_args_3659_, v_ps_3660_, v_a_3663_, v_b_3664_, v___y_3666_, v___y_3667_);
return v___x_3673_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___boxed(lean_object* v_upperBound_3674_, lean_object* v_args_3675_, lean_object* v_ps_3676_, lean_object* v_inst_3677_, lean_object* v_R_3678_, lean_object* v_a_3679_, lean_object* v_b_3680_, lean_object* v_c_3681_, lean_object* v___y_3682_, lean_object* v___y_3683_, lean_object* v___y_3684_, lean_object* v___y_3685_, lean_object* v___y_3686_, lean_object* v___y_3687_, lean_object* v___y_3688_){
_start:
{
lean_object* v_res_3689_; 
v_res_3689_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0(v_upperBound_3674_, v_args_3675_, v_ps_3676_, v_inst_3677_, v_R_3678_, v_a_3679_, v_b_3680_, v_c_3681_, v___y_3682_, v___y_3683_, v___y_3684_, v___y_3685_, v___y_3686_, v___y_3687_);
lean_dec(v___y_3687_);
lean_dec_ref(v___y_3686_);
lean_dec(v___y_3685_);
lean_dec_ref(v___y_3684_);
lean_dec(v___y_3683_);
lean_dec_ref(v___y_3682_);
lean_dec_ref(v_args_3675_);
lean_dec(v_upperBound_3674_);
return v_res_3689_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(lean_object* v_fvarId_3690_, lean_object* v_k_3691_, lean_object* v_a_3692_, lean_object* v_a_3693_){
_start:
{
lean_object* v_varMap_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v_borrows_3698_; uint8_t v___x_3699_; lean_object* v___x_3700_; uint8_t v_isPossibleRef_3701_; 
v_varMap_3695_ = lean_ctor_get(v_a_3692_, 3);
v___x_3696_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3695_, v_fvarId_3690_);
v___x_3697_ = lean_st_ref_get(v_a_3693_);
v_borrows_3698_ = lean_ctor_get(v___x_3697_, 1);
lean_inc_ref(v_borrows_3698_);
lean_dec(v___x_3697_);
v___x_3699_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_3698_, v_fvarId_3690_);
lean_dec_ref(v_borrows_3698_);
v___x_3700_ = lean_st_ref_get(v_a_3693_);
v_isPossibleRef_3701_ = lean_ctor_get_uint8(v___x_3696_, sizeof(void*)*2);
lean_dec_ref(v___x_3696_);
if (v_isPossibleRef_3701_ == 0)
{
lean_object* v___x_3702_; 
lean_dec(v___x_3700_);
lean_dec(v_fvarId_3690_);
v___x_3702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3702_, 0, v_k_3691_);
return v___x_3702_;
}
else
{
if (v___x_3699_ == 0)
{
lean_object* v_vars_3703_; uint8_t v___x_3704_; 
v_vars_3703_ = lean_ctor_get(v___x_3700_, 0);
lean_inc_ref(v_vars_3703_);
lean_dec(v___x_3700_);
v___x_3704_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_3703_, v_fvarId_3690_);
lean_dec_ref(v_vars_3703_);
if (v___x_3704_ == 0)
{
lean_object* v___x_3705_; 
v___x_3705_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_3690_, v_k_3691_, v_a_3692_);
return v___x_3705_;
}
else
{
lean_object* v___x_3706_; 
lean_dec(v_fvarId_3690_);
v___x_3706_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3706_, 0, v_k_3691_);
return v___x_3706_;
}
}
else
{
lean_object* v___x_3707_; 
lean_dec(v___x_3700_);
lean_dec(v_fvarId_3690_);
v___x_3707_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3707_, 0, v_k_3691_);
return v___x_3707_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg___boxed(lean_object* v_fvarId_3708_, lean_object* v_k_3709_, lean_object* v_a_3710_, lean_object* v_a_3711_, lean_object* v_a_3712_){
_start:
{
lean_object* v_res_3713_; 
v_res_3713_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3708_, v_k_3709_, v_a_3710_, v_a_3711_);
lean_dec(v_a_3711_);
lean_dec_ref(v_a_3710_);
return v_res_3713_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded(lean_object* v_fvarId_3714_, lean_object* v_k_3715_, lean_object* v_a_3716_, lean_object* v_a_3717_, lean_object* v_a_3718_, lean_object* v_a_3719_, lean_object* v_a_3720_, lean_object* v_a_3721_){
_start:
{
lean_object* v___x_3723_; 
v___x_3723_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3714_, v_k_3715_, v_a_3716_, v_a_3717_);
return v___x_3723_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___boxed(lean_object* v_fvarId_3724_, lean_object* v_k_3725_, lean_object* v_a_3726_, lean_object* v_a_3727_, lean_object* v_a_3728_, lean_object* v_a_3729_, lean_object* v_a_3730_, lean_object* v_a_3731_, lean_object* v_a_3732_){
_start:
{
lean_object* v_res_3733_; 
v_res_3733_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded(v_fvarId_3724_, v_k_3725_, v_a_3726_, v_a_3727_, v_a_3728_, v_a_3729_, v_a_3730_, v_a_3731_);
lean_dec(v_a_3731_);
lean_dec_ref(v_a_3730_);
lean_dec(v_a_3729_);
lean_dec_ref(v_a_3728_);
lean_dec(v_a_3727_);
lean_dec_ref(v_a_3726_);
return v_res_3733_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(lean_object* v_a_3734_, lean_object* v_x_3735_){
_start:
{
if (!lean_is_scalar(v_x_3735_))
{
lean_object* v_key_3736_; lean_object* v_value_3737_; lean_object* v_tail_3738_; lean_object* v___x_3740_; uint8_t v_isShared_3741_; uint8_t v_isSharedCheck_3747_; 
v_key_3736_ = lean_ctor_get(v_x_3735_, 0);
v_value_3737_ = lean_ctor_get(v_x_3735_, 1);
v_tail_3738_ = lean_ctor_get(v_x_3735_, 2);
v_isSharedCheck_3747_ = !lean_is_exclusive(v_x_3735_);
if (v_isSharedCheck_3747_ == 0)
{
v___x_3740_ = v_x_3735_;
v_isShared_3741_ = v_isSharedCheck_3747_;
goto v_resetjp_3739_;
}
else
{
lean_inc(v_tail_3738_);
lean_inc(v_value_3737_);
lean_inc(v_key_3736_);
lean_dec(v_x_3735_);
v___x_3740_ = lean_box(0);
v_isShared_3741_ = v_isSharedCheck_3747_;
goto v_resetjp_3739_;
}
v_resetjp_3739_:
{
uint8_t v___x_3742_; 
v___x_3742_ = l_Lean_instBEqFVarId_beq(v_key_3736_, v_a_3734_);
if (v___x_3742_ == 0)
{
lean_object* v___x_3743_; lean_object* v___x_3745_; 
v___x_3743_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3734_, v_tail_3738_);
if (v_isShared_3741_ == 0)
{
lean_ctor_set(v___x_3740_, 2, v___x_3743_);
v___x_3745_ = v___x_3740_;
goto v_reusejp_3744_;
}
else
{
lean_object* v_reuseFailAlloc_3746_; 
v_reuseFailAlloc_3746_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3746_, 0, v_key_3736_);
lean_ctor_set(v_reuseFailAlloc_3746_, 1, v_value_3737_);
lean_ctor_set(v_reuseFailAlloc_3746_, 2, v___x_3743_);
v___x_3745_ = v_reuseFailAlloc_3746_;
goto v_reusejp_3744_;
}
v_reusejp_3744_:
{
return v___x_3745_;
}
}
else
{
lean_del_object(v___x_3740_);
lean_dec(v_value_3737_);
lean_dec(v_key_3736_);
return v_tail_3738_;
}
}
}
else
{
return v_x_3735_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg___boxed(lean_object* v_a_3748_, lean_object* v_x_3749_){
_start:
{
lean_object* v_res_3750_; 
v_res_3750_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3748_, v_x_3749_);
lean_dec(v_a_3748_);
return v_res_3750_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(lean_object* v_m_3751_, lean_object* v_a_3752_){
_start:
{
lean_object* v_size_3753_; lean_object* v_buckets_3754_; lean_object* v___x_3755_; uint64_t v___x_3756_; uint64_t v___x_3757_; uint64_t v___x_3758_; uint64_t v_fold_3759_; uint64_t v___x_3760_; uint64_t v___x_3761_; uint64_t v___x_3762_; size_t v___x_3763_; size_t v___x_3764_; size_t v___x_3765_; size_t v___x_3766_; size_t v___x_3767_; lean_object* v_bkt_3768_; uint8_t v___x_3769_; 
v_size_3753_ = lean_ctor_get(v_m_3751_, 0);
v_buckets_3754_ = lean_ctor_get(v_m_3751_, 1);
v___x_3755_ = lean_array_get_size(v_buckets_3754_);
v___x_3756_ = l_Lean_instHashableFVarId_hash(v_a_3752_);
v___x_3757_ = 32ULL;
v___x_3758_ = lean_uint64_shift_right(v___x_3756_, v___x_3757_);
v_fold_3759_ = lean_uint64_xor(v___x_3756_, v___x_3758_);
v___x_3760_ = 16ULL;
v___x_3761_ = lean_uint64_shift_right(v_fold_3759_, v___x_3760_);
v___x_3762_ = lean_uint64_xor(v_fold_3759_, v___x_3761_);
v___x_3763_ = lean_uint64_to_usize(v___x_3762_);
v___x_3764_ = lean_usize_of_nat(v___x_3755_);
v___x_3765_ = ((size_t)1ULL);
v___x_3766_ = lean_usize_sub(v___x_3764_, v___x_3765_);
v___x_3767_ = lean_usize_land(v___x_3763_, v___x_3766_);
v_bkt_3768_ = lean_array_uget_borrowed(v_buckets_3754_, v___x_3767_);
v___x_3769_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_3752_, v_bkt_3768_);
if (v___x_3769_ == 0)
{
return v_m_3751_;
}
else
{
lean_object* v___x_3771_; uint8_t v_isShared_3772_; uint8_t v_isSharedCheck_3782_; 
lean_inc(v_bkt_3768_);
lean_inc_ref(v_buckets_3754_);
lean_inc(v_size_3753_);
v_isSharedCheck_3782_ = !lean_is_exclusive(v_m_3751_);
if (v_isSharedCheck_3782_ == 0)
{
lean_object* v_unused_3783_; lean_object* v_unused_3784_; 
v_unused_3783_ = lean_ctor_get(v_m_3751_, 1);
lean_dec(v_unused_3783_);
v_unused_3784_ = lean_ctor_get(v_m_3751_, 0);
lean_dec(v_unused_3784_);
v___x_3771_ = v_m_3751_;
v_isShared_3772_ = v_isSharedCheck_3782_;
goto v_resetjp_3770_;
}
else
{
lean_dec(v_m_3751_);
v___x_3771_ = lean_box(0);
v_isShared_3772_ = v_isSharedCheck_3782_;
goto v_resetjp_3770_;
}
v_resetjp_3770_:
{
lean_object* v___x_3773_; lean_object* v_buckets_x27_3774_; lean_object* v___x_3775_; lean_object* v___x_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; lean_object* v___x_3780_; 
v___x_3773_ = lean_box(0);
v_buckets_x27_3774_ = lean_array_uset(v_buckets_3754_, v___x_3767_, v___x_3773_);
v___x_3775_ = lean_unsigned_to_nat(1u);
v___x_3776_ = lean_nat_sub(v_size_3753_, v___x_3775_);
lean_dec(v_size_3753_);
v___x_3777_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3752_, v_bkt_3768_);
v___x_3778_ = lean_array_uset(v_buckets_x27_3774_, v___x_3767_, v___x_3777_);
if (v_isShared_3772_ == 0)
{
lean_ctor_set(v___x_3771_, 1, v___x_3778_);
lean_ctor_set(v___x_3771_, 0, v___x_3776_);
v___x_3780_ = v___x_3771_;
goto v_reusejp_3779_;
}
else
{
lean_object* v_reuseFailAlloc_3781_; 
v_reuseFailAlloc_3781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3781_, 0, v___x_3776_);
lean_ctor_set(v_reuseFailAlloc_3781_, 1, v___x_3778_);
v___x_3780_ = v_reuseFailAlloc_3781_;
goto v_reusejp_3779_;
}
v_reusejp_3779_:
{
return v___x_3780_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg___boxed(lean_object* v_m_3785_, lean_object* v_a_3786_){
_start:
{
lean_object* v_res_3787_; 
v_res_3787_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_m_3785_, v_a_3786_);
lean_dec(v_a_3786_);
return v_res_3787_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(lean_object* v_as_3788_, size_t v_i_3789_, size_t v_stop_3790_, lean_object* v_b_3791_, lean_object* v___y_3792_, lean_object* v___y_3793_){
_start:
{
uint8_t v___x_3795_; 
v___x_3795_ = lean_usize_dec_eq(v_i_3789_, v_stop_3790_);
if (v___x_3795_ == 0)
{
lean_object* v___x_3796_; lean_object* v_fvarId_3797_; lean_object* v___x_3798_; 
v___x_3796_ = lean_array_uget_borrowed(v_as_3788_, v_i_3789_);
v_fvarId_3797_ = lean_ctor_get(v___x_3796_, 0);
lean_inc(v_fvarId_3797_);
v___x_3798_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3797_, v_b_3791_, v___y_3792_, v___y_3793_);
if (lean_ptr_tag(v___x_3798_) == 0)
{
lean_object* v_a_3799_; lean_object* v___x_3800_; lean_object* v_vars_3801_; lean_object* v_borrows_3802_; lean_object* v___x_3804_; uint8_t v_isShared_3805_; uint8_t v_isSharedCheck_3815_; 
v_a_3799_ = lean_ctor_get(v___x_3798_, 0);
lean_inc(v_a_3799_);
lean_dec_ref_known(v___x_3798_, 1);
v___x_3800_ = lean_st_ref_take(v___y_3793_);
v_vars_3801_ = lean_ctor_get(v___x_3800_, 0);
v_borrows_3802_ = lean_ctor_get(v___x_3800_, 1);
v_isSharedCheck_3815_ = !lean_is_exclusive(v___x_3800_);
if (v_isSharedCheck_3815_ == 0)
{
v___x_3804_ = v___x_3800_;
v_isShared_3805_ = v_isSharedCheck_3815_;
goto v_resetjp_3803_;
}
else
{
lean_inc(v_borrows_3802_);
lean_inc(v_vars_3801_);
lean_dec(v___x_3800_);
v___x_3804_ = lean_box(0);
v_isShared_3805_ = v_isSharedCheck_3815_;
goto v_resetjp_3803_;
}
v_resetjp_3803_:
{
lean_object* v_vars_3806_; lean_object* v_borrows_3807_; lean_object* v___x_3809_; 
v_vars_3806_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_vars_3801_, v_fvarId_3797_);
v_borrows_3807_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_borrows_3802_, v_fvarId_3797_);
if (v_isShared_3805_ == 0)
{
lean_ctor_set(v___x_3804_, 1, v_borrows_3807_);
lean_ctor_set(v___x_3804_, 0, v_vars_3806_);
v___x_3809_ = v___x_3804_;
goto v_reusejp_3808_;
}
else
{
lean_object* v_reuseFailAlloc_3814_; 
v_reuseFailAlloc_3814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3814_, 0, v_vars_3806_);
lean_ctor_set(v_reuseFailAlloc_3814_, 1, v_borrows_3807_);
v___x_3809_ = v_reuseFailAlloc_3814_;
goto v_reusejp_3808_;
}
v_reusejp_3808_:
{
lean_object* v___x_3810_; size_t v___x_3811_; size_t v___x_3812_; 
v___x_3810_ = lean_st_ref_put(v___y_3793_, v___x_3809_);
v___x_3811_ = ((size_t)1ULL);
v___x_3812_ = lean_usize_add(v_i_3789_, v___x_3811_);
v_i_3789_ = v___x_3812_;
v_b_3791_ = v_a_3799_;
goto _start;
}
}
}
else
{
return v___x_3798_;
}
}
else
{
lean_object* v___x_3816_; 
v___x_3816_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3816_, 0, v_b_3791_);
return v___x_3816_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg___boxed(lean_object* v_as_3817_, lean_object* v_i_3818_, lean_object* v_stop_3819_, lean_object* v_b_3820_, lean_object* v___y_3821_, lean_object* v___y_3822_, lean_object* v___y_3823_){
_start:
{
size_t v_i_boxed_3824_; size_t v_stop_boxed_3825_; lean_object* v_res_3826_; 
v_i_boxed_3824_ = lean_unbox_usize(v_i_3818_);
lean_dec(v_i_3818_);
v_stop_boxed_3825_ = lean_unbox_usize(v_stop_3819_);
lean_dec(v_stop_3819_);
v_res_3826_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(v_as_3817_, v_i_boxed_3824_, v_stop_boxed_3825_, v_b_3820_, v___y_3821_, v___y_3822_);
lean_dec(v___y_3822_);
lean_dec_ref(v___y_3821_);
lean_dec_ref(v_as_3817_);
return v_res_3826_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(lean_object* v_ps_3827_, lean_object* v_k_3828_, lean_object* v_a_3829_, lean_object* v_a_3830_, lean_object* v_a_3831_, lean_object* v_a_3832_, lean_object* v_a_3833_, lean_object* v_a_3834_){
_start:
{
lean_object* v___x_3836_; lean_object* v___x_3837_; uint8_t v___x_3838_; 
v___x_3836_ = lean_unsigned_to_nat(0u);
v___x_3837_ = lean_array_get_size(v_ps_3827_);
v___x_3838_ = lean_nat_dec_lt(v___x_3836_, v___x_3837_);
if (v___x_3838_ == 0)
{
lean_object* v___x_3839_; 
v___x_3839_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3839_, 0, v_k_3828_);
return v___x_3839_;
}
else
{
size_t v___x_3840_; size_t v___x_3841_; lean_object* v___x_3842_; 
v___x_3840_ = ((size_t)0ULL);
v___x_3841_ = lean_usize_of_nat(v___x_3837_);
v___x_3842_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(v_ps_3827_, v___x_3840_, v___x_3841_, v_k_3828_, v_a_3829_, v_a_3830_);
return v___x_3842_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams___boxed(lean_object* v_ps_3843_, lean_object* v_k_3844_, lean_object* v_a_3845_, lean_object* v_a_3846_, lean_object* v_a_3847_, lean_object* v_a_3848_, lean_object* v_a_3849_, lean_object* v_a_3850_, lean_object* v_a_3851_){
_start:
{
lean_object* v_res_3852_; 
v_res_3852_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_ps_3843_, v_k_3844_, v_a_3845_, v_a_3846_, v_a_3847_, v_a_3848_, v_a_3849_, v_a_3850_);
lean_dec(v_a_3850_);
lean_dec_ref(v_a_3849_);
lean_dec(v_a_3848_);
lean_dec_ref(v_a_3847_);
lean_dec(v_a_3846_);
lean_dec_ref(v_a_3845_);
lean_dec_ref(v_ps_3843_);
return v_res_3852_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0(lean_object* v_00_u03b2_3853_, lean_object* v_m_3854_, lean_object* v_a_3855_){
_start:
{
lean_object* v___x_3856_; 
v___x_3856_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_m_3854_, v_a_3855_);
return v___x_3856_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___boxed(lean_object* v_00_u03b2_3857_, lean_object* v_m_3858_, lean_object* v_a_3859_){
_start:
{
lean_object* v_res_3860_; 
v_res_3860_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0(v_00_u03b2_3857_, v_m_3858_, v_a_3859_);
lean_dec(v_a_3859_);
return v_res_3860_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1(lean_object* v_as_3861_, size_t v_i_3862_, size_t v_stop_3863_, lean_object* v_b_3864_, lean_object* v___y_3865_, lean_object* v___y_3866_, lean_object* v___y_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_, lean_object* v___y_3870_){
_start:
{
lean_object* v___x_3872_; 
v___x_3872_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(v_as_3861_, v_i_3862_, v_stop_3863_, v_b_3864_, v___y_3865_, v___y_3866_);
return v___x_3872_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___boxed(lean_object* v_as_3873_, lean_object* v_i_3874_, lean_object* v_stop_3875_, lean_object* v_b_3876_, lean_object* v___y_3877_, lean_object* v___y_3878_, lean_object* v___y_3879_, lean_object* v___y_3880_, lean_object* v___y_3881_, lean_object* v___y_3882_, lean_object* v___y_3883_){
_start:
{
size_t v_i_boxed_3884_; size_t v_stop_boxed_3885_; lean_object* v_res_3886_; 
v_i_boxed_3884_ = lean_unbox_usize(v_i_3874_);
lean_dec(v_i_3874_);
v_stop_boxed_3885_ = lean_unbox_usize(v_stop_3875_);
lean_dec(v_stop_3875_);
v_res_3886_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1(v_as_3873_, v_i_boxed_3884_, v_stop_boxed_3885_, v_b_3876_, v___y_3877_, v___y_3878_, v___y_3879_, v___y_3880_, v___y_3881_, v___y_3882_);
lean_dec(v___y_3882_);
lean_dec_ref(v___y_3881_);
lean_dec(v___y_3880_);
lean_dec_ref(v___y_3879_);
lean_dec(v___y_3878_);
lean_dec_ref(v___y_3877_);
lean_dec_ref(v_as_3873_);
return v_res_3886_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0(lean_object* v_00_u03b2_3887_, lean_object* v_a_3888_, lean_object* v_x_3889_){
_start:
{
lean_object* v___x_3890_; 
v___x_3890_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3888_, v_x_3889_);
return v___x_3890_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3891_, lean_object* v_a_3892_, lean_object* v_x_3893_){
_start:
{
lean_object* v_res_3894_; 
v_res_3894_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0(v_00_u03b2_3891_, v_a_3892_, v_x_3893_);
lean_dec(v_a_3892_);
return v_res_3894_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3895_; 
v___x_3895_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_3895_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(lean_object* v_msg_3896_){
_start:
{
lean_object* v___x_3897_; lean_object* v___x_3898_; 
v___x_3897_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0);
v___x_3898_ = lean_panic_fn_borrowed(v___x_3897_, v_msg_3896_);
return v___x_3898_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0(void){
_start:
{
lean_object* v___x_3899_; 
v___x_3899_ = l_Lean_Compiler_LCNF_instInhabitedSignature_default___redArg();
return v___x_3899_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1(lean_object* v_msg_3900_){
_start:
{
lean_object* v___x_3901_; lean_object* v___x_3902_; 
v___x_3901_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0);
v___x_3902_ = lean_panic_fn_borrowed(v___x_3901_, v_msg_3900_);
return v___x_3902_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(lean_object* v_msg_3903_, lean_object* v___y_3904_, lean_object* v___y_3905_, lean_object* v___y_3906_, lean_object* v___y_3907_, lean_object* v___y_3908_, lean_object* v___y_3909_){
_start:
{
lean_object* v___x_3911_; lean_object* v___x_3912_; lean_object* v_toApplicative_3913_; lean_object* v___x_3915_; uint8_t v_isShared_3916_; uint8_t v_isSharedCheck_3976_; 
v___x_3911_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0);
v___x_3912_ = l_StateRefT_x27_instMonad___redArg(v___x_3911_);
v_toApplicative_3913_ = lean_ctor_get(v___x_3912_, 0);
v_isSharedCheck_3976_ = !lean_is_exclusive(v___x_3912_);
if (v_isSharedCheck_3976_ == 0)
{
lean_object* v_unused_3977_; 
v_unused_3977_ = lean_ctor_get(v___x_3912_, 1);
lean_dec(v_unused_3977_);
v___x_3915_ = v___x_3912_;
v_isShared_3916_ = v_isSharedCheck_3976_;
goto v_resetjp_3914_;
}
else
{
lean_inc(v_toApplicative_3913_);
lean_dec(v___x_3912_);
v___x_3915_ = lean_box(0);
v_isShared_3916_ = v_isSharedCheck_3976_;
goto v_resetjp_3914_;
}
v_resetjp_3914_:
{
lean_object* v_toFunctor_3917_; lean_object* v_toSeq_3918_; lean_object* v_toSeqLeft_3919_; lean_object* v_toSeqRight_3920_; lean_object* v___x_3922_; uint8_t v_isShared_3923_; uint8_t v_isSharedCheck_3974_; 
v_toFunctor_3917_ = lean_ctor_get(v_toApplicative_3913_, 0);
v_toSeq_3918_ = lean_ctor_get(v_toApplicative_3913_, 2);
v_toSeqLeft_3919_ = lean_ctor_get(v_toApplicative_3913_, 3);
v_toSeqRight_3920_ = lean_ctor_get(v_toApplicative_3913_, 4);
v_isSharedCheck_3974_ = !lean_is_exclusive(v_toApplicative_3913_);
if (v_isSharedCheck_3974_ == 0)
{
lean_object* v_unused_3975_; 
v_unused_3975_ = lean_ctor_get(v_toApplicative_3913_, 1);
lean_dec(v_unused_3975_);
v___x_3922_ = v_toApplicative_3913_;
v_isShared_3923_ = v_isSharedCheck_3974_;
goto v_resetjp_3921_;
}
else
{
lean_inc(v_toSeqRight_3920_);
lean_inc(v_toSeqLeft_3919_);
lean_inc(v_toSeq_3918_);
lean_inc(v_toFunctor_3917_);
lean_dec(v_toApplicative_3913_);
v___x_3922_ = lean_box(0);
v_isShared_3923_ = v_isSharedCheck_3974_;
goto v_resetjp_3921_;
}
v_resetjp_3921_:
{
lean_object* v___f_3924_; lean_object* v___f_3925_; lean_object* v___f_3926_; lean_object* v___f_3927_; lean_object* v___x_3928_; lean_object* v___f_3929_; lean_object* v___f_3930_; lean_object* v___f_3931_; lean_object* v___x_3933_; 
v___f_3924_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__1));
v___f_3925_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__2));
lean_inc_ref(v_toFunctor_3917_);
v___f_3926_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3926_, 0, v_toFunctor_3917_);
v___f_3927_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3927_, 0, v_toFunctor_3917_);
v___x_3928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3928_, 0, v___f_3926_);
lean_ctor_set(v___x_3928_, 1, v___f_3927_);
v___f_3929_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3929_, 0, v_toSeqRight_3920_);
v___f_3930_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3930_, 0, v_toSeqLeft_3919_);
v___f_3931_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3931_, 0, v_toSeq_3918_);
if (v_isShared_3923_ == 0)
{
lean_ctor_set(v___x_3922_, 4, v___f_3929_);
lean_ctor_set(v___x_3922_, 3, v___f_3930_);
lean_ctor_set(v___x_3922_, 2, v___f_3931_);
lean_ctor_set(v___x_3922_, 1, v___f_3924_);
lean_ctor_set(v___x_3922_, 0, v___x_3928_);
v___x_3933_ = v___x_3922_;
goto v_reusejp_3932_;
}
else
{
lean_object* v_reuseFailAlloc_3973_; 
v_reuseFailAlloc_3973_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3973_, 0, v___x_3928_);
lean_ctor_set(v_reuseFailAlloc_3973_, 1, v___f_3924_);
lean_ctor_set(v_reuseFailAlloc_3973_, 2, v___f_3931_);
lean_ctor_set(v_reuseFailAlloc_3973_, 3, v___f_3930_);
lean_ctor_set(v_reuseFailAlloc_3973_, 4, v___f_3929_);
v___x_3933_ = v_reuseFailAlloc_3973_;
goto v_reusejp_3932_;
}
v_reusejp_3932_:
{
lean_object* v___x_3935_; 
if (v_isShared_3916_ == 0)
{
lean_ctor_set(v___x_3915_, 1, v___f_3925_);
lean_ctor_set(v___x_3915_, 0, v___x_3933_);
v___x_3935_ = v___x_3915_;
goto v_reusejp_3934_;
}
else
{
lean_object* v_reuseFailAlloc_3972_; 
v_reuseFailAlloc_3972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3972_, 0, v___x_3933_);
lean_ctor_set(v_reuseFailAlloc_3972_, 1, v___f_3925_);
v___x_3935_ = v_reuseFailAlloc_3972_;
goto v_reusejp_3934_;
}
v_reusejp_3934_:
{
lean_object* v___x_3936_; lean_object* v_toApplicative_3937_; lean_object* v___x_3939_; uint8_t v_isShared_3940_; uint8_t v_isSharedCheck_3970_; 
v___x_3936_ = l_StateRefT_x27_instMonad___redArg(v___x_3935_);
v_toApplicative_3937_ = lean_ctor_get(v___x_3936_, 0);
v_isSharedCheck_3970_ = !lean_is_exclusive(v___x_3936_);
if (v_isSharedCheck_3970_ == 0)
{
lean_object* v_unused_3971_; 
v_unused_3971_ = lean_ctor_get(v___x_3936_, 1);
lean_dec(v_unused_3971_);
v___x_3939_ = v___x_3936_;
v_isShared_3940_ = v_isSharedCheck_3970_;
goto v_resetjp_3938_;
}
else
{
lean_inc(v_toApplicative_3937_);
lean_dec(v___x_3936_);
v___x_3939_ = lean_box(0);
v_isShared_3940_ = v_isSharedCheck_3970_;
goto v_resetjp_3938_;
}
v_resetjp_3938_:
{
lean_object* v_toFunctor_3941_; lean_object* v_toSeq_3942_; lean_object* v_toSeqLeft_3943_; lean_object* v_toSeqRight_3944_; lean_object* v___x_3946_; uint8_t v_isShared_3947_; uint8_t v_isSharedCheck_3968_; 
v_toFunctor_3941_ = lean_ctor_get(v_toApplicative_3937_, 0);
v_toSeq_3942_ = lean_ctor_get(v_toApplicative_3937_, 2);
v_toSeqLeft_3943_ = lean_ctor_get(v_toApplicative_3937_, 3);
v_toSeqRight_3944_ = lean_ctor_get(v_toApplicative_3937_, 4);
v_isSharedCheck_3968_ = !lean_is_exclusive(v_toApplicative_3937_);
if (v_isSharedCheck_3968_ == 0)
{
lean_object* v_unused_3969_; 
v_unused_3969_ = lean_ctor_get(v_toApplicative_3937_, 1);
lean_dec(v_unused_3969_);
v___x_3946_ = v_toApplicative_3937_;
v_isShared_3947_ = v_isSharedCheck_3968_;
goto v_resetjp_3945_;
}
else
{
lean_inc(v_toSeqRight_3944_);
lean_inc(v_toSeqLeft_3943_);
lean_inc(v_toSeq_3942_);
lean_inc(v_toFunctor_3941_);
lean_dec(v_toApplicative_3937_);
v___x_3946_ = lean_box(0);
v_isShared_3947_ = v_isSharedCheck_3968_;
goto v_resetjp_3945_;
}
v_resetjp_3945_:
{
lean_object* v___f_3948_; lean_object* v___f_3949_; lean_object* v___f_3950_; lean_object* v___f_3951_; lean_object* v___x_3952_; lean_object* v___f_3953_; lean_object* v___f_3954_; lean_object* v___f_3955_; lean_object* v___x_3957_; 
v___f_3948_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__3));
v___f_3949_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__4));
lean_inc_ref(v_toFunctor_3941_);
v___f_3950_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3950_, 0, v_toFunctor_3941_);
v___f_3951_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3951_, 0, v_toFunctor_3941_);
v___x_3952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3952_, 0, v___f_3950_);
lean_ctor_set(v___x_3952_, 1, v___f_3951_);
v___f_3953_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3953_, 0, v_toSeqRight_3944_);
v___f_3954_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3954_, 0, v_toSeqLeft_3943_);
v___f_3955_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3955_, 0, v_toSeq_3942_);
if (v_isShared_3947_ == 0)
{
lean_ctor_set(v___x_3946_, 4, v___f_3953_);
lean_ctor_set(v___x_3946_, 3, v___f_3954_);
lean_ctor_set(v___x_3946_, 2, v___f_3955_);
lean_ctor_set(v___x_3946_, 1, v___f_3948_);
lean_ctor_set(v___x_3946_, 0, v___x_3952_);
v___x_3957_ = v___x_3946_;
goto v_reusejp_3956_;
}
else
{
lean_object* v_reuseFailAlloc_3967_; 
v_reuseFailAlloc_3967_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3967_, 0, v___x_3952_);
lean_ctor_set(v_reuseFailAlloc_3967_, 1, v___f_3948_);
lean_ctor_set(v_reuseFailAlloc_3967_, 2, v___f_3955_);
lean_ctor_set(v_reuseFailAlloc_3967_, 3, v___f_3954_);
lean_ctor_set(v_reuseFailAlloc_3967_, 4, v___f_3953_);
v___x_3957_ = v_reuseFailAlloc_3967_;
goto v_reusejp_3956_;
}
v_reusejp_3956_:
{
lean_object* v___x_3959_; 
if (v_isShared_3940_ == 0)
{
lean_ctor_set(v___x_3939_, 1, v___f_3949_);
lean_ctor_set(v___x_3939_, 0, v___x_3957_);
v___x_3959_ = v___x_3939_;
goto v_reusejp_3958_;
}
else
{
lean_object* v_reuseFailAlloc_3966_; 
v_reuseFailAlloc_3966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3966_, 0, v___x_3957_);
lean_ctor_set(v_reuseFailAlloc_3966_, 1, v___f_3949_);
v___x_3959_ = v_reuseFailAlloc_3966_;
goto v_reusejp_3958_;
}
v_reusejp_3958_:
{
lean_object* v___x_3960_; lean_object* v___x_3961_; lean_object* v___x_3962_; lean_object* v___f_3963_; lean_object* v___x_13511__overap_3964_; lean_object* v___x_3965_; 
v___x_3960_ = l_StateRefT_x27_instMonad___redArg(v___x_3959_);
v___x_3961_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0);
v___x_3962_ = l_instInhabitedOfMonad___redArg(v___x_3960_, v___x_3961_);
v___f_3963_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3963_, 0, v___x_3962_);
v___x_13511__overap_3964_ = lean_panic_fn_borrowed(v___f_3963_, v_msg_3903_);
lean_dec_ref(v___f_3963_);
lean_inc(v___y_3909_);
lean_inc_ref(v___y_3908_);
lean_inc(v___y_3907_);
lean_inc_ref(v___y_3906_);
lean_inc(v___y_3905_);
lean_inc_ref(v___y_3904_);
v___x_3965_ = lean_apply_7(v___x_13511__overap_3964_, v___y_3904_, v___y_3905_, v___y_3906_, v___y_3907_, v___y_3908_, v___y_3909_, lean_box(0));
return v___x_3965_;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2___boxed(lean_object* v_msg_3978_, lean_object* v___y_3979_, lean_object* v___y_3980_, lean_object* v___y_3981_, lean_object* v___y_3982_, lean_object* v___y_3983_, lean_object* v___y_3984_, lean_object* v___y_3985_){
_start:
{
lean_object* v_res_3986_; 
v_res_3986_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(v_msg_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_);
lean_dec(v___y_3984_);
lean_dec_ref(v___y_3983_);
lean_dec(v___y_3982_);
lean_dec_ref(v___y_3981_);
lean_dec(v___y_3980_);
lean_dec_ref(v___y_3979_);
return v_res_3986_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2(void){
_start:
{
lean_object* v___x_3989_; lean_object* v___x_3990_; lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; lean_object* v___x_3994_; 
v___x_3989_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_3990_ = lean_unsigned_to_nat(9u);
v___x_3991_ = lean_unsigned_to_nat(639u);
v___x_3992_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__1));
v___x_3993_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__0));
v___x_3994_ = l_mkPanicMessageWithDecl(v___x_3993_, v___x_3992_, v___x_3991_, v___x_3990_, v___x_3989_);
return v___x_3994_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11(void){
_start:
{
lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___x_4009_; lean_object* v___x_4010_; lean_object* v___x_4011_; lean_object* v___x_4012_; 
v___x_4007_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__10));
v___x_4008_ = lean_unsigned_to_nat(14u);
v___x_4009_ = lean_unsigned_to_nat(22u);
v___x_4010_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__9));
v___x_4011_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__8));
v___x_4012_ = l_mkPanicMessageWithDecl(v___x_4011_, v___x_4010_, v___x_4009_, v___x_4008_, v___x_4007_);
return v___x_4012_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13(void){
_start:
{
lean_object* v___x_4014_; lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; 
v___x_4014_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_4015_ = lean_unsigned_to_nat(22u);
v___x_4016_ = lean_unsigned_to_nat(575u);
v___x_4017_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__12));
v___x_4018_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_4019_ = l_mkPanicMessageWithDecl(v___x_4018_, v___x_4017_, v___x_4016_, v___x_4015_, v___x_4014_);
return v___x_4019_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(lean_object* v_code_4020_, lean_object* v_decl_4021_, lean_object* v_k_4022_, lean_object* v_a_4023_, lean_object* v_a_4024_, lean_object* v_a_4025_, lean_object* v_a_4026_, lean_object* v_a_4027_, lean_object* v_a_4028_){
_start:
{
lean_object* v_fvarId_4030_; lean_object* v_value_4031_; lean_object* v_k_4033_; lean_object* v___y_4034_; lean_object* v___y_4035_; lean_object* v___y_4036_; lean_object* v___y_4037_; lean_object* v___y_4038_; lean_object* v___y_4039_; lean_object* v_k_4071_; lean_object* v___y_4072_; lean_object* v___y_4073_; lean_object* v___y_4074_; lean_object* v___y_4075_; lean_object* v___y_4076_; lean_object* v___y_4077_; lean_object* v___x_4106_; 
v_fvarId_4030_ = lean_ctor_get(v_decl_4021_, 0);
lean_inc_n(v_fvarId_4030_, 2);
v_value_4031_ = lean_ctor_get(v_decl_4021_, 3);
lean_inc(v_value_4031_);
v___x_4106_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_4030_, v_k_4022_, v_a_4023_, v_a_4024_);
switch(lean_obj_tag(v_value_4031_))
{
case 4:
{
lean_object* v_a_4107_; lean_object* v___x_4109_; uint8_t v_isShared_4110_; uint8_t v_isSharedCheck_4149_; 
v_a_4107_ = lean_ctor_get(v___x_4106_, 0);
v_isSharedCheck_4149_ = !lean_is_exclusive(v___x_4106_);
if (v_isSharedCheck_4149_ == 0)
{
v___x_4109_ = v___x_4106_;
v_isShared_4110_ = v_isSharedCheck_4149_;
goto v_resetjp_4108_;
}
else
{
lean_inc(v_a_4107_);
lean_dec(v___x_4106_);
v___x_4109_ = lean_box(0);
v_isShared_4110_ = v_isSharedCheck_4149_;
goto v_resetjp_4108_;
}
v_resetjp_4108_:
{
lean_object* v_fvarId_4111_; lean_object* v_args_4112_; lean_object* v___x_4114_; 
v_fvarId_4111_ = lean_ctor_get(v_value_4031_, 0);
v_args_4112_ = lean_ctor_get(v_value_4031_, 1);
lean_inc(v_fvarId_4111_);
if (v_isShared_4110_ == 0)
{
lean_ctor_set_tag(v___x_4109_, 1);
lean_ctor_set(v___x_4109_, 0, v_fvarId_4111_);
v___x_4114_ = v___x_4109_;
goto v_reusejp_4113_;
}
else
{
lean_object* v_reuseFailAlloc_4148_; 
v_reuseFailAlloc_4148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4148_, 0, v_fvarId_4111_);
v___x_4114_ = v_reuseFailAlloc_4148_;
goto v_reusejp_4113_;
}
v_reusejp_4113_:
{
lean_object* v___x_4115_; lean_object* v___y_4117_; 
lean_inc_ref(v_args_4112_);
v___x_4115_ = lean_array_push(v_args_4112_, v___x_4114_);
if (lean_ptr_tag(v_code_4020_) == 0)
{
lean_object* v_decl_4120_; lean_object* v_k_4121_; size_t v___x_4122_; size_t v___x_4123_; uint8_t v___x_4124_; 
v_decl_4120_ = lean_ctor_get(v_code_4020_, 0);
v_k_4121_ = lean_ctor_get(v_code_4020_, 1);
v___x_4122_ = lean_ptr_addr(v_k_4121_);
v___x_4123_ = lean_ptr_addr(v_a_4107_);
v___x_4124_ = lean_usize_dec_eq(v___x_4122_, v___x_4123_);
if (v___x_4124_ == 0)
{
lean_object* v___x_4126_; uint8_t v_isShared_4127_; uint8_t v_isSharedCheck_4131_; 
v_isSharedCheck_4131_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4131_ == 0)
{
lean_object* v_unused_4132_; lean_object* v_unused_4133_; 
v_unused_4132_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4132_);
v_unused_4133_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4133_);
v___x_4126_ = v_code_4020_;
v_isShared_4127_ = v_isSharedCheck_4131_;
goto v_resetjp_4125_;
}
else
{
lean_dec(v_code_4020_);
v___x_4126_ = lean_box(0);
v_isShared_4127_ = v_isSharedCheck_4131_;
goto v_resetjp_4125_;
}
v_resetjp_4125_:
{
lean_object* v___x_4129_; 
if (v_isShared_4127_ == 0)
{
lean_ctor_set(v___x_4126_, 1, v_a_4107_);
lean_ctor_set(v___x_4126_, 0, v_decl_4021_);
v___x_4129_ = v___x_4126_;
goto v_reusejp_4128_;
}
else
{
lean_object* v_reuseFailAlloc_4130_; 
v_reuseFailAlloc_4130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4130_, 0, v_decl_4021_);
lean_ctor_set(v_reuseFailAlloc_4130_, 1, v_a_4107_);
v___x_4129_ = v_reuseFailAlloc_4130_;
goto v_reusejp_4128_;
}
v_reusejp_4128_:
{
v___y_4117_ = v___x_4129_;
goto v___jp_4116_;
}
}
}
else
{
size_t v___x_4134_; size_t v___x_4135_; uint8_t v___x_4136_; 
v___x_4134_ = lean_ptr_addr(v_decl_4120_);
v___x_4135_ = lean_ptr_addr(v_decl_4021_);
v___x_4136_ = lean_usize_dec_eq(v___x_4134_, v___x_4135_);
if (v___x_4136_ == 0)
{
lean_object* v___x_4138_; uint8_t v_isShared_4139_; uint8_t v_isSharedCheck_4143_; 
v_isSharedCheck_4143_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4143_ == 0)
{
lean_object* v_unused_4144_; lean_object* v_unused_4145_; 
v_unused_4144_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4144_);
v_unused_4145_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4145_);
v___x_4138_ = v_code_4020_;
v_isShared_4139_ = v_isSharedCheck_4143_;
goto v_resetjp_4137_;
}
else
{
lean_dec(v_code_4020_);
v___x_4138_ = lean_box(0);
v_isShared_4139_ = v_isSharedCheck_4143_;
goto v_resetjp_4137_;
}
v_resetjp_4137_:
{
lean_object* v___x_4141_; 
if (v_isShared_4139_ == 0)
{
lean_ctor_set(v___x_4138_, 1, v_a_4107_);
lean_ctor_set(v___x_4138_, 0, v_decl_4021_);
v___x_4141_ = v___x_4138_;
goto v_reusejp_4140_;
}
else
{
lean_object* v_reuseFailAlloc_4142_; 
v_reuseFailAlloc_4142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4142_, 0, v_decl_4021_);
lean_ctor_set(v_reuseFailAlloc_4142_, 1, v_a_4107_);
v___x_4141_ = v_reuseFailAlloc_4142_;
goto v_reusejp_4140_;
}
v_reusejp_4140_:
{
v___y_4117_ = v___x_4141_;
goto v___jp_4116_;
}
}
}
else
{
lean_dec(v_a_4107_);
lean_dec_ref(v_decl_4021_);
v___y_4117_ = v_code_4020_;
goto v___jp_4116_;
}
}
}
else
{
lean_object* v___x_4146_; lean_object* v___x_4147_; 
lean_dec(v_a_4107_);
lean_dec_ref(v_decl_4021_);
lean_dec_ref(v_code_4020_);
v___x_4146_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4147_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4146_);
v___y_4117_ = v___x_4147_;
goto v___jp_4116_;
}
v___jp_4116_:
{
lean_object* v___x_4118_; 
v___x_4118_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v___x_4115_, v___y_4117_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_);
lean_dec_ref(v___x_4115_);
if (lean_ptr_tag(v___x_4118_) == 0)
{
lean_object* v_a_4119_; 
v_a_4119_ = lean_ctor_get(v___x_4118_, 0);
lean_inc(v_a_4119_);
lean_dec_ref_known(v___x_4118_, 1);
v_k_4033_ = v_a_4119_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
else
{
lean_dec_ref_known(v_value_4031_, 2);
lean_dec(v_fvarId_4030_);
return v___x_4118_;
}
}
}
}
}
case 5:
{
lean_object* v_a_4150_; lean_object* v_args_4151_; lean_object* v___y_4153_; 
v_a_4150_ = lean_ctor_get(v___x_4106_, 0);
lean_inc(v_a_4150_);
lean_dec_ref(v___x_4106_);
v_args_4151_ = lean_ctor_get(v_value_4031_, 1);
if (lean_ptr_tag(v_code_4020_) == 0)
{
lean_object* v_decl_4156_; lean_object* v_k_4157_; size_t v___x_4158_; size_t v___x_4159_; uint8_t v___x_4160_; 
v_decl_4156_ = lean_ctor_get(v_code_4020_, 0);
v_k_4157_ = lean_ctor_get(v_code_4020_, 1);
v___x_4158_ = lean_ptr_addr(v_k_4157_);
v___x_4159_ = lean_ptr_addr(v_a_4150_);
v___x_4160_ = lean_usize_dec_eq(v___x_4158_, v___x_4159_);
if (v___x_4160_ == 0)
{
lean_object* v___x_4162_; uint8_t v_isShared_4163_; uint8_t v_isSharedCheck_4167_; 
v_isSharedCheck_4167_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4167_ == 0)
{
lean_object* v_unused_4168_; lean_object* v_unused_4169_; 
v_unused_4168_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4168_);
v_unused_4169_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4169_);
v___x_4162_ = v_code_4020_;
v_isShared_4163_ = v_isSharedCheck_4167_;
goto v_resetjp_4161_;
}
else
{
lean_dec(v_code_4020_);
v___x_4162_ = lean_box(0);
v_isShared_4163_ = v_isSharedCheck_4167_;
goto v_resetjp_4161_;
}
v_resetjp_4161_:
{
lean_object* v___x_4165_; 
if (v_isShared_4163_ == 0)
{
lean_ctor_set(v___x_4162_, 1, v_a_4150_);
lean_ctor_set(v___x_4162_, 0, v_decl_4021_);
v___x_4165_ = v___x_4162_;
goto v_reusejp_4164_;
}
else
{
lean_object* v_reuseFailAlloc_4166_; 
v_reuseFailAlloc_4166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4166_, 0, v_decl_4021_);
lean_ctor_set(v_reuseFailAlloc_4166_, 1, v_a_4150_);
v___x_4165_ = v_reuseFailAlloc_4166_;
goto v_reusejp_4164_;
}
v_reusejp_4164_:
{
v___y_4153_ = v___x_4165_;
goto v___jp_4152_;
}
}
}
else
{
size_t v___x_4170_; size_t v___x_4171_; uint8_t v___x_4172_; 
v___x_4170_ = lean_ptr_addr(v_decl_4156_);
v___x_4171_ = lean_ptr_addr(v_decl_4021_);
v___x_4172_ = lean_usize_dec_eq(v___x_4170_, v___x_4171_);
if (v___x_4172_ == 0)
{
lean_object* v___x_4174_; uint8_t v_isShared_4175_; uint8_t v_isSharedCheck_4179_; 
v_isSharedCheck_4179_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4179_ == 0)
{
lean_object* v_unused_4180_; lean_object* v_unused_4181_; 
v_unused_4180_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4180_);
v_unused_4181_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4181_);
v___x_4174_ = v_code_4020_;
v_isShared_4175_ = v_isSharedCheck_4179_;
goto v_resetjp_4173_;
}
else
{
lean_dec(v_code_4020_);
v___x_4174_ = lean_box(0);
v_isShared_4175_ = v_isSharedCheck_4179_;
goto v_resetjp_4173_;
}
v_resetjp_4173_:
{
lean_object* v___x_4177_; 
if (v_isShared_4175_ == 0)
{
lean_ctor_set(v___x_4174_, 1, v_a_4150_);
lean_ctor_set(v___x_4174_, 0, v_decl_4021_);
v___x_4177_ = v___x_4174_;
goto v_reusejp_4176_;
}
else
{
lean_object* v_reuseFailAlloc_4178_; 
v_reuseFailAlloc_4178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4178_, 0, v_decl_4021_);
lean_ctor_set(v_reuseFailAlloc_4178_, 1, v_a_4150_);
v___x_4177_ = v_reuseFailAlloc_4178_;
goto v_reusejp_4176_;
}
v_reusejp_4176_:
{
v___y_4153_ = v___x_4177_;
goto v___jp_4152_;
}
}
}
else
{
lean_dec(v_a_4150_);
lean_dec_ref(v_decl_4021_);
v___y_4153_ = v_code_4020_;
goto v___jp_4152_;
}
}
}
else
{
lean_object* v___x_4182_; lean_object* v___x_4183_; 
lean_dec(v_a_4150_);
lean_dec_ref(v_decl_4021_);
lean_dec_ref(v_code_4020_);
v___x_4182_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4183_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4182_);
v___y_4153_ = v___x_4183_;
goto v___jp_4152_;
}
v___jp_4152_:
{
lean_object* v___x_4154_; 
v___x_4154_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_4151_, v___y_4153_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_);
if (lean_ptr_tag(v___x_4154_) == 0)
{
lean_object* v_a_4155_; 
v_a_4155_ = lean_ctor_get(v___x_4154_, 0);
lean_inc(v_a_4155_);
lean_dec_ref_known(v___x_4154_, 1);
v_k_4033_ = v_a_4155_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
else
{
lean_dec_ref_known(v_value_4031_, 2);
lean_dec(v_fvarId_4030_);
return v___x_4154_;
}
}
}
case 6:
{
lean_object* v_a_4184_; lean_object* v_var_4185_; lean_object* v___x_4186_; lean_object* v_a_4187_; lean_object* v___x_4188_; lean_object* v_borrows_4189_; uint8_t v___x_4190_; 
v_a_4184_ = lean_ctor_get(v___x_4106_, 0);
lean_inc(v_a_4184_);
lean_dec_ref(v___x_4106_);
v_var_4185_ = lean_ctor_get(v_value_4031_, 1);
lean_inc(v_var_4185_);
v___x_4186_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_var_4185_, v_a_4184_, v_a_4023_, v_a_4024_);
v_a_4187_ = lean_ctor_get(v___x_4186_, 0);
lean_inc(v_a_4187_);
lean_dec_ref(v___x_4186_);
v___x_4188_ = lean_st_ref_get(v_a_4024_);
v_borrows_4189_ = lean_ctor_get(v___x_4188_, 1);
lean_inc_ref(v_borrows_4189_);
lean_dec(v___x_4188_);
v___x_4190_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4189_, v_fvarId_4030_);
lean_dec_ref(v_borrows_4189_);
if (v___x_4190_ == 0)
{
lean_object* v_varMap_4191_; lean_object* v___x_4192_; uint8_t v_isDefiniteRef_4193_; uint8_t v_persistent_4194_; lean_object* v___x_4195_; uint8_t v___y_4197_; 
v_varMap_4191_ = lean_ctor_get(v_a_4023_, 3);
v___x_4192_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_4191_, v_fvarId_4030_);
v_isDefiniteRef_4193_ = lean_ctor_get_uint8(v___x_4192_, sizeof(void*)*2 + 1);
v_persistent_4194_ = lean_ctor_get_uint8(v___x_4192_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_4192_);
v___x_4195_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_4193_ == 0)
{
uint8_t v___x_4199_; 
v___x_4199_ = 1;
v___y_4197_ = v___x_4199_;
goto v___jp_4196_;
}
else
{
v___y_4197_ = v___x_4190_;
goto v___jp_4196_;
}
v___jp_4196_:
{
lean_object* v___x_4198_; 
lean_inc(v_fvarId_4030_);
v___x_4198_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_4198_, 0, v_fvarId_4030_);
lean_ctor_set(v___x_4198_, 1, v___x_4195_);
lean_ctor_set(v___x_4198_, 2, v_a_4187_);
lean_ctor_set_uint8(v___x_4198_, sizeof(void*)*3, v___y_4197_);
lean_ctor_set_uint8(v___x_4198_, sizeof(void*)*3 + 1, v_persistent_4194_);
v_k_4071_ = v___x_4198_;
v___y_4072_ = v_a_4023_;
v___y_4073_ = v_a_4024_;
v___y_4074_ = v_a_4025_;
v___y_4075_ = v_a_4026_;
v___y_4076_ = v_a_4027_;
v___y_4077_ = v_a_4028_;
goto v___jp_4070_;
}
}
else
{
v_k_4071_ = v_a_4187_;
v___y_4072_ = v_a_4023_;
v___y_4073_ = v_a_4024_;
v___y_4074_ = v_a_4025_;
v___y_4075_ = v_a_4026_;
v___y_4076_ = v_a_4027_;
v___y_4077_ = v_a_4028_;
goto v___jp_4070_;
}
}
case 7:
{
lean_object* v_a_4200_; lean_object* v_var_4201_; lean_object* v___x_4202_; 
v_a_4200_ = lean_ctor_get(v___x_4106_, 0);
lean_inc(v_a_4200_);
lean_dec_ref(v___x_4106_);
v_var_4201_ = lean_ctor_get(v_value_4031_, 1);
lean_inc(v_var_4201_);
v___x_4202_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_var_4201_, v_a_4200_, v_a_4023_, v_a_4024_);
if (lean_ptr_tag(v_code_4020_) == 0)
{
lean_object* v_a_4203_; lean_object* v_decl_4204_; lean_object* v_k_4205_; size_t v___x_4206_; size_t v___x_4207_; uint8_t v___x_4208_; 
v_a_4203_ = lean_ctor_get(v___x_4202_, 0);
lean_inc(v_a_4203_);
lean_dec_ref(v___x_4202_);
v_decl_4204_ = lean_ctor_get(v_code_4020_, 0);
v_k_4205_ = lean_ctor_get(v_code_4020_, 1);
v___x_4206_ = lean_ptr_addr(v_k_4205_);
v___x_4207_ = lean_ptr_addr(v_a_4203_);
v___x_4208_ = lean_usize_dec_eq(v___x_4206_, v___x_4207_);
if (v___x_4208_ == 0)
{
lean_object* v___x_4210_; uint8_t v_isShared_4211_; uint8_t v_isSharedCheck_4215_; 
v_isSharedCheck_4215_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4215_ == 0)
{
lean_object* v_unused_4216_; lean_object* v_unused_4217_; 
v_unused_4216_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4216_);
v_unused_4217_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4217_);
v___x_4210_ = v_code_4020_;
v_isShared_4211_ = v_isSharedCheck_4215_;
goto v_resetjp_4209_;
}
else
{
lean_dec(v_code_4020_);
v___x_4210_ = lean_box(0);
v_isShared_4211_ = v_isSharedCheck_4215_;
goto v_resetjp_4209_;
}
v_resetjp_4209_:
{
lean_object* v___x_4213_; 
if (v_isShared_4211_ == 0)
{
lean_ctor_set(v___x_4210_, 1, v_a_4203_);
lean_ctor_set(v___x_4210_, 0, v_decl_4021_);
v___x_4213_ = v___x_4210_;
goto v_reusejp_4212_;
}
else
{
lean_object* v_reuseFailAlloc_4214_; 
v_reuseFailAlloc_4214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4214_, 0, v_decl_4021_);
lean_ctor_set(v_reuseFailAlloc_4214_, 1, v_a_4203_);
v___x_4213_ = v_reuseFailAlloc_4214_;
goto v_reusejp_4212_;
}
v_reusejp_4212_:
{
v_k_4033_ = v___x_4213_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
}
}
else
{
size_t v___x_4218_; size_t v___x_4219_; uint8_t v___x_4220_; 
v___x_4218_ = lean_ptr_addr(v_decl_4204_);
v___x_4219_ = lean_ptr_addr(v_decl_4021_);
v___x_4220_ = lean_usize_dec_eq(v___x_4218_, v___x_4219_);
if (v___x_4220_ == 0)
{
lean_object* v___x_4222_; uint8_t v_isShared_4223_; uint8_t v_isSharedCheck_4227_; 
v_isSharedCheck_4227_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4227_ == 0)
{
lean_object* v_unused_4228_; lean_object* v_unused_4229_; 
v_unused_4228_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4228_);
v_unused_4229_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4229_);
v___x_4222_ = v_code_4020_;
v_isShared_4223_ = v_isSharedCheck_4227_;
goto v_resetjp_4221_;
}
else
{
lean_dec(v_code_4020_);
v___x_4222_ = lean_box(0);
v_isShared_4223_ = v_isSharedCheck_4227_;
goto v_resetjp_4221_;
}
v_resetjp_4221_:
{
lean_object* v___x_4225_; 
if (v_isShared_4223_ == 0)
{
lean_ctor_set(v___x_4222_, 1, v_a_4203_);
lean_ctor_set(v___x_4222_, 0, v_decl_4021_);
v___x_4225_ = v___x_4222_;
goto v_reusejp_4224_;
}
else
{
lean_object* v_reuseFailAlloc_4226_; 
v_reuseFailAlloc_4226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4226_, 0, v_decl_4021_);
lean_ctor_set(v_reuseFailAlloc_4226_, 1, v_a_4203_);
v___x_4225_ = v_reuseFailAlloc_4226_;
goto v_reusejp_4224_;
}
v_reusejp_4224_:
{
v_k_4033_ = v___x_4225_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
}
}
else
{
lean_dec(v_a_4203_);
lean_dec_ref(v_decl_4021_);
v_k_4033_ = v_code_4020_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
}
}
else
{
lean_object* v___x_4230_; lean_object* v___x_4231_; 
lean_dec_ref(v___x_4202_);
lean_dec_ref(v_decl_4021_);
lean_dec_ref(v_code_4020_);
v___x_4230_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4231_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4230_);
v_k_4033_ = v___x_4231_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
}
case 8:
{
lean_object* v_a_4232_; lean_object* v_var_4233_; lean_object* v___x_4234_; 
v_a_4232_ = lean_ctor_get(v___x_4106_, 0);
lean_inc(v_a_4232_);
lean_dec_ref(v___x_4106_);
v_var_4233_ = lean_ctor_get(v_value_4031_, 2);
lean_inc(v_var_4233_);
v___x_4234_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_var_4233_, v_a_4232_, v_a_4023_, v_a_4024_);
if (lean_ptr_tag(v_code_4020_) == 0)
{
lean_object* v_a_4235_; lean_object* v_decl_4236_; lean_object* v_k_4237_; size_t v___x_4238_; size_t v___x_4239_; uint8_t v___x_4240_; 
v_a_4235_ = lean_ctor_get(v___x_4234_, 0);
lean_inc(v_a_4235_);
lean_dec_ref(v___x_4234_);
v_decl_4236_ = lean_ctor_get(v_code_4020_, 0);
v_k_4237_ = lean_ctor_get(v_code_4020_, 1);
v___x_4238_ = lean_ptr_addr(v_k_4237_);
v___x_4239_ = lean_ptr_addr(v_a_4235_);
v___x_4240_ = lean_usize_dec_eq(v___x_4238_, v___x_4239_);
if (v___x_4240_ == 0)
{
lean_object* v___x_4242_; uint8_t v_isShared_4243_; uint8_t v_isSharedCheck_4247_; 
v_isSharedCheck_4247_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4247_ == 0)
{
lean_object* v_unused_4248_; lean_object* v_unused_4249_; 
v_unused_4248_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4248_);
v_unused_4249_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4249_);
v___x_4242_ = v_code_4020_;
v_isShared_4243_ = v_isSharedCheck_4247_;
goto v_resetjp_4241_;
}
else
{
lean_dec(v_code_4020_);
v___x_4242_ = lean_box(0);
v_isShared_4243_ = v_isSharedCheck_4247_;
goto v_resetjp_4241_;
}
v_resetjp_4241_:
{
lean_object* v___x_4245_; 
if (v_isShared_4243_ == 0)
{
lean_ctor_set(v___x_4242_, 1, v_a_4235_);
lean_ctor_set(v___x_4242_, 0, v_decl_4021_);
v___x_4245_ = v___x_4242_;
goto v_reusejp_4244_;
}
else
{
lean_object* v_reuseFailAlloc_4246_; 
v_reuseFailAlloc_4246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4246_, 0, v_decl_4021_);
lean_ctor_set(v_reuseFailAlloc_4246_, 1, v_a_4235_);
v___x_4245_ = v_reuseFailAlloc_4246_;
goto v_reusejp_4244_;
}
v_reusejp_4244_:
{
v_k_4033_ = v___x_4245_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
}
}
else
{
size_t v___x_4250_; size_t v___x_4251_; uint8_t v___x_4252_; 
v___x_4250_ = lean_ptr_addr(v_decl_4236_);
v___x_4251_ = lean_ptr_addr(v_decl_4021_);
v___x_4252_ = lean_usize_dec_eq(v___x_4250_, v___x_4251_);
if (v___x_4252_ == 0)
{
lean_object* v___x_4254_; uint8_t v_isShared_4255_; uint8_t v_isSharedCheck_4259_; 
v_isSharedCheck_4259_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4259_ == 0)
{
lean_object* v_unused_4260_; lean_object* v_unused_4261_; 
v_unused_4260_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4260_);
v_unused_4261_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4261_);
v___x_4254_ = v_code_4020_;
v_isShared_4255_ = v_isSharedCheck_4259_;
goto v_resetjp_4253_;
}
else
{
lean_dec(v_code_4020_);
v___x_4254_ = lean_box(0);
v_isShared_4255_ = v_isSharedCheck_4259_;
goto v_resetjp_4253_;
}
v_resetjp_4253_:
{
lean_object* v___x_4257_; 
if (v_isShared_4255_ == 0)
{
lean_ctor_set(v___x_4254_, 1, v_a_4235_);
lean_ctor_set(v___x_4254_, 0, v_decl_4021_);
v___x_4257_ = v___x_4254_;
goto v_reusejp_4256_;
}
else
{
lean_object* v_reuseFailAlloc_4258_; 
v_reuseFailAlloc_4258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4258_, 0, v_decl_4021_);
lean_ctor_set(v_reuseFailAlloc_4258_, 1, v_a_4235_);
v___x_4257_ = v_reuseFailAlloc_4258_;
goto v_reusejp_4256_;
}
v_reusejp_4256_:
{
v_k_4033_ = v___x_4257_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
}
}
else
{
lean_dec(v_a_4235_);
lean_dec_ref(v_decl_4021_);
v_k_4033_ = v_code_4020_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
}
}
else
{
lean_object* v___x_4262_; lean_object* v___x_4263_; 
lean_dec_ref(v___x_4234_);
lean_dec_ref(v_decl_4021_);
lean_dec_ref(v_code_4020_);
v___x_4262_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4263_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4262_);
v_k_4033_ = v___x_4263_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
}
case 9:
{
lean_object* v_a_4264_; lean_object* v_fn_4265_; lean_object* v_args_4266_; lean_object* v___y_4268_; lean_object* v___y_4269_; lean_object* v___y_4270_; lean_object* v___y_4271_; lean_object* v___y_4272_; lean_object* v___y_4273_; lean_object* v___y_4274_; lean_object* v___y_4275_; lean_object* v___x_4278_; 
v_a_4264_ = lean_ctor_get(v___x_4106_, 0);
lean_inc(v_a_4264_);
lean_dec_ref(v___x_4106_);
v_fn_4265_ = lean_ctor_get(v_value_4031_, 0);
v_args_4266_ = lean_ctor_get(v_value_4031_, 1);
lean_inc(v_fn_4265_);
v___x_4278_ = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_4265_, v_a_4028_);
if (lean_ptr_tag(v___x_4278_) == 0)
{
lean_object* v_a_4279_; uint8_t v___x_4280_; lean_object* v___y_4282_; lean_object* v___y_4283_; lean_object* v_value_4284_; lean_object* v___y_4285_; lean_object* v___y_4286_; lean_object* v___y_4287_; lean_object* v___y_4288_; lean_object* v___y_4289_; lean_object* v___y_4290_; lean_object* v___y_4330_; lean_object* v___y_4331_; uint8_t v___y_4332_; lean_object* v___y_4333_; lean_object* v___y_4341_; lean_object* v___y_4342_; uint8_t v___y_4343_; lean_object* v___y_4344_; uint8_t v___y_4345_; lean_object* v___y_4353_; 
v_a_4279_ = lean_ctor_get(v___x_4278_, 0);
lean_inc(v_a_4279_);
lean_dec_ref_known(v___x_4278_, 1);
v___x_4280_ = 1;
if (!lean_is_scalar(v_a_4279_))
{
lean_object* v_val_4380_; 
v_val_4380_ = lean_ctor_get(v_a_4279_, 0);
lean_inc(v_val_4380_);
lean_dec_ref_known(v_a_4279_, 1);
v___y_4353_ = v_val_4380_;
goto v___jp_4352_;
}
else
{
lean_object* v___x_4378_; lean_object* v___x_4379_; 
v___x_4378_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11);
v___x_4379_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1(v___x_4378_);
v___y_4353_ = v___x_4379_;
goto v___jp_4352_;
}
v___jp_4281_:
{
lean_object* v___x_4291_; 
v___x_4291_ = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_4280_, v_decl_4021_, v_value_4284_, v___y_4288_);
if (lean_ptr_tag(v___x_4291_) == 0)
{
if (lean_ptr_tag(v_code_4020_) == 0)
{
lean_object* v_a_4292_; lean_object* v_decl_4293_; lean_object* v_k_4294_; size_t v___x_4295_; size_t v___x_4296_; uint8_t v___x_4297_; 
v_a_4292_ = lean_ctor_get(v___x_4291_, 0);
lean_inc(v_a_4292_);
lean_dec_ref_known(v___x_4291_, 1);
v_decl_4293_ = lean_ctor_get(v_code_4020_, 0);
v_k_4294_ = lean_ctor_get(v_code_4020_, 1);
v___x_4295_ = lean_ptr_addr(v_k_4294_);
v___x_4296_ = lean_ptr_addr(v___y_4282_);
v___x_4297_ = lean_usize_dec_eq(v___x_4295_, v___x_4296_);
if (v___x_4297_ == 0)
{
lean_object* v___x_4299_; uint8_t v_isShared_4300_; uint8_t v_isSharedCheck_4304_; 
v_isSharedCheck_4304_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4304_ == 0)
{
lean_object* v_unused_4305_; lean_object* v_unused_4306_; 
v_unused_4305_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4305_);
v_unused_4306_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4306_);
v___x_4299_ = v_code_4020_;
v_isShared_4300_ = v_isSharedCheck_4304_;
goto v_resetjp_4298_;
}
else
{
lean_dec(v_code_4020_);
v___x_4299_ = lean_box(0);
v_isShared_4300_ = v_isSharedCheck_4304_;
goto v_resetjp_4298_;
}
v_resetjp_4298_:
{
lean_object* v___x_4302_; 
if (v_isShared_4300_ == 0)
{
lean_ctor_set(v___x_4299_, 1, v___y_4282_);
lean_ctor_set(v___x_4299_, 0, v_a_4292_);
v___x_4302_ = v___x_4299_;
goto v_reusejp_4301_;
}
else
{
lean_object* v_reuseFailAlloc_4303_; 
v_reuseFailAlloc_4303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4303_, 0, v_a_4292_);
lean_ctor_set(v_reuseFailAlloc_4303_, 1, v___y_4282_);
v___x_4302_ = v_reuseFailAlloc_4303_;
goto v_reusejp_4301_;
}
v_reusejp_4301_:
{
v___y_4268_ = v___y_4285_;
v___y_4269_ = v___y_4288_;
v___y_4270_ = v___y_4286_;
v___y_4271_ = v___y_4290_;
v___y_4272_ = v___y_4283_;
v___y_4273_ = v___y_4289_;
v___y_4274_ = v___y_4287_;
v___y_4275_ = v___x_4302_;
goto v___jp_4267_;
}
}
}
else
{
size_t v___x_4307_; size_t v___x_4308_; uint8_t v___x_4309_; 
v___x_4307_ = lean_ptr_addr(v_decl_4293_);
v___x_4308_ = lean_ptr_addr(v_a_4292_);
v___x_4309_ = lean_usize_dec_eq(v___x_4307_, v___x_4308_);
if (v___x_4309_ == 0)
{
lean_object* v___x_4311_; uint8_t v_isShared_4312_; uint8_t v_isSharedCheck_4316_; 
v_isSharedCheck_4316_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4316_ == 0)
{
lean_object* v_unused_4317_; lean_object* v_unused_4318_; 
v_unused_4317_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4317_);
v_unused_4318_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4318_);
v___x_4311_ = v_code_4020_;
v_isShared_4312_ = v_isSharedCheck_4316_;
goto v_resetjp_4310_;
}
else
{
lean_dec(v_code_4020_);
v___x_4311_ = lean_box(0);
v_isShared_4312_ = v_isSharedCheck_4316_;
goto v_resetjp_4310_;
}
v_resetjp_4310_:
{
lean_object* v___x_4314_; 
if (v_isShared_4312_ == 0)
{
lean_ctor_set(v___x_4311_, 1, v___y_4282_);
lean_ctor_set(v___x_4311_, 0, v_a_4292_);
v___x_4314_ = v___x_4311_;
goto v_reusejp_4313_;
}
else
{
lean_object* v_reuseFailAlloc_4315_; 
v_reuseFailAlloc_4315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4315_, 0, v_a_4292_);
lean_ctor_set(v_reuseFailAlloc_4315_, 1, v___y_4282_);
v___x_4314_ = v_reuseFailAlloc_4315_;
goto v_reusejp_4313_;
}
v_reusejp_4313_:
{
v___y_4268_ = v___y_4285_;
v___y_4269_ = v___y_4288_;
v___y_4270_ = v___y_4286_;
v___y_4271_ = v___y_4290_;
v___y_4272_ = v___y_4283_;
v___y_4273_ = v___y_4289_;
v___y_4274_ = v___y_4287_;
v___y_4275_ = v___x_4314_;
goto v___jp_4267_;
}
}
}
else
{
lean_dec(v_a_4292_);
lean_dec_ref(v___y_4282_);
v___y_4268_ = v___y_4285_;
v___y_4269_ = v___y_4288_;
v___y_4270_ = v___y_4286_;
v___y_4271_ = v___y_4290_;
v___y_4272_ = v___y_4283_;
v___y_4273_ = v___y_4289_;
v___y_4274_ = v___y_4287_;
v___y_4275_ = v_code_4020_;
goto v___jp_4267_;
}
}
}
else
{
lean_object* v___x_4319_; lean_object* v___x_4320_; 
lean_dec_ref_known(v___x_4291_, 1);
lean_dec_ref(v___y_4282_);
lean_dec_ref(v_code_4020_);
v___x_4319_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4320_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4319_);
v___y_4268_ = v___y_4285_;
v___y_4269_ = v___y_4288_;
v___y_4270_ = v___y_4286_;
v___y_4271_ = v___y_4290_;
v___y_4272_ = v___y_4283_;
v___y_4273_ = v___y_4289_;
v___y_4274_ = v___y_4287_;
v___y_4275_ = v___x_4320_;
goto v___jp_4267_;
}
}
else
{
lean_object* v_a_4321_; lean_object* v___x_4323_; uint8_t v_isShared_4324_; uint8_t v_isSharedCheck_4328_; 
lean_dec_ref(v___y_4283_);
lean_dec_ref(v___y_4282_);
lean_dec_ref_known(v_value_4031_, 2);
lean_dec(v_fvarId_4030_);
lean_dec_ref(v_code_4020_);
v_a_4321_ = lean_ctor_get(v___x_4291_, 0);
v_isSharedCheck_4328_ = !lean_is_exclusive(v___x_4291_);
if (v_isSharedCheck_4328_ == 0)
{
v___x_4323_ = v___x_4291_;
v_isShared_4324_ = v_isSharedCheck_4328_;
goto v_resetjp_4322_;
}
else
{
lean_inc(v_a_4321_);
lean_dec(v___x_4291_);
v___x_4323_ = lean_box(0);
v_isShared_4324_ = v_isSharedCheck_4328_;
goto v_resetjp_4322_;
}
v_resetjp_4322_:
{
lean_object* v___x_4326_; 
if (v_isShared_4324_ == 0)
{
v___x_4326_ = v___x_4323_;
goto v_reusejp_4325_;
}
else
{
lean_object* v_reuseFailAlloc_4327_; 
v_reuseFailAlloc_4327_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4327_, 0, v_a_4321_);
v___x_4326_ = v_reuseFailAlloc_4327_;
goto v_reusejp_4325_;
}
v_reusejp_4325_:
{
return v___x_4326_;
}
}
}
}
v___jp_4329_:
{
lean_object* v___x_4334_; lean_object* v___x_4335_; uint8_t v___x_4336_; 
v___x_4334_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__3));
lean_inc_ref(v___y_4333_);
v___x_4335_ = l_Lean_Name_mkStr2(v___y_4333_, v___x_4334_);
v___x_4336_ = lean_name_eq(v_fn_4265_, v___x_4335_);
lean_dec(v___x_4335_);
if (v___x_4336_ == 0)
{
lean_inc_ref(v_value_4031_);
v___y_4282_ = v___y_4330_;
v___y_4283_ = v___y_4331_;
v_value_4284_ = v_value_4031_;
v___y_4285_ = v_a_4023_;
v___y_4286_ = v_a_4024_;
v___y_4287_ = v_a_4025_;
v___y_4288_ = v_a_4026_;
v___y_4289_ = v_a_4027_;
v___y_4290_ = v_a_4028_;
goto v___jp_4281_;
}
else
{
if (v___y_4332_ == 0)
{
lean_inc_ref(v_value_4031_);
v___y_4282_ = v___y_4330_;
v___y_4283_ = v___y_4331_;
v_value_4284_ = v_value_4031_;
v___y_4285_ = v_a_4023_;
v___y_4286_ = v_a_4024_;
v___y_4287_ = v_a_4025_;
v___y_4288_ = v_a_4026_;
v___y_4289_ = v_a_4027_;
v___y_4290_ = v_a_4028_;
goto v___jp_4281_;
}
else
{
lean_object* v___x_4337_; lean_object* v___x_4338_; lean_object* v___x_4339_; 
v___x_4337_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__3));
lean_inc_ref(v___y_4333_);
v___x_4338_ = l_Lean_Name_mkStr2(v___y_4333_, v___x_4337_);
lean_inc_ref(v_args_4266_);
v___x_4339_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_4339_, 0, v___x_4338_);
lean_ctor_set(v___x_4339_, 1, v_args_4266_);
v___y_4282_ = v___y_4330_;
v___y_4283_ = v___y_4331_;
v_value_4284_ = v___x_4339_;
v___y_4285_ = v_a_4023_;
v___y_4286_ = v_a_4024_;
v___y_4287_ = v_a_4025_;
v___y_4288_ = v_a_4026_;
v___y_4289_ = v_a_4027_;
v___y_4290_ = v_a_4028_;
goto v___jp_4281_;
}
}
}
v___jp_4340_:
{
lean_object* v___x_4346_; lean_object* v___x_4347_; uint8_t v___x_4348_; 
v___x_4346_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__2));
lean_inc_ref(v___y_4344_);
v___x_4347_ = l_Lean_Name_mkStr2(v___y_4344_, v___x_4346_);
v___x_4348_ = lean_name_eq(v_fn_4265_, v___x_4347_);
lean_dec(v___x_4347_);
if (v___x_4348_ == 0)
{
v___y_4330_ = v___y_4341_;
v___y_4331_ = v___y_4342_;
v___y_4332_ = v___y_4343_;
v___y_4333_ = v___y_4344_;
goto v___jp_4329_;
}
else
{
if (v___y_4345_ == 0)
{
v___y_4330_ = v___y_4341_;
v___y_4331_ = v___y_4342_;
v___y_4332_ = v___y_4343_;
v___y_4333_ = v___y_4344_;
goto v___jp_4329_;
}
else
{
lean_object* v___x_4349_; lean_object* v___x_4350_; lean_object* v___x_4351_; 
v___x_4349_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__4));
lean_inc_ref(v___y_4344_);
v___x_4350_ = l_Lean_Name_mkStr2(v___y_4344_, v___x_4349_);
lean_inc_ref(v_args_4266_);
v___x_4351_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_4351_, 0, v___x_4350_);
lean_ctor_set(v___x_4351_, 1, v_args_4266_);
v___y_4282_ = v___y_4341_;
v___y_4283_ = v___y_4342_;
v_value_4284_ = v___x_4351_;
v___y_4285_ = v_a_4023_;
v___y_4286_ = v_a_4024_;
v___y_4287_ = v_a_4025_;
v___y_4288_ = v_a_4026_;
v___y_4289_ = v_a_4027_;
v___y_4290_ = v_a_4028_;
goto v___jp_4281_;
}
}
}
v___jp_4352_:
{
lean_object* v_params_4354_; lean_object* v___x_4355_; 
v_params_4354_ = lean_ctor_get(v___y_4353_, 3);
lean_inc_ref_n(v_params_4354_, 2);
lean_dec_ref(v___y_4353_);
v___x_4355_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(v_args_4266_, v_params_4354_, v_a_4264_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_);
if (lean_ptr_tag(v___x_4355_) == 0)
{
lean_object* v_a_4356_; lean_object* v___x_4357_; lean_object* v_borrows_4358_; uint8_t v___x_4359_; lean_object* v___x_4360_; lean_object* v_borrows_4361_; uint8_t v___x_4362_; lean_object* v___x_4363_; lean_object* v_borrows_4364_; lean_object* v___x_4366_; uint8_t v_isShared_4367_; uint8_t v_isSharedCheck_4376_; 
v_a_4356_ = lean_ctor_get(v___x_4355_, 0);
lean_inc(v_a_4356_);
lean_dec_ref_known(v___x_4355_, 1);
v___x_4357_ = lean_st_ref_get(v_a_4024_);
v_borrows_4358_ = lean_ctor_get(v___x_4357_, 1);
lean_inc_ref(v_borrows_4358_);
lean_dec(v___x_4357_);
v___x_4359_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4358_, v_fvarId_4030_);
lean_dec_ref(v_borrows_4358_);
v___x_4360_ = lean_st_ref_get(v_a_4024_);
v_borrows_4361_ = lean_ctor_get(v___x_4360_, 1);
lean_inc_ref(v_borrows_4361_);
lean_dec(v___x_4360_);
v___x_4362_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4361_, v_fvarId_4030_);
lean_dec_ref(v_borrows_4361_);
v___x_4363_ = lean_st_ref_get(v_a_4024_);
v_borrows_4364_ = lean_ctor_get(v___x_4363_, 1);
v_isSharedCheck_4376_ = !lean_is_exclusive(v___x_4363_);
if (v_isSharedCheck_4376_ == 0)
{
lean_object* v_unused_4377_; 
v_unused_4377_ = lean_ctor_get(v___x_4363_, 0);
lean_dec(v_unused_4377_);
v___x_4366_ = v___x_4363_;
v_isShared_4367_ = v_isSharedCheck_4376_;
goto v_resetjp_4365_;
}
else
{
lean_inc(v_borrows_4364_);
lean_dec(v___x_4363_);
v___x_4366_ = lean_box(0);
v_isShared_4367_ = v_isSharedCheck_4376_;
goto v_resetjp_4365_;
}
v_resetjp_4365_:
{
uint8_t v___x_4368_; lean_object* v___x_4369_; lean_object* v___x_4370_; uint8_t v___x_4371_; 
v___x_4368_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4364_, v_fvarId_4030_);
lean_dec_ref(v_borrows_4364_);
v___x_4369_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__0));
v___x_4370_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__5));
v___x_4371_ = lean_name_eq(v_fn_4265_, v___x_4370_);
if (v___x_4371_ == 0)
{
lean_del_object(v___x_4366_);
v___y_4341_ = v_a_4356_;
v___y_4342_ = v_params_4354_;
v___y_4343_ = v___x_4368_;
v___y_4344_ = v___x_4369_;
v___y_4345_ = v___x_4362_;
goto v___jp_4340_;
}
else
{
if (v___x_4359_ == 0)
{
lean_del_object(v___x_4366_);
v___y_4341_ = v_a_4356_;
v___y_4342_ = v_params_4354_;
v___y_4343_ = v___x_4368_;
v___y_4344_ = v___x_4369_;
v___y_4345_ = v___x_4362_;
goto v___jp_4340_;
}
else
{
lean_object* v___x_4372_; lean_object* v___x_4374_; 
v___x_4372_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__7));
lean_inc_ref(v_args_4266_);
if (v_isShared_4367_ == 0)
{
lean_ctor_set_tag(v___x_4366_, 9);
lean_ctor_set(v___x_4366_, 1, v_args_4266_);
lean_ctor_set(v___x_4366_, 0, v___x_4372_);
v___x_4374_ = v___x_4366_;
goto v_reusejp_4373_;
}
else
{
lean_object* v_reuseFailAlloc_4375_; 
v_reuseFailAlloc_4375_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4375_, 0, v___x_4372_);
lean_ctor_set(v_reuseFailAlloc_4375_, 1, v_args_4266_);
v___x_4374_ = v_reuseFailAlloc_4375_;
goto v_reusejp_4373_;
}
v_reusejp_4373_:
{
v___y_4282_ = v_a_4356_;
v___y_4283_ = v_params_4354_;
v_value_4284_ = v___x_4374_;
v___y_4285_ = v_a_4023_;
v___y_4286_ = v_a_4024_;
v___y_4287_ = v_a_4025_;
v___y_4288_ = v_a_4026_;
v___y_4289_ = v_a_4027_;
v___y_4290_ = v_a_4028_;
goto v___jp_4281_;
}
}
}
}
}
else
{
lean_dec_ref(v_params_4354_);
lean_dec_ref_known(v_value_4031_, 2);
lean_dec(v_fvarId_4030_);
lean_dec_ref(v_decl_4021_);
lean_dec_ref(v_code_4020_);
return v___x_4355_;
}
}
}
else
{
lean_object* v_a_4381_; lean_object* v___x_4383_; uint8_t v_isShared_4384_; uint8_t v_isSharedCheck_4388_; 
lean_dec_ref_known(v_value_4031_, 2);
lean_dec(v_a_4264_);
lean_dec(v_fvarId_4030_);
lean_dec_ref(v_decl_4021_);
lean_dec_ref(v_code_4020_);
v_a_4381_ = lean_ctor_get(v___x_4278_, 0);
v_isSharedCheck_4388_ = !lean_is_exclusive(v___x_4278_);
if (v_isSharedCheck_4388_ == 0)
{
v___x_4383_ = v___x_4278_;
v_isShared_4384_ = v_isSharedCheck_4388_;
goto v_resetjp_4382_;
}
else
{
lean_inc(v_a_4381_);
lean_dec(v___x_4278_);
v___x_4383_ = lean_box(0);
v_isShared_4384_ = v_isSharedCheck_4388_;
goto v_resetjp_4382_;
}
v_resetjp_4382_:
{
lean_object* v___x_4386_; 
if (v_isShared_4384_ == 0)
{
v___x_4386_ = v___x_4383_;
goto v_reusejp_4385_;
}
else
{
lean_object* v_reuseFailAlloc_4387_; 
v_reuseFailAlloc_4387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4387_, 0, v_a_4381_);
v___x_4386_ = v_reuseFailAlloc_4387_;
goto v_reusejp_4385_;
}
v_reusejp_4385_:
{
return v___x_4386_;
}
}
}
v___jp_4267_:
{
lean_object* v___x_4276_; 
v___x_4276_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_4266_, v___y_4272_, v___y_4275_, v___y_4268_, v___y_4270_, v___y_4274_, v___y_4269_, v___y_4273_, v___y_4271_);
if (lean_ptr_tag(v___x_4276_) == 0)
{
lean_object* v_a_4277_; 
v_a_4277_ = lean_ctor_get(v___x_4276_, 0);
lean_inc(v_a_4277_);
lean_dec_ref_known(v___x_4276_, 1);
v_k_4033_ = v_a_4277_;
v___y_4034_ = v___y_4268_;
v___y_4035_ = v___y_4270_;
v___y_4036_ = v___y_4274_;
v___y_4037_ = v___y_4269_;
v___y_4038_ = v___y_4273_;
v___y_4039_ = v___y_4271_;
goto v___jp_4032_;
}
else
{
lean_dec_ref_known(v_value_4031_, 2);
lean_dec(v_fvarId_4030_);
return v___x_4276_;
}
}
}
case 10:
{
lean_object* v_a_4389_; lean_object* v_args_4390_; lean_object* v___y_4392_; 
v_a_4389_ = lean_ctor_get(v___x_4106_, 0);
lean_inc(v_a_4389_);
lean_dec_ref(v___x_4106_);
v_args_4390_ = lean_ctor_get(v_value_4031_, 1);
if (lean_ptr_tag(v_code_4020_) == 0)
{
lean_object* v_decl_4395_; lean_object* v_k_4396_; size_t v___x_4397_; size_t v___x_4398_; uint8_t v___x_4399_; 
v_decl_4395_ = lean_ctor_get(v_code_4020_, 0);
v_k_4396_ = lean_ctor_get(v_code_4020_, 1);
v___x_4397_ = lean_ptr_addr(v_k_4396_);
v___x_4398_ = lean_ptr_addr(v_a_4389_);
v___x_4399_ = lean_usize_dec_eq(v___x_4397_, v___x_4398_);
if (v___x_4399_ == 0)
{
lean_object* v___x_4401_; uint8_t v_isShared_4402_; uint8_t v_isSharedCheck_4406_; 
v_isSharedCheck_4406_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4406_ == 0)
{
lean_object* v_unused_4407_; lean_object* v_unused_4408_; 
v_unused_4407_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4407_);
v_unused_4408_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4408_);
v___x_4401_ = v_code_4020_;
v_isShared_4402_ = v_isSharedCheck_4406_;
goto v_resetjp_4400_;
}
else
{
lean_dec(v_code_4020_);
v___x_4401_ = lean_box(0);
v_isShared_4402_ = v_isSharedCheck_4406_;
goto v_resetjp_4400_;
}
v_resetjp_4400_:
{
lean_object* v___x_4404_; 
if (v_isShared_4402_ == 0)
{
lean_ctor_set(v___x_4401_, 1, v_a_4389_);
lean_ctor_set(v___x_4401_, 0, v_decl_4021_);
v___x_4404_ = v___x_4401_;
goto v_reusejp_4403_;
}
else
{
lean_object* v_reuseFailAlloc_4405_; 
v_reuseFailAlloc_4405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4405_, 0, v_decl_4021_);
lean_ctor_set(v_reuseFailAlloc_4405_, 1, v_a_4389_);
v___x_4404_ = v_reuseFailAlloc_4405_;
goto v_reusejp_4403_;
}
v_reusejp_4403_:
{
v___y_4392_ = v___x_4404_;
goto v___jp_4391_;
}
}
}
else
{
size_t v___x_4409_; size_t v___x_4410_; uint8_t v___x_4411_; 
v___x_4409_ = lean_ptr_addr(v_decl_4395_);
v___x_4410_ = lean_ptr_addr(v_decl_4021_);
v___x_4411_ = lean_usize_dec_eq(v___x_4409_, v___x_4410_);
if (v___x_4411_ == 0)
{
lean_object* v___x_4413_; uint8_t v_isShared_4414_; uint8_t v_isSharedCheck_4418_; 
v_isSharedCheck_4418_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4418_ == 0)
{
lean_object* v_unused_4419_; lean_object* v_unused_4420_; 
v_unused_4419_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4419_);
v_unused_4420_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4420_);
v___x_4413_ = v_code_4020_;
v_isShared_4414_ = v_isSharedCheck_4418_;
goto v_resetjp_4412_;
}
else
{
lean_dec(v_code_4020_);
v___x_4413_ = lean_box(0);
v_isShared_4414_ = v_isSharedCheck_4418_;
goto v_resetjp_4412_;
}
v_resetjp_4412_:
{
lean_object* v___x_4416_; 
if (v_isShared_4414_ == 0)
{
lean_ctor_set(v___x_4413_, 1, v_a_4389_);
lean_ctor_set(v___x_4413_, 0, v_decl_4021_);
v___x_4416_ = v___x_4413_;
goto v_reusejp_4415_;
}
else
{
lean_object* v_reuseFailAlloc_4417_; 
v_reuseFailAlloc_4417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4417_, 0, v_decl_4021_);
lean_ctor_set(v_reuseFailAlloc_4417_, 1, v_a_4389_);
v___x_4416_ = v_reuseFailAlloc_4417_;
goto v_reusejp_4415_;
}
v_reusejp_4415_:
{
v___y_4392_ = v___x_4416_;
goto v___jp_4391_;
}
}
}
else
{
lean_dec(v_a_4389_);
lean_dec_ref(v_decl_4021_);
v___y_4392_ = v_code_4020_;
goto v___jp_4391_;
}
}
}
else
{
lean_object* v___x_4421_; lean_object* v___x_4422_; 
lean_dec(v_a_4389_);
lean_dec_ref(v_decl_4021_);
lean_dec_ref(v_code_4020_);
v___x_4421_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4422_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4421_);
v___y_4392_ = v___x_4422_;
goto v___jp_4391_;
}
v___jp_4391_:
{
lean_object* v___x_4393_; 
v___x_4393_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_4390_, v___y_4392_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_);
if (lean_ptr_tag(v___x_4393_) == 0)
{
lean_object* v_a_4394_; 
v_a_4394_ = lean_ctor_get(v___x_4393_, 0);
lean_inc(v_a_4394_);
lean_dec_ref_known(v___x_4393_, 1);
v_k_4033_ = v_a_4394_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
else
{
lean_dec_ref_known(v_value_4031_, 2);
lean_dec(v_fvarId_4030_);
return v___x_4393_;
}
}
}
case 12:
{
lean_object* v_a_4423_; lean_object* v_args_4424_; lean_object* v___y_4426_; 
v_a_4423_ = lean_ctor_get(v___x_4106_, 0);
lean_inc(v_a_4423_);
lean_dec_ref(v___x_4106_);
v_args_4424_ = lean_ctor_get(v_value_4031_, 2);
if (lean_ptr_tag(v_code_4020_) == 0)
{
lean_object* v_decl_4429_; lean_object* v_k_4430_; size_t v___x_4431_; size_t v___x_4432_; uint8_t v___x_4433_; 
v_decl_4429_ = lean_ctor_get(v_code_4020_, 0);
v_k_4430_ = lean_ctor_get(v_code_4020_, 1);
v___x_4431_ = lean_ptr_addr(v_k_4430_);
v___x_4432_ = lean_ptr_addr(v_a_4423_);
v___x_4433_ = lean_usize_dec_eq(v___x_4431_, v___x_4432_);
if (v___x_4433_ == 0)
{
lean_object* v___x_4435_; uint8_t v_isShared_4436_; uint8_t v_isSharedCheck_4440_; 
v_isSharedCheck_4440_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4440_ == 0)
{
lean_object* v_unused_4441_; lean_object* v_unused_4442_; 
v_unused_4441_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4441_);
v_unused_4442_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4442_);
v___x_4435_ = v_code_4020_;
v_isShared_4436_ = v_isSharedCheck_4440_;
goto v_resetjp_4434_;
}
else
{
lean_dec(v_code_4020_);
v___x_4435_ = lean_box(0);
v_isShared_4436_ = v_isSharedCheck_4440_;
goto v_resetjp_4434_;
}
v_resetjp_4434_:
{
lean_object* v___x_4438_; 
if (v_isShared_4436_ == 0)
{
lean_ctor_set(v___x_4435_, 1, v_a_4423_);
lean_ctor_set(v___x_4435_, 0, v_decl_4021_);
v___x_4438_ = v___x_4435_;
goto v_reusejp_4437_;
}
else
{
lean_object* v_reuseFailAlloc_4439_; 
v_reuseFailAlloc_4439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4439_, 0, v_decl_4021_);
lean_ctor_set(v_reuseFailAlloc_4439_, 1, v_a_4423_);
v___x_4438_ = v_reuseFailAlloc_4439_;
goto v_reusejp_4437_;
}
v_reusejp_4437_:
{
v___y_4426_ = v___x_4438_;
goto v___jp_4425_;
}
}
}
else
{
size_t v___x_4443_; size_t v___x_4444_; uint8_t v___x_4445_; 
v___x_4443_ = lean_ptr_addr(v_decl_4429_);
v___x_4444_ = lean_ptr_addr(v_decl_4021_);
v___x_4445_ = lean_usize_dec_eq(v___x_4443_, v___x_4444_);
if (v___x_4445_ == 0)
{
lean_object* v___x_4447_; uint8_t v_isShared_4448_; uint8_t v_isSharedCheck_4452_; 
v_isSharedCheck_4452_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4452_ == 0)
{
lean_object* v_unused_4453_; lean_object* v_unused_4454_; 
v_unused_4453_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4453_);
v_unused_4454_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4454_);
v___x_4447_ = v_code_4020_;
v_isShared_4448_ = v_isSharedCheck_4452_;
goto v_resetjp_4446_;
}
else
{
lean_dec(v_code_4020_);
v___x_4447_ = lean_box(0);
v_isShared_4448_ = v_isSharedCheck_4452_;
goto v_resetjp_4446_;
}
v_resetjp_4446_:
{
lean_object* v___x_4450_; 
if (v_isShared_4448_ == 0)
{
lean_ctor_set(v___x_4447_, 1, v_a_4423_);
lean_ctor_set(v___x_4447_, 0, v_decl_4021_);
v___x_4450_ = v___x_4447_;
goto v_reusejp_4449_;
}
else
{
lean_object* v_reuseFailAlloc_4451_; 
v_reuseFailAlloc_4451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4451_, 0, v_decl_4021_);
lean_ctor_set(v_reuseFailAlloc_4451_, 1, v_a_4423_);
v___x_4450_ = v_reuseFailAlloc_4451_;
goto v_reusejp_4449_;
}
v_reusejp_4449_:
{
v___y_4426_ = v___x_4450_;
goto v___jp_4425_;
}
}
}
else
{
lean_dec(v_a_4423_);
lean_dec_ref(v_decl_4021_);
v___y_4426_ = v_code_4020_;
goto v___jp_4425_;
}
}
}
else
{
lean_object* v___x_4455_; lean_object* v___x_4456_; 
lean_dec(v_a_4423_);
lean_dec_ref(v_decl_4021_);
lean_dec_ref(v_code_4020_);
v___x_4455_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4456_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4455_);
v___y_4426_ = v___x_4456_;
goto v___jp_4425_;
}
v___jp_4425_:
{
lean_object* v___x_4427_; 
v___x_4427_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_4424_, v___y_4426_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_);
if (lean_ptr_tag(v___x_4427_) == 0)
{
lean_object* v_a_4428_; 
v_a_4428_ = lean_ctor_get(v___x_4427_, 0);
lean_inc(v_a_4428_);
lean_dec_ref_known(v___x_4427_, 1);
v_k_4033_ = v_a_4428_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
else
{
lean_dec_ref_known(v_value_4031_, 3);
lean_dec(v_fvarId_4030_);
return v___x_4427_;
}
}
}
case 14:
{
lean_object* v_a_4457_; lean_object* v_fvarId_4458_; lean_object* v___x_4459_; 
v_a_4457_ = lean_ctor_get(v___x_4106_, 0);
lean_inc(v_a_4457_);
lean_dec_ref(v___x_4106_);
v_fvarId_4458_ = lean_ctor_get(v_value_4031_, 0);
lean_inc(v_fvarId_4458_);
v___x_4459_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_4458_, v_a_4457_, v_a_4023_, v_a_4024_);
if (lean_ptr_tag(v_code_4020_) == 0)
{
lean_object* v_a_4460_; lean_object* v_decl_4461_; lean_object* v_k_4462_; size_t v___x_4463_; size_t v___x_4464_; uint8_t v___x_4465_; 
v_a_4460_ = lean_ctor_get(v___x_4459_, 0);
lean_inc(v_a_4460_);
lean_dec_ref(v___x_4459_);
v_decl_4461_ = lean_ctor_get(v_code_4020_, 0);
v_k_4462_ = lean_ctor_get(v_code_4020_, 1);
v___x_4463_ = lean_ptr_addr(v_k_4462_);
v___x_4464_ = lean_ptr_addr(v_a_4460_);
v___x_4465_ = lean_usize_dec_eq(v___x_4463_, v___x_4464_);
if (v___x_4465_ == 0)
{
lean_object* v___x_4467_; uint8_t v_isShared_4468_; uint8_t v_isSharedCheck_4472_; 
v_isSharedCheck_4472_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4472_ == 0)
{
lean_object* v_unused_4473_; lean_object* v_unused_4474_; 
v_unused_4473_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4473_);
v_unused_4474_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4474_);
v___x_4467_ = v_code_4020_;
v_isShared_4468_ = v_isSharedCheck_4472_;
goto v_resetjp_4466_;
}
else
{
lean_dec(v_code_4020_);
v___x_4467_ = lean_box(0);
v_isShared_4468_ = v_isSharedCheck_4472_;
goto v_resetjp_4466_;
}
v_resetjp_4466_:
{
lean_object* v___x_4470_; 
if (v_isShared_4468_ == 0)
{
lean_ctor_set(v___x_4467_, 1, v_a_4460_);
lean_ctor_set(v___x_4467_, 0, v_decl_4021_);
v___x_4470_ = v___x_4467_;
goto v_reusejp_4469_;
}
else
{
lean_object* v_reuseFailAlloc_4471_; 
v_reuseFailAlloc_4471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4471_, 0, v_decl_4021_);
lean_ctor_set(v_reuseFailAlloc_4471_, 1, v_a_4460_);
v___x_4470_ = v_reuseFailAlloc_4471_;
goto v_reusejp_4469_;
}
v_reusejp_4469_:
{
v_k_4033_ = v___x_4470_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
}
}
else
{
size_t v___x_4475_; size_t v___x_4476_; uint8_t v___x_4477_; 
v___x_4475_ = lean_ptr_addr(v_decl_4461_);
v___x_4476_ = lean_ptr_addr(v_decl_4021_);
v___x_4477_ = lean_usize_dec_eq(v___x_4475_, v___x_4476_);
if (v___x_4477_ == 0)
{
lean_object* v___x_4479_; uint8_t v_isShared_4480_; uint8_t v_isSharedCheck_4484_; 
v_isSharedCheck_4484_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4484_ == 0)
{
lean_object* v_unused_4485_; lean_object* v_unused_4486_; 
v_unused_4485_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4485_);
v_unused_4486_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4486_);
v___x_4479_ = v_code_4020_;
v_isShared_4480_ = v_isSharedCheck_4484_;
goto v_resetjp_4478_;
}
else
{
lean_dec(v_code_4020_);
v___x_4479_ = lean_box(0);
v_isShared_4480_ = v_isSharedCheck_4484_;
goto v_resetjp_4478_;
}
v_resetjp_4478_:
{
lean_object* v___x_4482_; 
if (v_isShared_4480_ == 0)
{
lean_ctor_set(v___x_4479_, 1, v_a_4460_);
lean_ctor_set(v___x_4479_, 0, v_decl_4021_);
v___x_4482_ = v___x_4479_;
goto v_reusejp_4481_;
}
else
{
lean_object* v_reuseFailAlloc_4483_; 
v_reuseFailAlloc_4483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4483_, 0, v_decl_4021_);
lean_ctor_set(v_reuseFailAlloc_4483_, 1, v_a_4460_);
v___x_4482_ = v_reuseFailAlloc_4483_;
goto v_reusejp_4481_;
}
v_reusejp_4481_:
{
v_k_4033_ = v___x_4482_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
}
}
else
{
lean_dec(v_a_4460_);
lean_dec_ref(v_decl_4021_);
v_k_4033_ = v_code_4020_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
}
}
else
{
lean_object* v___x_4487_; lean_object* v___x_4488_; 
lean_dec_ref(v___x_4459_);
lean_dec_ref(v_decl_4021_);
lean_dec_ref(v_code_4020_);
v___x_4487_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4488_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4487_);
v_k_4033_ = v___x_4488_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
}
case 15:
{
lean_object* v___x_4489_; lean_object* v___x_4490_; 
lean_dec_ref(v___x_4106_);
lean_dec_ref(v_decl_4021_);
lean_dec_ref(v_code_4020_);
v___x_4489_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13);
v___x_4490_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(v___x_4489_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_);
if (lean_ptr_tag(v___x_4490_) == 0)
{
lean_object* v_a_4491_; 
v_a_4491_ = lean_ctor_get(v___x_4490_, 0);
lean_inc(v_a_4491_);
lean_dec_ref_known(v___x_4490_, 1);
v_k_4033_ = v_a_4491_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
else
{
lean_dec_ref_known(v_value_4031_, 1);
lean_dec(v_fvarId_4030_);
return v___x_4490_;
}
}
default: 
{
if (lean_ptr_tag(v_code_4020_) == 0)
{
lean_object* v_a_4492_; lean_object* v_decl_4493_; lean_object* v_k_4494_; size_t v___x_4495_; size_t v___x_4496_; uint8_t v___x_4497_; 
v_a_4492_ = lean_ctor_get(v___x_4106_, 0);
lean_inc(v_a_4492_);
lean_dec_ref(v___x_4106_);
v_decl_4493_ = lean_ctor_get(v_code_4020_, 0);
v_k_4494_ = lean_ctor_get(v_code_4020_, 1);
v___x_4495_ = lean_ptr_addr(v_k_4494_);
v___x_4496_ = lean_ptr_addr(v_a_4492_);
v___x_4497_ = lean_usize_dec_eq(v___x_4495_, v___x_4496_);
if (v___x_4497_ == 0)
{
lean_object* v___x_4499_; uint8_t v_isShared_4500_; uint8_t v_isSharedCheck_4504_; 
v_isSharedCheck_4504_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4504_ == 0)
{
lean_object* v_unused_4505_; lean_object* v_unused_4506_; 
v_unused_4505_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4505_);
v_unused_4506_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4506_);
v___x_4499_ = v_code_4020_;
v_isShared_4500_ = v_isSharedCheck_4504_;
goto v_resetjp_4498_;
}
else
{
lean_dec(v_code_4020_);
v___x_4499_ = lean_box(0);
v_isShared_4500_ = v_isSharedCheck_4504_;
goto v_resetjp_4498_;
}
v_resetjp_4498_:
{
lean_object* v___x_4502_; 
if (v_isShared_4500_ == 0)
{
lean_ctor_set(v___x_4499_, 1, v_a_4492_);
lean_ctor_set(v___x_4499_, 0, v_decl_4021_);
v___x_4502_ = v___x_4499_;
goto v_reusejp_4501_;
}
else
{
lean_object* v_reuseFailAlloc_4503_; 
v_reuseFailAlloc_4503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4503_, 0, v_decl_4021_);
lean_ctor_set(v_reuseFailAlloc_4503_, 1, v_a_4492_);
v___x_4502_ = v_reuseFailAlloc_4503_;
goto v_reusejp_4501_;
}
v_reusejp_4501_:
{
v_k_4033_ = v___x_4502_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
}
}
else
{
size_t v___x_4507_; size_t v___x_4508_; uint8_t v___x_4509_; 
v___x_4507_ = lean_ptr_addr(v_decl_4493_);
v___x_4508_ = lean_ptr_addr(v_decl_4021_);
v___x_4509_ = lean_usize_dec_eq(v___x_4507_, v___x_4508_);
if (v___x_4509_ == 0)
{
lean_object* v___x_4511_; uint8_t v_isShared_4512_; uint8_t v_isSharedCheck_4516_; 
v_isSharedCheck_4516_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4516_ == 0)
{
lean_object* v_unused_4517_; lean_object* v_unused_4518_; 
v_unused_4517_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4517_);
v_unused_4518_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4518_);
v___x_4511_ = v_code_4020_;
v_isShared_4512_ = v_isSharedCheck_4516_;
goto v_resetjp_4510_;
}
else
{
lean_dec(v_code_4020_);
v___x_4511_ = lean_box(0);
v_isShared_4512_ = v_isSharedCheck_4516_;
goto v_resetjp_4510_;
}
v_resetjp_4510_:
{
lean_object* v___x_4514_; 
if (v_isShared_4512_ == 0)
{
lean_ctor_set(v___x_4511_, 1, v_a_4492_);
lean_ctor_set(v___x_4511_, 0, v_decl_4021_);
v___x_4514_ = v___x_4511_;
goto v_reusejp_4513_;
}
else
{
lean_object* v_reuseFailAlloc_4515_; 
v_reuseFailAlloc_4515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4515_, 0, v_decl_4021_);
lean_ctor_set(v_reuseFailAlloc_4515_, 1, v_a_4492_);
v___x_4514_ = v_reuseFailAlloc_4515_;
goto v_reusejp_4513_;
}
v_reusejp_4513_:
{
v_k_4033_ = v___x_4514_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
}
}
else
{
lean_dec(v_a_4492_);
lean_dec_ref(v_decl_4021_);
v_k_4033_ = v_code_4020_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
}
}
else
{
lean_object* v___x_4519_; lean_object* v___x_4520_; 
lean_dec_ref(v___x_4106_);
lean_dec_ref(v_decl_4021_);
lean_dec_ref(v_code_4020_);
v___x_4519_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4520_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4519_);
v_k_4033_ = v___x_4520_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
v___y_4039_ = v_a_4028_;
goto v___jp_4032_;
}
}
}
v___jp_4032_:
{
lean_object* v___x_4040_; 
v___x_4040_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue(v_value_4031_, v___y_4034_, v___y_4035_, v___y_4036_, v___y_4037_, v___y_4038_, v___y_4039_);
if (lean_ptr_tag(v___x_4040_) == 0)
{
lean_object* v___x_4042_; uint8_t v_isShared_4043_; uint8_t v_isSharedCheck_4060_; 
v_isSharedCheck_4060_ = !lean_is_exclusive(v___x_4040_);
if (v_isSharedCheck_4060_ == 0)
{
lean_object* v_unused_4061_; 
v_unused_4061_ = lean_ctor_get(v___x_4040_, 0);
lean_dec(v_unused_4061_);
v___x_4042_ = v___x_4040_;
v_isShared_4043_ = v_isSharedCheck_4060_;
goto v_resetjp_4041_;
}
else
{
lean_dec(v___x_4040_);
v___x_4042_ = lean_box(0);
v_isShared_4043_ = v_isSharedCheck_4060_;
goto v_resetjp_4041_;
}
v_resetjp_4041_:
{
lean_object* v___x_4044_; lean_object* v_vars_4045_; lean_object* v_borrows_4046_; lean_object* v___x_4048_; uint8_t v_isShared_4049_; uint8_t v_isSharedCheck_4059_; 
v___x_4044_ = lean_st_ref_take(v___y_4035_);
v_vars_4045_ = lean_ctor_get(v___x_4044_, 0);
v_borrows_4046_ = lean_ctor_get(v___x_4044_, 1);
v_isSharedCheck_4059_ = !lean_is_exclusive(v___x_4044_);
if (v_isSharedCheck_4059_ == 0)
{
v___x_4048_ = v___x_4044_;
v_isShared_4049_ = v_isSharedCheck_4059_;
goto v_resetjp_4047_;
}
else
{
lean_inc(v_borrows_4046_);
lean_inc(v_vars_4045_);
lean_dec(v___x_4044_);
v___x_4048_ = lean_box(0);
v_isShared_4049_ = v_isSharedCheck_4059_;
goto v_resetjp_4047_;
}
v_resetjp_4047_:
{
lean_object* v_vars_4050_; lean_object* v_borrows_4051_; lean_object* v___x_4053_; 
v_vars_4050_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_vars_4045_, v_fvarId_4030_);
v_borrows_4051_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_borrows_4046_, v_fvarId_4030_);
lean_dec(v_fvarId_4030_);
if (v_isShared_4049_ == 0)
{
lean_ctor_set(v___x_4048_, 1, v_borrows_4051_);
lean_ctor_set(v___x_4048_, 0, v_vars_4050_);
v___x_4053_ = v___x_4048_;
goto v_reusejp_4052_;
}
else
{
lean_object* v_reuseFailAlloc_4058_; 
v_reuseFailAlloc_4058_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4058_, 0, v_vars_4050_);
lean_ctor_set(v_reuseFailAlloc_4058_, 1, v_borrows_4051_);
v___x_4053_ = v_reuseFailAlloc_4058_;
goto v_reusejp_4052_;
}
v_reusejp_4052_:
{
lean_object* v___x_4054_; lean_object* v___x_4056_; 
v___x_4054_ = lean_st_ref_put(v___y_4035_, v___x_4053_);
if (v_isShared_4043_ == 0)
{
lean_ctor_set(v___x_4042_, 0, v_k_4033_);
v___x_4056_ = v___x_4042_;
goto v_reusejp_4055_;
}
else
{
lean_object* v_reuseFailAlloc_4057_; 
v_reuseFailAlloc_4057_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4057_, 0, v_k_4033_);
v___x_4056_ = v_reuseFailAlloc_4057_;
goto v_reusejp_4055_;
}
v_reusejp_4055_:
{
return v___x_4056_;
}
}
}
}
}
else
{
lean_object* v_a_4062_; lean_object* v___x_4064_; uint8_t v_isShared_4065_; uint8_t v_isSharedCheck_4069_; 
lean_dec_ref(v_k_4033_);
lean_dec(v_fvarId_4030_);
v_a_4062_ = lean_ctor_get(v___x_4040_, 0);
v_isSharedCheck_4069_ = !lean_is_exclusive(v___x_4040_);
if (v_isSharedCheck_4069_ == 0)
{
v___x_4064_ = v___x_4040_;
v_isShared_4065_ = v_isSharedCheck_4069_;
goto v_resetjp_4063_;
}
else
{
lean_inc(v_a_4062_);
lean_dec(v___x_4040_);
v___x_4064_ = lean_box(0);
v_isShared_4065_ = v_isSharedCheck_4069_;
goto v_resetjp_4063_;
}
v_resetjp_4063_:
{
lean_object* v___x_4067_; 
if (v_isShared_4065_ == 0)
{
v___x_4067_ = v___x_4064_;
goto v_reusejp_4066_;
}
else
{
lean_object* v_reuseFailAlloc_4068_; 
v_reuseFailAlloc_4068_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4068_, 0, v_a_4062_);
v___x_4067_ = v_reuseFailAlloc_4068_;
goto v_reusejp_4066_;
}
v_reusejp_4066_:
{
return v___x_4067_;
}
}
}
}
v___jp_4070_:
{
if (lean_ptr_tag(v_code_4020_) == 0)
{
lean_object* v_decl_4078_; lean_object* v_k_4079_; size_t v___x_4080_; size_t v___x_4081_; uint8_t v___x_4082_; 
v_decl_4078_ = lean_ctor_get(v_code_4020_, 0);
v_k_4079_ = lean_ctor_get(v_code_4020_, 1);
v___x_4080_ = lean_ptr_addr(v_k_4079_);
v___x_4081_ = lean_ptr_addr(v_k_4071_);
v___x_4082_ = lean_usize_dec_eq(v___x_4080_, v___x_4081_);
if (v___x_4082_ == 0)
{
lean_object* v___x_4084_; uint8_t v_isShared_4085_; uint8_t v_isSharedCheck_4089_; 
v_isSharedCheck_4089_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4089_ == 0)
{
lean_object* v_unused_4090_; lean_object* v_unused_4091_; 
v_unused_4090_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4090_);
v_unused_4091_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4091_);
v___x_4084_ = v_code_4020_;
v_isShared_4085_ = v_isSharedCheck_4089_;
goto v_resetjp_4083_;
}
else
{
lean_dec(v_code_4020_);
v___x_4084_ = lean_box(0);
v_isShared_4085_ = v_isSharedCheck_4089_;
goto v_resetjp_4083_;
}
v_resetjp_4083_:
{
lean_object* v___x_4087_; 
if (v_isShared_4085_ == 0)
{
lean_ctor_set(v___x_4084_, 1, v_k_4071_);
lean_ctor_set(v___x_4084_, 0, v_decl_4021_);
v___x_4087_ = v___x_4084_;
goto v_reusejp_4086_;
}
else
{
lean_object* v_reuseFailAlloc_4088_; 
v_reuseFailAlloc_4088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4088_, 0, v_decl_4021_);
lean_ctor_set(v_reuseFailAlloc_4088_, 1, v_k_4071_);
v___x_4087_ = v_reuseFailAlloc_4088_;
goto v_reusejp_4086_;
}
v_reusejp_4086_:
{
v_k_4033_ = v___x_4087_;
v___y_4034_ = v___y_4072_;
v___y_4035_ = v___y_4073_;
v___y_4036_ = v___y_4074_;
v___y_4037_ = v___y_4075_;
v___y_4038_ = v___y_4076_;
v___y_4039_ = v___y_4077_;
goto v___jp_4032_;
}
}
}
else
{
size_t v___x_4092_; size_t v___x_4093_; uint8_t v___x_4094_; 
v___x_4092_ = lean_ptr_addr(v_decl_4078_);
v___x_4093_ = lean_ptr_addr(v_decl_4021_);
v___x_4094_ = lean_usize_dec_eq(v___x_4092_, v___x_4093_);
if (v___x_4094_ == 0)
{
lean_object* v___x_4096_; uint8_t v_isShared_4097_; uint8_t v_isSharedCheck_4101_; 
v_isSharedCheck_4101_ = !lean_is_exclusive(v_code_4020_);
if (v_isSharedCheck_4101_ == 0)
{
lean_object* v_unused_4102_; lean_object* v_unused_4103_; 
v_unused_4102_ = lean_ctor_get(v_code_4020_, 1);
lean_dec(v_unused_4102_);
v_unused_4103_ = lean_ctor_get(v_code_4020_, 0);
lean_dec(v_unused_4103_);
v___x_4096_ = v_code_4020_;
v_isShared_4097_ = v_isSharedCheck_4101_;
goto v_resetjp_4095_;
}
else
{
lean_dec(v_code_4020_);
v___x_4096_ = lean_box(0);
v_isShared_4097_ = v_isSharedCheck_4101_;
goto v_resetjp_4095_;
}
v_resetjp_4095_:
{
lean_object* v___x_4099_; 
if (v_isShared_4097_ == 0)
{
lean_ctor_set(v___x_4096_, 1, v_k_4071_);
lean_ctor_set(v___x_4096_, 0, v_decl_4021_);
v___x_4099_ = v___x_4096_;
goto v_reusejp_4098_;
}
else
{
lean_object* v_reuseFailAlloc_4100_; 
v_reuseFailAlloc_4100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4100_, 0, v_decl_4021_);
lean_ctor_set(v_reuseFailAlloc_4100_, 1, v_k_4071_);
v___x_4099_ = v_reuseFailAlloc_4100_;
goto v_reusejp_4098_;
}
v_reusejp_4098_:
{
v_k_4033_ = v___x_4099_;
v___y_4034_ = v___y_4072_;
v___y_4035_ = v___y_4073_;
v___y_4036_ = v___y_4074_;
v___y_4037_ = v___y_4075_;
v___y_4038_ = v___y_4076_;
v___y_4039_ = v___y_4077_;
goto v___jp_4032_;
}
}
}
else
{
lean_dec_ref(v_k_4071_);
lean_dec_ref(v_decl_4021_);
v_k_4033_ = v_code_4020_;
v___y_4034_ = v___y_4072_;
v___y_4035_ = v___y_4073_;
v___y_4036_ = v___y_4074_;
v___y_4037_ = v___y_4075_;
v___y_4038_ = v___y_4076_;
v___y_4039_ = v___y_4077_;
goto v___jp_4032_;
}
}
}
else
{
lean_object* v___x_4104_; lean_object* v___x_4105_; 
lean_dec_ref(v_k_4071_);
lean_dec_ref(v_decl_4021_);
lean_dec_ref(v_code_4020_);
v___x_4104_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4105_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4104_);
v_k_4033_ = v___x_4105_;
v___y_4034_ = v___y_4072_;
v___y_4035_ = v___y_4073_;
v___y_4036_ = v___y_4074_;
v___y_4037_ = v___y_4075_;
v___y_4038_ = v___y_4076_;
v___y_4039_ = v___y_4077_;
goto v___jp_4032_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___boxed(lean_object* v_code_4521_, lean_object* v_decl_4522_, lean_object* v_k_4523_, lean_object* v_a_4524_, lean_object* v_a_4525_, lean_object* v_a_4526_, lean_object* v_a_4527_, lean_object* v_a_4528_, lean_object* v_a_4529_, lean_object* v_a_4530_){
_start:
{
lean_object* v_res_4531_; 
v_res_4531_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(v_code_4521_, v_decl_4522_, v_k_4523_, v_a_4524_, v_a_4525_, v_a_4526_, v_a_4527_, v_a_4528_, v_a_4529_);
lean_dec(v_a_4529_);
lean_dec_ref(v_a_4528_);
lean_dec(v_a_4527_);
lean_dec_ref(v_a_4526_);
lean_dec(v_a_4525_);
lean_dec_ref(v_a_4524_);
return v_res_4531_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0(void){
_start:
{
lean_object* v___x_4532_; 
v___x_4532_ = l_Lean_Compiler_LCNF_instInhabitedFunDecl_default__1___redArg();
return v___x_4532_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5(lean_object* v_msg_4533_){
_start:
{
lean_object* v___x_4534_; lean_object* v___x_4535_; 
v___x_4534_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0);
v___x_4535_ = lean_panic_fn_borrowed(v___x_4534_, v_msg_4533_);
return v___x_4535_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(lean_object* v_a_4536_, lean_object* v_b_4537_, lean_object* v_x_4538_){
_start:
{
if (!lean_is_scalar(v_x_4538_))
{
lean_object* v_key_4539_; lean_object* v_value_4540_; lean_object* v_tail_4541_; lean_object* v___x_4543_; uint8_t v_isShared_4544_; uint8_t v_isSharedCheck_4553_; 
v_key_4539_ = lean_ctor_get(v_x_4538_, 0);
v_value_4540_ = lean_ctor_get(v_x_4538_, 1);
v_tail_4541_ = lean_ctor_get(v_x_4538_, 2);
v_isSharedCheck_4553_ = !lean_is_exclusive(v_x_4538_);
if (v_isSharedCheck_4553_ == 0)
{
v___x_4543_ = v_x_4538_;
v_isShared_4544_ = v_isSharedCheck_4553_;
goto v_resetjp_4542_;
}
else
{
lean_inc(v_tail_4541_);
lean_inc(v_value_4540_);
lean_inc(v_key_4539_);
lean_dec(v_x_4538_);
v___x_4543_ = lean_box(0);
v_isShared_4544_ = v_isSharedCheck_4553_;
goto v_resetjp_4542_;
}
v_resetjp_4542_:
{
uint8_t v___x_4545_; 
v___x_4545_ = l_Lean_instBEqFVarId_beq(v_key_4539_, v_a_4536_);
if (v___x_4545_ == 0)
{
lean_object* v___x_4546_; lean_object* v___x_4548_; 
v___x_4546_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(v_a_4536_, v_b_4537_, v_tail_4541_);
if (v_isShared_4544_ == 0)
{
lean_ctor_set(v___x_4543_, 2, v___x_4546_);
v___x_4548_ = v___x_4543_;
goto v_reusejp_4547_;
}
else
{
lean_object* v_reuseFailAlloc_4549_; 
v_reuseFailAlloc_4549_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4549_, 0, v_key_4539_);
lean_ctor_set(v_reuseFailAlloc_4549_, 1, v_value_4540_);
lean_ctor_set(v_reuseFailAlloc_4549_, 2, v___x_4546_);
v___x_4548_ = v_reuseFailAlloc_4549_;
goto v_reusejp_4547_;
}
v_reusejp_4547_:
{
return v___x_4548_;
}
}
else
{
lean_object* v___x_4551_; 
lean_dec(v_value_4540_);
lean_dec(v_key_4539_);
if (v_isShared_4544_ == 0)
{
lean_ctor_set(v___x_4543_, 1, v_b_4537_);
lean_ctor_set(v___x_4543_, 0, v_a_4536_);
v___x_4551_ = v___x_4543_;
goto v_reusejp_4550_;
}
else
{
lean_object* v_reuseFailAlloc_4552_; 
v_reuseFailAlloc_4552_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4552_, 0, v_a_4536_);
lean_ctor_set(v_reuseFailAlloc_4552_, 1, v_b_4537_);
lean_ctor_set(v_reuseFailAlloc_4552_, 2, v_tail_4541_);
v___x_4551_ = v_reuseFailAlloc_4552_;
goto v_reusejp_4550_;
}
v_reusejp_4550_:
{
return v___x_4551_;
}
}
}
}
else
{
lean_dec(v_b_4537_);
lean_dec(v_a_4536_);
return v_x_4538_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(lean_object* v_m_4554_, lean_object* v_a_4555_, lean_object* v_b_4556_){
_start:
{
lean_object* v_size_4557_; lean_object* v_buckets_4558_; lean_object* v___x_4560_; uint8_t v_isShared_4561_; uint8_t v_isSharedCheck_4601_; 
v_size_4557_ = lean_ctor_get(v_m_4554_, 0);
v_buckets_4558_ = lean_ctor_get(v_m_4554_, 1);
v_isSharedCheck_4601_ = !lean_is_exclusive(v_m_4554_);
if (v_isSharedCheck_4601_ == 0)
{
v___x_4560_ = v_m_4554_;
v_isShared_4561_ = v_isSharedCheck_4601_;
goto v_resetjp_4559_;
}
else
{
lean_inc(v_buckets_4558_);
lean_inc(v_size_4557_);
lean_dec(v_m_4554_);
v___x_4560_ = lean_box(0);
v_isShared_4561_ = v_isSharedCheck_4601_;
goto v_resetjp_4559_;
}
v_resetjp_4559_:
{
lean_object* v___x_4562_; uint64_t v___x_4563_; uint64_t v___x_4564_; uint64_t v___x_4565_; uint64_t v_fold_4566_; uint64_t v___x_4567_; uint64_t v___x_4568_; uint64_t v___x_4569_; size_t v___x_4570_; size_t v___x_4571_; size_t v___x_4572_; size_t v___x_4573_; size_t v___x_4574_; lean_object* v_bkt_4575_; uint8_t v___x_4576_; 
v___x_4562_ = lean_array_get_size(v_buckets_4558_);
v___x_4563_ = l_Lean_instHashableFVarId_hash(v_a_4555_);
v___x_4564_ = 32ULL;
v___x_4565_ = lean_uint64_shift_right(v___x_4563_, v___x_4564_);
v_fold_4566_ = lean_uint64_xor(v___x_4563_, v___x_4565_);
v___x_4567_ = 16ULL;
v___x_4568_ = lean_uint64_shift_right(v_fold_4566_, v___x_4567_);
v___x_4569_ = lean_uint64_xor(v_fold_4566_, v___x_4568_);
v___x_4570_ = lean_uint64_to_usize(v___x_4569_);
v___x_4571_ = lean_usize_of_nat(v___x_4562_);
v___x_4572_ = ((size_t)1ULL);
v___x_4573_ = lean_usize_sub(v___x_4571_, v___x_4572_);
v___x_4574_ = lean_usize_land(v___x_4570_, v___x_4573_);
v_bkt_4575_ = lean_array_uget_borrowed(v_buckets_4558_, v___x_4574_);
v___x_4576_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_4555_, v_bkt_4575_);
if (v___x_4576_ == 0)
{
lean_object* v___x_4577_; lean_object* v_size_x27_4578_; lean_object* v___x_4579_; lean_object* v_buckets_x27_4580_; lean_object* v___x_4581_; lean_object* v___x_4582_; lean_object* v___x_4583_; lean_object* v___x_4584_; lean_object* v___x_4585_; uint8_t v___x_4586_; 
v___x_4577_ = lean_unsigned_to_nat(1u);
v_size_x27_4578_ = lean_nat_add(v_size_4557_, v___x_4577_);
lean_dec(v_size_4557_);
lean_inc(v_bkt_4575_);
v___x_4579_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4579_, 0, v_a_4555_);
lean_ctor_set(v___x_4579_, 1, v_b_4556_);
lean_ctor_set(v___x_4579_, 2, v_bkt_4575_);
v_buckets_x27_4580_ = lean_array_uset(v_buckets_4558_, v___x_4574_, v___x_4579_);
v___x_4581_ = lean_unsigned_to_nat(4u);
v___x_4582_ = lean_nat_mul(v_size_x27_4578_, v___x_4581_);
v___x_4583_ = lean_unsigned_to_nat(3u);
v___x_4584_ = lean_nat_div(v___x_4582_, v___x_4583_);
lean_dec(v___x_4582_);
v___x_4585_ = lean_array_get_size(v_buckets_x27_4580_);
v___x_4586_ = lean_nat_dec_le(v___x_4584_, v___x_4585_);
lean_dec(v___x_4584_);
if (v___x_4586_ == 0)
{
lean_object* v_val_4587_; lean_object* v___x_4589_; 
v_val_4587_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1___redArg(v_buckets_x27_4580_);
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 1, v_val_4587_);
lean_ctor_set(v___x_4560_, 0, v_size_x27_4578_);
v___x_4589_ = v___x_4560_;
goto v_reusejp_4588_;
}
else
{
lean_object* v_reuseFailAlloc_4590_; 
v_reuseFailAlloc_4590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4590_, 0, v_size_x27_4578_);
lean_ctor_set(v_reuseFailAlloc_4590_, 1, v_val_4587_);
v___x_4589_ = v_reuseFailAlloc_4590_;
goto v_reusejp_4588_;
}
v_reusejp_4588_:
{
return v___x_4589_;
}
}
else
{
lean_object* v___x_4592_; 
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 1, v_buckets_x27_4580_);
lean_ctor_set(v___x_4560_, 0, v_size_x27_4578_);
v___x_4592_ = v___x_4560_;
goto v_reusejp_4591_;
}
else
{
lean_object* v_reuseFailAlloc_4593_; 
v_reuseFailAlloc_4593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4593_, 0, v_size_x27_4578_);
lean_ctor_set(v_reuseFailAlloc_4593_, 1, v_buckets_x27_4580_);
v___x_4592_ = v_reuseFailAlloc_4593_;
goto v_reusejp_4591_;
}
v_reusejp_4591_:
{
return v___x_4592_;
}
}
}
else
{
lean_object* v___x_4594_; lean_object* v_buckets_x27_4595_; lean_object* v___x_4596_; lean_object* v___x_4597_; lean_object* v___x_4599_; 
lean_inc(v_bkt_4575_);
v___x_4594_ = lean_box(0);
v_buckets_x27_4595_ = lean_array_uset(v_buckets_4558_, v___x_4574_, v___x_4594_);
v___x_4596_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(v_a_4555_, v_b_4556_, v_bkt_4575_);
v___x_4597_ = lean_array_uset(v_buckets_x27_4595_, v___x_4574_, v___x_4596_);
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 1, v___x_4597_);
v___x_4599_ = v___x_4560_;
goto v_reusejp_4598_;
}
else
{
lean_object* v_reuseFailAlloc_4600_; 
v_reuseFailAlloc_4600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4600_, 0, v_size_4557_);
lean_ctor_set(v_reuseFailAlloc_4600_, 1, v___x_4597_);
v___x_4599_ = v_reuseFailAlloc_4600_;
goto v_reusejp_4598_;
}
v_reusejp_4598_:
{
return v___x_4599_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__2(lean_object* v_a_4602_, lean_object* v_a_4603_){
_start:
{
if (!lean_is_scalar(v_a_4602_))
{
lean_object* v_key_4605_; lean_object* v_value_4606_; lean_object* v_tail_4607_; lean_object* v_r_4608_; 
v_key_4605_ = lean_ctor_get(v_a_4602_, 0);
lean_inc(v_key_4605_);
v_value_4606_ = lean_ctor_get(v_a_4602_, 1);
lean_inc(v_value_4606_);
v_tail_4607_ = lean_ctor_get(v_a_4602_, 2);
lean_inc(v_tail_4607_);
lean_dec_ref_known(v_a_4602_, 3);
v_r_4608_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(v_a_4603_, v_key_4605_, v_value_4606_);
v_a_4602_ = v_tail_4607_;
v_a_4603_ = v_r_4608_;
goto _start;
}
else
{
lean_object* v___x_4604_; 
v___x_4604_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4604_, 0, v_a_4603_);
return v___x_4604_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(lean_object* v_as_4610_, size_t v_sz_4611_, size_t v_i_4612_, lean_object* v_b_4613_){
_start:
{
uint8_t v___x_4614_; 
v___x_4614_ = lean_usize_dec_lt(v_i_4612_, v_sz_4611_);
if (v___x_4614_ == 0)
{
return v_b_4613_;
}
else
{
lean_object* v_a_4615_; lean_object* v___x_4616_; 
v_a_4615_ = lean_array_uget_borrowed(v_as_4610_, v_i_4612_);
lean_inc(v_a_4615_);
v___x_4616_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__2(v_a_4615_, v_b_4613_);
if (lean_ptr_tag(v___x_4616_) == 0)
{
lean_object* v_a_4617_; 
v_a_4617_ = lean_ctor_get(v___x_4616_, 0);
lean_inc(v_a_4617_);
lean_dec_ref_known(v___x_4616_, 1);
return v_a_4617_;
}
else
{
lean_object* v_a_4618_; size_t v___x_4619_; size_t v___x_4620_; 
v_a_4618_ = lean_ctor_get(v___x_4616_, 0);
lean_inc(v_a_4618_);
lean_dec_ref_known(v___x_4616_, 1);
v___x_4619_ = ((size_t)1ULL);
v___x_4620_ = lean_usize_add(v_i_4612_, v___x_4619_);
v_i_4612_ = v___x_4620_;
v_b_4613_ = v_a_4618_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3___boxed(lean_object* v_as_4622_, lean_object* v_sz_4623_, lean_object* v_i_4624_, lean_object* v_b_4625_){
_start:
{
size_t v_sz_boxed_4626_; size_t v_i_boxed_4627_; lean_object* v_res_4628_; 
v_sz_boxed_4626_ = lean_unbox_usize(v_sz_4623_);
lean_dec(v_sz_4623_);
v_i_boxed_4627_ = lean_unbox_usize(v_i_4624_);
lean_dec(v_i_4624_);
v_res_4628_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(v_as_4622_, v_sz_boxed_4626_, v_i_boxed_4627_, v_b_4625_);
lean_dec_ref(v_as_4622_);
return v_res_4628_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(lean_object* v_m_4629_, lean_object* v_l_4630_){
_start:
{
lean_object* v_buckets_4631_; size_t v_sz_4632_; size_t v___x_4633_; lean_object* v___x_4634_; 
v_buckets_4631_ = lean_ctor_get(v_l_4630_, 1);
v_sz_4632_ = lean_array_size(v_buckets_4631_);
v___x_4633_ = ((size_t)0ULL);
v___x_4634_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(v_buckets_4631_, v_sz_4632_, v___x_4633_, v_m_4629_);
return v___x_4634_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1___boxed(lean_object* v_m_4635_, lean_object* v_l_4636_){
_start:
{
lean_object* v_res_4637_; 
v_res_4637_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(v_m_4635_, v_l_4636_);
lean_dec_ref(v_l_4636_);
return v_res_4637_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__0(lean_object* v_a_4638_, lean_object* v_a_4639_){
_start:
{
if (!lean_is_scalar(v_a_4638_))
{
lean_object* v_key_4641_; lean_object* v_value_4642_; lean_object* v_tail_4643_; lean_object* v_r_4644_; 
v_key_4641_ = lean_ctor_get(v_a_4638_, 0);
lean_inc(v_key_4641_);
v_value_4642_ = lean_ctor_get(v_a_4638_, 1);
lean_inc(v_value_4642_);
v_tail_4643_ = lean_ctor_get(v_a_4638_, 2);
lean_inc(v_tail_4643_);
lean_dec_ref_known(v_a_4638_, 3);
v_r_4644_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_a_4639_, v_key_4641_, v_value_4642_);
v_a_4638_ = v_tail_4643_;
v_a_4639_ = v_r_4644_;
goto _start;
}
else
{
lean_object* v___x_4640_; 
v___x_4640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4640_, 0, v_a_4639_);
return v___x_4640_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(lean_object* v_as_4646_, size_t v_sz_4647_, size_t v_i_4648_, lean_object* v_b_4649_){
_start:
{
uint8_t v___x_4650_; 
v___x_4650_ = lean_usize_dec_lt(v_i_4648_, v_sz_4647_);
if (v___x_4650_ == 0)
{
return v_b_4649_;
}
else
{
lean_object* v_a_4651_; lean_object* v___x_4652_; 
v_a_4651_ = lean_array_uget_borrowed(v_as_4646_, v_i_4648_);
lean_inc(v_a_4651_);
v___x_4652_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__0(v_a_4651_, v_b_4649_);
if (lean_ptr_tag(v___x_4652_) == 0)
{
lean_object* v_a_4653_; 
v_a_4653_ = lean_ctor_get(v___x_4652_, 0);
lean_inc(v_a_4653_);
lean_dec_ref_known(v___x_4652_, 1);
return v_a_4653_;
}
else
{
lean_object* v_a_4654_; size_t v___x_4655_; size_t v___x_4656_; 
v_a_4654_ = lean_ctor_get(v___x_4652_, 0);
lean_inc(v_a_4654_);
lean_dec_ref_known(v___x_4652_, 1);
v___x_4655_ = ((size_t)1ULL);
v___x_4656_ = lean_usize_add(v_i_4648_, v___x_4655_);
v_i_4648_ = v___x_4656_;
v_b_4649_ = v_a_4654_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2___boxed(lean_object* v_as_4658_, lean_object* v_sz_4659_, lean_object* v_i_4660_, lean_object* v_b_4661_){
_start:
{
size_t v_sz_boxed_4662_; size_t v_i_boxed_4663_; lean_object* v_res_4664_; 
v_sz_boxed_4662_ = lean_unbox_usize(v_sz_4659_);
lean_dec(v_sz_4659_);
v_i_boxed_4663_ = lean_unbox_usize(v_i_4660_);
lean_dec(v_i_4660_);
v_res_4664_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(v_as_4658_, v_sz_boxed_4662_, v_i_boxed_4663_, v_b_4661_);
lean_dec_ref(v_as_4658_);
return v_res_4664_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(lean_object* v_as_4665_, size_t v_i_4666_, size_t v_stop_4667_, lean_object* v_b_4668_){
_start:
{
lean_object* v___y_4670_; lean_object* v___y_4671_; uint8_t v___x_4676_; 
v___x_4676_ = lean_usize_dec_eq(v_i_4666_, v_stop_4667_);
if (v___x_4676_ == 0)
{
lean_object* v___x_4677_; lean_object* v_snd_4678_; lean_object* v_vars_4679_; lean_object* v_borrows_4680_; lean_object* v_vars_4681_; lean_object* v_borrows_4682_; lean_object* v___y_4684_; lean_object* v_size_4697_; lean_object* v_buckets_4698_; lean_object* v_size_4699_; uint8_t v___x_4700_; 
v___x_4677_ = lean_array_uget_borrowed(v_as_4665_, v_i_4666_);
v_snd_4678_ = lean_ctor_get(v___x_4677_, 1);
v_vars_4679_ = lean_ctor_get(v_b_4668_, 0);
lean_inc_ref(v_vars_4679_);
v_borrows_4680_ = lean_ctor_get(v_b_4668_, 1);
lean_inc_ref(v_borrows_4680_);
lean_dec_ref(v_b_4668_);
v_vars_4681_ = lean_ctor_get(v_snd_4678_, 0);
v_borrows_4682_ = lean_ctor_get(v_snd_4678_, 1);
v_size_4697_ = lean_ctor_get(v_vars_4679_, 0);
v_buckets_4698_ = lean_ctor_get(v_vars_4679_, 1);
v_size_4699_ = lean_ctor_get(v_vars_4681_, 0);
v___x_4700_ = lean_nat_dec_le(v_size_4697_, v_size_4699_);
if (v___x_4700_ == 0)
{
lean_object* v___x_4701_; uint8_t v___x_4702_; 
v___x_4701_ = lean_unsigned_to_nat(0u);
v___x_4702_ = lean_nat_dec_eq(v_size_4699_, v___x_4701_);
if (v___x_4702_ == 0)
{
lean_object* v___x_4703_; 
v___x_4703_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(v_vars_4679_, v_vars_4681_);
v___y_4684_ = v___x_4703_;
goto v___jp_4683_;
}
else
{
v___y_4684_ = v_vars_4679_;
goto v___jp_4683_;
}
}
else
{
lean_object* v___x_4704_; uint8_t v___x_4705_; 
lean_inc_ref(v_buckets_4698_);
lean_inc(v_size_4697_);
lean_dec_ref(v_vars_4679_);
v___x_4704_ = lean_unsigned_to_nat(0u);
v___x_4705_ = lean_nat_dec_eq(v_size_4697_, v___x_4704_);
lean_dec(v_size_4697_);
if (v___x_4705_ == 0)
{
size_t v_sz_4706_; size_t v___x_4707_; lean_object* v___x_4708_; 
v_sz_4706_ = lean_array_size(v_buckets_4698_);
v___x_4707_ = ((size_t)0ULL);
lean_inc_ref(v_vars_4681_);
v___x_4708_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(v_buckets_4698_, v_sz_4706_, v___x_4707_, v_vars_4681_);
lean_dec_ref(v_buckets_4698_);
v___y_4684_ = v___x_4708_;
goto v___jp_4683_;
}
else
{
lean_dec_ref(v_buckets_4698_);
lean_inc_ref(v_vars_4681_);
v___y_4684_ = v_vars_4681_;
goto v___jp_4683_;
}
}
v___jp_4683_:
{
lean_object* v_size_4685_; lean_object* v_buckets_4686_; lean_object* v_size_4687_; uint8_t v___x_4688_; 
v_size_4685_ = lean_ctor_get(v_borrows_4680_, 0);
v_buckets_4686_ = lean_ctor_get(v_borrows_4680_, 1);
v_size_4687_ = lean_ctor_get(v_borrows_4682_, 0);
v___x_4688_ = lean_nat_dec_le(v_size_4685_, v_size_4687_);
if (v___x_4688_ == 0)
{
lean_object* v___x_4689_; uint8_t v___x_4690_; 
v___x_4689_ = lean_unsigned_to_nat(0u);
v___x_4690_ = lean_nat_dec_eq(v_size_4687_, v___x_4689_);
if (v___x_4690_ == 0)
{
lean_object* v___x_4691_; 
v___x_4691_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(v_borrows_4680_, v_borrows_4682_);
v___y_4670_ = v___y_4684_;
v___y_4671_ = v___x_4691_;
goto v___jp_4669_;
}
else
{
v___y_4670_ = v___y_4684_;
v___y_4671_ = v_borrows_4680_;
goto v___jp_4669_;
}
}
else
{
lean_object* v___x_4692_; uint8_t v___x_4693_; 
lean_inc_ref(v_buckets_4686_);
lean_inc(v_size_4685_);
lean_dec_ref(v_borrows_4680_);
v___x_4692_ = lean_unsigned_to_nat(0u);
v___x_4693_ = lean_nat_dec_eq(v_size_4685_, v___x_4692_);
lean_dec(v_size_4685_);
if (v___x_4693_ == 0)
{
size_t v_sz_4694_; size_t v___x_4695_; lean_object* v___x_4696_; 
v_sz_4694_ = lean_array_size(v_buckets_4686_);
v___x_4695_ = ((size_t)0ULL);
lean_inc_ref(v_borrows_4682_);
v___x_4696_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(v_buckets_4686_, v_sz_4694_, v___x_4695_, v_borrows_4682_);
lean_dec_ref(v_buckets_4686_);
v___y_4670_ = v___y_4684_;
v___y_4671_ = v___x_4696_;
goto v___jp_4669_;
}
else
{
lean_dec_ref(v_buckets_4686_);
lean_inc_ref(v_borrows_4682_);
v___y_4670_ = v___y_4684_;
v___y_4671_ = v_borrows_4682_;
goto v___jp_4669_;
}
}
}
}
else
{
return v_b_4668_;
}
v___jp_4669_:
{
lean_object* v___x_4672_; size_t v___x_4673_; size_t v___x_4674_; 
v___x_4672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4672_, 0, v___y_4670_);
lean_ctor_set(v___x_4672_, 1, v___y_4671_);
v___x_4673_ = ((size_t)1ULL);
v___x_4674_ = lean_usize_add(v_i_4666_, v___x_4673_);
v_i_4666_ = v___x_4674_;
v_b_4668_ = v___x_4672_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8___boxed(lean_object* v_as_4709_, lean_object* v_i_4710_, lean_object* v_stop_4711_, lean_object* v_b_4712_){
_start:
{
size_t v_i_boxed_4713_; size_t v_stop_boxed_4714_; lean_object* v_res_4715_; 
v_i_boxed_4713_ = lean_unbox_usize(v_i_4710_);
lean_dec(v_i_4710_);
v_stop_boxed_4714_ = lean_unbox_usize(v_stop_4711_);
lean_dec(v_stop_4711_);
v_res_4715_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(v_as_4709_, v_i_boxed_4713_, v_stop_boxed_4714_, v_b_4712_);
lean_dec_ref(v_as_4709_);
return v_res_4715_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(lean_object* v_as_4716_, size_t v_i_4717_, size_t v_stop_4718_, lean_object* v_b_4719_){
_start:
{
lean_object* v___y_4721_; uint8_t v___x_4725_; 
v___x_4725_ = lean_usize_dec_eq(v_i_4717_, v_stop_4718_);
if (v___x_4725_ == 0)
{
lean_object* v_resetTargets_4726_; lean_object* v_unconditionalBorrows_4727_; lean_object* v_derivedValMap_4728_; lean_object* v_varMap_4729_; lean_object* v_jpLiveVarMap_4730_; lean_object* v_idx_4731_; lean_object* v___x_4733_; uint8_t v_isShared_4734_; uint8_t v_isSharedCheck_4752_; 
v_resetTargets_4726_ = lean_ctor_get(v_b_4719_, 0);
v_unconditionalBorrows_4727_ = lean_ctor_get(v_b_4719_, 1);
v_derivedValMap_4728_ = lean_ctor_get(v_b_4719_, 2);
v_varMap_4729_ = lean_ctor_get(v_b_4719_, 3);
v_jpLiveVarMap_4730_ = lean_ctor_get(v_b_4719_, 4);
v_idx_4731_ = lean_ctor_get(v_b_4719_, 5);
v_isSharedCheck_4752_ = !lean_is_exclusive(v_b_4719_);
if (v_isSharedCheck_4752_ == 0)
{
v___x_4733_ = v_b_4719_;
v_isShared_4734_ = v_isSharedCheck_4752_;
goto v_resetjp_4732_;
}
else
{
lean_inc(v_idx_4731_);
lean_inc(v_jpLiveVarMap_4730_);
lean_inc(v_varMap_4729_);
lean_inc(v_derivedValMap_4728_);
lean_inc(v_unconditionalBorrows_4727_);
lean_inc(v_resetTargets_4726_);
lean_dec(v_b_4719_);
v___x_4733_ = lean_box(0);
v_isShared_4734_ = v_isSharedCheck_4752_;
goto v_resetjp_4732_;
}
v_resetjp_4732_:
{
lean_object* v___x_4735_; lean_object* v_fvarId_4736_; lean_object* v_type_4737_; uint8_t v_borrow_4738_; uint8_t v___x_4739_; uint8_t v___x_4740_; lean_object* v___x_4741_; lean_object* v___x_4742_; lean_object* v_varMap_4743_; lean_object* v___x_4744_; lean_object* v___x_4745_; lean_object* v_ctx_4747_; 
v___x_4735_ = lean_array_uget_borrowed(v_as_4716_, v_i_4717_);
v_fvarId_4736_ = lean_ctor_get(v___x_4735_, 0);
v_type_4737_ = lean_ctor_get(v___x_4735_, 2);
v_borrow_4738_ = lean_ctor_get_uint8(v___x_4735_, sizeof(void*)*3);
v___x_4739_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_4737_);
v___x_4740_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_4737_);
v___x_4741_ = lean_box(0);
lean_inc(v_idx_4731_);
v___x_4742_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_4742_, 0, v_idx_4731_);
lean_ctor_set(v___x_4742_, 1, v___x_4741_);
lean_ctor_set_uint8(v___x_4742_, sizeof(void*)*2, v___x_4739_);
lean_ctor_set_uint8(v___x_4742_, sizeof(void*)*2 + 1, v___x_4740_);
lean_ctor_set_uint8(v___x_4742_, sizeof(void*)*2 + 2, v___x_4725_);
lean_inc(v_fvarId_4736_);
v_varMap_4743_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_4736_, v___x_4742_, v_varMap_4729_);
v___x_4744_ = lean_unsigned_to_nat(1u);
v___x_4745_ = lean_nat_add(v_idx_4731_, v___x_4744_);
lean_dec(v_idx_4731_);
if (v_isShared_4734_ == 0)
{
lean_ctor_set(v___x_4733_, 5, v___x_4745_);
lean_ctor_set(v___x_4733_, 3, v_varMap_4743_);
v_ctx_4747_ = v___x_4733_;
goto v_reusejp_4746_;
}
else
{
lean_object* v_reuseFailAlloc_4751_; 
v_reuseFailAlloc_4751_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_4751_, 0, v_resetTargets_4726_);
lean_ctor_set(v_reuseFailAlloc_4751_, 1, v_unconditionalBorrows_4727_);
lean_ctor_set(v_reuseFailAlloc_4751_, 2, v_derivedValMap_4728_);
lean_ctor_set(v_reuseFailAlloc_4751_, 3, v_varMap_4743_);
lean_ctor_set(v_reuseFailAlloc_4751_, 4, v_jpLiveVarMap_4730_);
lean_ctor_set(v_reuseFailAlloc_4751_, 5, v___x_4745_);
v_ctx_4747_ = v_reuseFailAlloc_4751_;
goto v_reusejp_4746_;
}
v_reusejp_4746_:
{
lean_object* v___x_4748_; lean_object* v_ctx_4749_; 
v___x_4748_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
lean_inc(v_fvarId_4736_);
v_ctx_4749_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_4747_, v___x_4748_, v_fvarId_4736_);
if (v_borrow_4738_ == 0)
{
v___y_4721_ = v_ctx_4749_;
goto v___jp_4720_;
}
else
{
if (v___x_4739_ == 0)
{
v___y_4721_ = v_ctx_4749_;
goto v___jp_4720_;
}
else
{
lean_object* v___x_4750_; 
lean_inc(v_fvarId_4736_);
v___x_4750_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(v_ctx_4749_, v_fvarId_4736_);
v___y_4721_ = v___x_4750_;
goto v___jp_4720_;
}
}
}
}
}
else
{
return v_b_4719_;
}
v___jp_4720_:
{
size_t v___x_4722_; size_t v___x_4723_; 
v___x_4722_ = ((size_t)1ULL);
v___x_4723_ = lean_usize_add(v_i_4717_, v___x_4722_);
v_i_4717_ = v___x_4723_;
v_b_4719_ = v___y_4721_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3___boxed(lean_object* v_as_4753_, lean_object* v_i_4754_, lean_object* v_stop_4755_, lean_object* v_b_4756_){
_start:
{
size_t v_i_boxed_4757_; size_t v_stop_boxed_4758_; lean_object* v_res_4759_; 
v_i_boxed_4757_ = lean_unbox_usize(v_i_4754_);
lean_dec(v_i_4754_);
v_stop_boxed_4758_ = lean_unbox_usize(v_stop_4755_);
lean_dec(v_stop_4755_);
v_res_4759_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_as_4753_, v_i_boxed_4757_, v_stop_boxed_4758_, v_b_4756_);
lean_dec_ref(v_as_4753_);
return v_res_4759_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4_spec__7(lean_object* v_msg_4760_){
_start:
{
lean_object* v___x_4761_; lean_object* v___x_4762_; 
v___x_4761_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
v___x_4762_ = lean_panic_fn_borrowed(v___x_4761_, v_msg_4760_);
return v___x_4762_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(lean_object* v_t_4763_, lean_object* v_k_4764_){
_start:
{
if (!lean_is_scalar(v_t_4763_))
{
lean_object* v_k_4765_; lean_object* v_v_4766_; lean_object* v_l_4767_; lean_object* v_r_4768_; uint8_t v___x_4769_; 
v_k_4765_ = lean_ctor_get(v_t_4763_, 1);
v_v_4766_ = lean_ctor_get(v_t_4763_, 2);
v_l_4767_ = lean_ctor_get(v_t_4763_, 3);
v_r_4768_ = lean_ctor_get(v_t_4763_, 4);
v___x_4769_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4764_, v_k_4765_);
switch(v___x_4769_)
{
case 0:
{
v_t_4763_ = v_l_4767_;
goto _start;
}
case 1:
{
lean_inc(v_v_4766_);
return v_v_4766_;
}
default: 
{
v_t_4763_ = v_r_4768_;
goto _start;
}
}
}
else
{
lean_object* v___x_4772_; lean_object* v___x_4773_; 
v___x_4772_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3);
v___x_4773_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4_spec__7(v___x_4772_);
return v___x_4773_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4___boxed(lean_object* v_t_4774_, lean_object* v_k_4775_){
_start:
{
lean_object* v_res_4776_; 
v_res_4776_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(v_t_4774_, v_k_4775_);
lean_dec(v_k_4775_);
lean_dec(v_t_4774_);
return v_res_4776_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(lean_object* v_discr_4777_, size_t v_sz_4778_, size_t v_i_4779_, lean_object* v_bs_4780_, lean_object* v___y_4781_, lean_object* v___y_4782_, lean_object* v___y_4783_, lean_object* v___y_4784_, lean_object* v___y_4785_, lean_object* v___y_4786_){
_start:
{
uint8_t v___x_4788_; 
v___x_4788_ = lean_usize_dec_lt(v_i_4779_, v_sz_4778_);
if (v___x_4788_ == 0)
{
lean_object* v___x_4789_; 
lean_dec(v_discr_4777_);
v___x_4789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4789_, 0, v_bs_4780_);
return v___x_4789_;
}
else
{
lean_object* v_v_4790_; lean_object* v_fst_4791_; lean_object* v_snd_4792_; lean_object* v___x_4793_; lean_object* v_bs_x27_4794_; lean_object* v_a_4796_; 
v_v_4790_ = lean_array_uget_borrowed(v_bs_4780_, v_i_4779_);
v_fst_4791_ = lean_ctor_get(v_v_4790_, 0);
lean_inc(v_fst_4791_);
v_snd_4792_ = lean_ctor_get(v_v_4790_, 1);
lean_inc(v_snd_4792_);
v___x_4793_ = lean_unsigned_to_nat(0u);
v_bs_x27_4794_ = lean_array_uset(v_bs_4780_, v_i_4779_, v___x_4793_);
if (lean_obj_tag(v_fst_4791_) == 1)
{
lean_object* v_info_4801_; lean_object* v_code_4802_; lean_object* v_resetTargets_4803_; lean_object* v_unconditionalBorrows_4804_; lean_object* v_derivedValMap_4805_; lean_object* v_varMap_4806_; lean_object* v_jpLiveVarMap_4807_; lean_object* v_idx_4808_; lean_object* v___y_4810_; lean_object* v___x_4825_; 
v_info_4801_ = lean_ctor_get(v_fst_4791_, 0);
v_code_4802_ = lean_ctor_get(v_fst_4791_, 1);
v_resetTargets_4803_ = lean_ctor_get(v___y_4781_, 0);
v_unconditionalBorrows_4804_ = lean_ctor_get(v___y_4781_, 1);
v_derivedValMap_4805_ = lean_ctor_get(v___y_4781_, 2);
v_varMap_4806_ = lean_ctor_get(v___y_4781_, 3);
v_jpLiveVarMap_4807_ = lean_ctor_get(v___y_4781_, 4);
v_idx_4808_ = lean_ctor_get(v___y_4781_, 5);
v___x_4825_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_varMap_4806_, v_discr_4777_);
if (!lean_is_scalar(v___x_4825_))
{
lean_object* v_val_4826_; lean_object* v___x_4828_; uint8_t v_isShared_4829_; uint8_t v_isSharedCheck_4847_; 
v_val_4826_ = lean_ctor_get(v___x_4825_, 0);
v_isSharedCheck_4847_ = !lean_is_exclusive(v___x_4825_);
if (v_isSharedCheck_4847_ == 0)
{
v___x_4828_ = v___x_4825_;
v_isShared_4829_ = v_isSharedCheck_4847_;
goto v_resetjp_4827_;
}
else
{
lean_inc(v_val_4826_);
lean_dec(v___x_4825_);
v___x_4828_ = lean_box(0);
v_isShared_4829_ = v_isSharedCheck_4847_;
goto v_resetjp_4827_;
}
v_resetjp_4827_:
{
uint8_t v_persistent_4830_; lean_object* v___x_4832_; uint8_t v_isShared_4833_; uint8_t v_isSharedCheck_4844_; 
v_persistent_4830_ = lean_ctor_get_uint8(v_val_4826_, sizeof(void*)*2 + 2);
v_isSharedCheck_4844_ = !lean_is_exclusive(v_val_4826_);
if (v_isSharedCheck_4844_ == 0)
{
lean_object* v_unused_4845_; lean_object* v_unused_4846_; 
v_unused_4845_ = lean_ctor_get(v_val_4826_, 1);
lean_dec(v_unused_4845_);
v_unused_4846_ = lean_ctor_get(v_val_4826_, 0);
lean_dec(v_unused_4846_);
v___x_4832_ = v_val_4826_;
v_isShared_4833_ = v_isSharedCheck_4844_;
goto v_resetjp_4831_;
}
else
{
lean_dec(v_val_4826_);
v___x_4832_ = lean_box(0);
v_isShared_4833_ = v_isSharedCheck_4844_;
goto v_resetjp_4831_;
}
v_resetjp_4831_:
{
uint8_t v___x_4834_; lean_object* v___x_4835_; lean_object* v___x_4836_; lean_object* v___x_4838_; 
v___x_4834_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_info_4801_);
v___x_4835_ = lean_unsigned_to_nat(1u);
v___x_4836_ = lean_nat_add(v_idx_4808_, v___x_4835_);
lean_inc_ref(v_info_4801_);
if (v_isShared_4829_ == 0)
{
lean_ctor_set(v___x_4828_, 0, v_info_4801_);
v___x_4838_ = v___x_4828_;
goto v_reusejp_4837_;
}
else
{
lean_object* v_reuseFailAlloc_4843_; 
v_reuseFailAlloc_4843_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4843_, 0, v_info_4801_);
v___x_4838_ = v_reuseFailAlloc_4843_;
goto v_reusejp_4837_;
}
v_reusejp_4837_:
{
lean_object* v___x_4840_; 
if (v_isShared_4833_ == 0)
{
lean_ctor_set(v___x_4832_, 1, v___x_4838_);
lean_ctor_set(v___x_4832_, 0, v___x_4836_);
v___x_4840_ = v___x_4832_;
goto v_reusejp_4839_;
}
else
{
lean_object* v_reuseFailAlloc_4842_; 
v_reuseFailAlloc_4842_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_4842_, 0, v___x_4836_);
lean_ctor_set(v_reuseFailAlloc_4842_, 1, v___x_4838_);
lean_ctor_set_uint8(v_reuseFailAlloc_4842_, sizeof(void*)*2 + 2, v_persistent_4830_);
v___x_4840_ = v_reuseFailAlloc_4842_;
goto v_reusejp_4839_;
}
v_reusejp_4839_:
{
lean_object* v___x_4841_; 
lean_ctor_set_uint8(v___x_4840_, sizeof(void*)*2, v___x_4834_);
lean_ctor_set_uint8(v___x_4840_, sizeof(void*)*2 + 1, v___x_4834_);
lean_inc(v_varMap_4806_);
lean_inc(v_discr_4777_);
v___x_4841_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_4777_, v___x_4840_, v_varMap_4806_);
v___y_4810_ = v___x_4841_;
goto v___jp_4809_;
}
}
}
}
}
else
{
lean_inc(v_varMap_4806_);
v___y_4810_ = v_varMap_4806_;
goto v___jp_4809_;
}
v___jp_4809_:
{
lean_object* v___x_4811_; lean_object* v___x_4812_; lean_object* v___x_4813_; lean_object* v___x_4814_; 
v___x_4811_ = lean_unsigned_to_nat(1u);
v___x_4812_ = lean_nat_add(v_idx_4808_, v___x_4811_);
lean_inc(v_jpLiveVarMap_4807_);
lean_inc(v_derivedValMap_4805_);
lean_inc(v_unconditionalBorrows_4804_);
lean_inc_ref(v_resetTargets_4803_);
v___x_4813_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4813_, 0, v_resetTargets_4803_);
lean_ctor_set(v___x_4813_, 1, v_unconditionalBorrows_4804_);
lean_ctor_set(v___x_4813_, 2, v_derivedValMap_4805_);
lean_ctor_set(v___x_4813_, 3, v___y_4810_);
lean_ctor_set(v___x_4813_, 4, v_jpLiveVarMap_4807_);
lean_ctor_set(v___x_4813_, 5, v___x_4812_);
lean_inc_ref(v_code_4802_);
v___x_4814_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(v_snd_4792_, v_code_4802_, v___x_4813_, v___y_4782_, v___y_4783_, v___y_4784_, v___y_4785_, v___y_4786_);
lean_dec_ref_known(v___x_4813_, 6);
lean_dec(v_snd_4792_);
if (lean_ptr_tag(v___x_4814_) == 0)
{
lean_object* v_a_4815_; lean_object* v___x_4816_; 
v_a_4815_ = lean_ctor_get(v___x_4814_, 0);
lean_inc(v_a_4815_);
lean_dec_ref_known(v___x_4814_, 1);
v___x_4816_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_fst_4791_, v_a_4815_);
v_a_4796_ = v___x_4816_;
goto v___jp_4795_;
}
else
{
lean_object* v_a_4817_; lean_object* v___x_4819_; uint8_t v_isShared_4820_; uint8_t v_isSharedCheck_4824_; 
lean_dec_ref_known(v_fst_4791_, 2);
lean_dec_ref(v_bs_x27_4794_);
lean_dec(v_discr_4777_);
v_a_4817_ = lean_ctor_get(v___x_4814_, 0);
v_isSharedCheck_4824_ = !lean_is_exclusive(v___x_4814_);
if (v_isSharedCheck_4824_ == 0)
{
v___x_4819_ = v___x_4814_;
v_isShared_4820_ = v_isSharedCheck_4824_;
goto v_resetjp_4818_;
}
else
{
lean_inc(v_a_4817_);
lean_dec(v___x_4814_);
v___x_4819_ = lean_box(0);
v_isShared_4820_ = v_isSharedCheck_4824_;
goto v_resetjp_4818_;
}
v_resetjp_4818_:
{
lean_object* v___x_4822_; 
if (v_isShared_4820_ == 0)
{
v___x_4822_ = v___x_4819_;
goto v_reusejp_4821_;
}
else
{
lean_object* v_reuseFailAlloc_4823_; 
v_reuseFailAlloc_4823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4823_, 0, v_a_4817_);
v___x_4822_ = v_reuseFailAlloc_4823_;
goto v_reusejp_4821_;
}
v_reusejp_4821_:
{
return v___x_4822_;
}
}
}
}
}
else
{
lean_object* v_code_4848_; lean_object* v___x_4849_; 
v_code_4848_ = lean_ctor_get(v_fst_4791_, 0);
lean_inc_ref(v_code_4848_);
v___x_4849_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(v_snd_4792_, v_code_4848_, v___y_4781_, v___y_4782_, v___y_4783_, v___y_4784_, v___y_4785_, v___y_4786_);
lean_dec(v_snd_4792_);
if (lean_ptr_tag(v___x_4849_) == 0)
{
lean_object* v_a_4850_; lean_object* v___x_4851_; 
v_a_4850_ = lean_ctor_get(v___x_4849_, 0);
lean_inc(v_a_4850_);
lean_dec_ref_known(v___x_4849_, 1);
v___x_4851_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_fst_4791_, v_a_4850_);
v_a_4796_ = v___x_4851_;
goto v___jp_4795_;
}
else
{
lean_object* v_a_4852_; lean_object* v___x_4854_; uint8_t v_isShared_4855_; uint8_t v_isSharedCheck_4859_; 
lean_dec_ref_known(v_fst_4791_, 1);
lean_dec_ref(v_bs_x27_4794_);
lean_dec(v_discr_4777_);
v_a_4852_ = lean_ctor_get(v___x_4849_, 0);
v_isSharedCheck_4859_ = !lean_is_exclusive(v___x_4849_);
if (v_isSharedCheck_4859_ == 0)
{
v___x_4854_ = v___x_4849_;
v_isShared_4855_ = v_isSharedCheck_4859_;
goto v_resetjp_4853_;
}
else
{
lean_inc(v_a_4852_);
lean_dec(v___x_4849_);
v___x_4854_ = lean_box(0);
v_isShared_4855_ = v_isSharedCheck_4859_;
goto v_resetjp_4853_;
}
v_resetjp_4853_:
{
lean_object* v___x_4857_; 
if (v_isShared_4855_ == 0)
{
v___x_4857_ = v___x_4854_;
goto v_reusejp_4856_;
}
else
{
lean_object* v_reuseFailAlloc_4858_; 
v_reuseFailAlloc_4858_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4858_, 0, v_a_4852_);
v___x_4857_ = v_reuseFailAlloc_4858_;
goto v_reusejp_4856_;
}
v_reusejp_4856_:
{
return v___x_4857_;
}
}
}
}
v___jp_4795_:
{
size_t v___x_4797_; size_t v___x_4798_; lean_object* v___x_4799_; 
v___x_4797_ = ((size_t)1ULL);
v___x_4798_ = lean_usize_add(v_i_4779_, v___x_4797_);
v___x_4799_ = lean_array_uset(v_bs_x27_4794_, v_i_4779_, v_a_4796_);
v_i_4779_ = v___x_4798_;
v_bs_4780_ = v___x_4799_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7___boxed(lean_object* v_discr_4860_, lean_object* v_sz_4861_, lean_object* v_i_4862_, lean_object* v_bs_4863_, lean_object* v___y_4864_, lean_object* v___y_4865_, lean_object* v___y_4866_, lean_object* v___y_4867_, lean_object* v___y_4868_, lean_object* v___y_4869_, lean_object* v___y_4870_){
_start:
{
size_t v_sz_boxed_4871_; size_t v_i_boxed_4872_; lean_object* v_res_4873_; 
v_sz_boxed_4871_ = lean_unbox_usize(v_sz_4861_);
lean_dec(v_sz_4861_);
v_i_boxed_4872_ = lean_unbox_usize(v_i_4862_);
lean_dec(v_i_4862_);
v_res_4873_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(v_discr_4860_, v_sz_boxed_4871_, v_i_boxed_4872_, v_bs_4863_, v___y_4864_, v___y_4865_, v___y_4866_, v___y_4867_, v___y_4868_, v___y_4869_);
lean_dec(v___y_4869_);
lean_dec_ref(v___y_4868_);
lean_dec(v___y_4867_);
lean_dec_ref(v___y_4866_);
lean_dec(v___y_4865_);
lean_dec_ref(v___y_4864_);
return v_res_4873_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1(void){
_start:
{
lean_object* v___x_4875_; lean_object* v___x_4876_; lean_object* v___x_4877_; lean_object* v___x_4878_; lean_object* v___x_4879_; lean_object* v___x_4880_; 
v___x_4875_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_4876_ = lean_unsigned_to_nat(59u);
v___x_4877_ = lean_unsigned_to_nat(655u);
v___x_4878_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__0));
v___x_4879_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_4880_ = l_mkPanicMessageWithDecl(v___x_4879_, v___x_4878_, v___x_4877_, v___x_4876_, v___x_4875_);
return v___x_4880_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(lean_object* v_code_4881_, lean_object* v_a_4882_, lean_object* v_a_4883_, lean_object* v_a_4884_, lean_object* v_a_4885_, lean_object* v_a_4886_, lean_object* v_a_4887_){
_start:
{
switch(lean_ptr_tag(v_code_4881_))
{
case 0:
{
lean_object* v_decl_4889_; lean_object* v_k_4890_; lean_object* v_fvarId_4891_; lean_object* v_type_4892_; lean_object* v_value_4893_; lean_object* v___y_4895_; 
v_decl_4889_ = lean_ctor_get(v_code_4881_, 0);
lean_inc_ref(v_decl_4889_);
v_k_4890_ = lean_ctor_get(v_code_4881_, 1);
v_fvarId_4891_ = lean_ctor_get(v_decl_4889_, 0);
v_type_4892_ = lean_ctor_get(v_decl_4889_, 2);
v_value_4893_ = lean_ctor_get(v_decl_4889_, 3);
if (lean_obj_tag(v_value_4893_) == 5)
{
lean_object* v_i_4914_; lean_object* v___x_4915_; 
v_i_4914_ = lean_ctor_get(v_value_4893_, 0);
lean_inc_ref(v_i_4914_);
v___x_4915_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4915_, 0, v_i_4914_);
v___y_4895_ = v___x_4915_;
goto v___jp_4894_;
}
else
{
lean_object* v___x_4916_; 
v___x_4916_ = lean_box(0);
v___y_4895_ = v___x_4916_;
goto v___jp_4894_;
}
v___jp_4894_:
{
lean_object* v_resetTargets_4896_; lean_object* v_unconditionalBorrows_4897_; lean_object* v_derivedValMap_4898_; lean_object* v_varMap_4899_; lean_object* v_jpLiveVarMap_4900_; lean_object* v_idx_4901_; uint8_t v___x_4902_; uint8_t v___x_4903_; uint8_t v___x_4904_; lean_object* v_varInfo_4905_; lean_object* v___x_4906_; lean_object* v___x_4907_; lean_object* v___x_4908_; lean_object* v_ctx_4909_; lean_object* v___x_4910_; lean_object* v___x_4911_; 
v_resetTargets_4896_ = lean_ctor_get(v_a_4882_, 0);
v_unconditionalBorrows_4897_ = lean_ctor_get(v_a_4882_, 1);
v_derivedValMap_4898_ = lean_ctor_get(v_a_4882_, 2);
v_varMap_4899_ = lean_ctor_get(v_a_4882_, 3);
v_jpLiveVarMap_4900_ = lean_ctor_get(v_a_4882_, 4);
v_idx_4901_ = lean_ctor_get(v_a_4882_, 5);
v___x_4902_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_4892_);
v___x_4903_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_4892_);
v___x_4904_ = l_Lean_Compiler_LCNF_LetValue_isPersistent(v_value_4893_);
lean_inc(v_idx_4901_);
v_varInfo_4905_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_varInfo_4905_, 0, v_idx_4901_);
lean_ctor_set(v_varInfo_4905_, 1, v___y_4895_);
lean_ctor_set_uint8(v_varInfo_4905_, sizeof(void*)*2, v___x_4902_);
lean_ctor_set_uint8(v_varInfo_4905_, sizeof(void*)*2 + 1, v___x_4903_);
lean_ctor_set_uint8(v_varInfo_4905_, sizeof(void*)*2 + 2, v___x_4904_);
lean_inc(v_varMap_4899_);
lean_inc(v_fvarId_4891_);
v___x_4906_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_4891_, v_varInfo_4905_, v_varMap_4899_);
v___x_4907_ = lean_unsigned_to_nat(1u);
v___x_4908_ = lean_nat_add(v_idx_4901_, v___x_4907_);
lean_inc(v_jpLiveVarMap_4900_);
lean_inc(v_derivedValMap_4898_);
lean_inc(v_unconditionalBorrows_4897_);
lean_inc_ref(v_resetTargets_4896_);
v_ctx_4909_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_ctx_4909_, 0, v_resetTargets_4896_);
lean_ctor_set(v_ctx_4909_, 1, v_unconditionalBorrows_4897_);
lean_ctor_set(v_ctx_4909_, 2, v_derivedValMap_4898_);
lean_ctor_set(v_ctx_4909_, 3, v___x_4906_);
lean_ctor_set(v_ctx_4909_, 4, v_jpLiveVarMap_4900_);
lean_ctor_set(v_ctx_4909_, 5, v___x_4908_);
lean_inc_ref(v_decl_4889_);
v___x_4910_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(v_ctx_4909_, v_decl_4889_);
lean_inc_ref(v_k_4890_);
v___x_4911_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_4890_, v___x_4910_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_, v_a_4887_);
if (lean_ptr_tag(v___x_4911_) == 0)
{
lean_object* v_a_4912_; lean_object* v___x_4913_; 
v_a_4912_ = lean_ctor_get(v___x_4911_, 0);
lean_inc(v_a_4912_);
lean_dec_ref_known(v___x_4911_, 1);
v___x_4913_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(v_code_4881_, v_decl_4889_, v_a_4912_, v___x_4910_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_, v_a_4887_);
lean_dec_ref(v___x_4910_);
return v___x_4913_;
}
else
{
lean_dec_ref(v___x_4910_);
lean_dec_ref_known(v_code_4881_, 2);
lean_dec_ref(v_decl_4889_);
return v___x_4911_;
}
}
}
case 2:
{
lean_object* v_decl_4917_; lean_object* v_k_4918_; lean_object* v_fst_4920_; lean_object* v_snd_4921_; lean_object* v_params_4970_; lean_object* v_type_4971_; lean_object* v_value_4972_; uint8_t v___x_4973_; lean_object* v___x_4974_; lean_object* v___x_4975_; uint8_t v___x_4976_; 
v_decl_4917_ = lean_ctor_get(v_code_4881_, 0);
v_k_4918_ = lean_ctor_get(v_code_4881_, 1);
v_params_4970_ = lean_ctor_get(v_decl_4917_, 2);
v_type_4971_ = lean_ctor_get(v_decl_4917_, 3);
v_value_4972_ = lean_ctor_get(v_decl_4917_, 4);
v___x_4973_ = 1;
v___x_4974_ = lean_unsigned_to_nat(0u);
v___x_4975_ = lean_array_get_size(v_params_4970_);
v___x_4976_ = lean_nat_dec_lt(v___x_4974_, v___x_4975_);
if (v___x_4976_ == 0)
{
lean_object* v___x_4977_; lean_object* v___x_4978_; lean_object* v___x_4979_; lean_object* v___x_4980_; lean_object* v___x_4981_; 
v___x_4977_ = lean_st_ref_get(v_a_4883_);
v___x_4978_ = lean_st_ref_take(v_a_4883_);
lean_dec(v___x_4978_);
v___x_4979_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_4980_ = lean_st_ref_put(v_a_4883_, v___x_4979_);
lean_inc_ref(v_value_4972_);
v___x_4981_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_value_4972_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_, v_a_4887_);
if (lean_ptr_tag(v___x_4981_) == 0)
{
lean_object* v_a_4982_; lean_object* v___x_4983_; 
v_a_4982_ = lean_ctor_get(v___x_4981_, 0);
lean_inc(v_a_4982_);
lean_dec_ref_known(v___x_4981_, 1);
v___x_4983_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_4970_, v_a_4982_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_, v_a_4887_);
if (lean_ptr_tag(v___x_4983_) == 0)
{
lean_object* v_a_4984_; lean_object* v___x_4985_; 
v_a_4984_ = lean_ctor_get(v___x_4983_, 0);
lean_inc(v_a_4984_);
lean_dec_ref_known(v___x_4983_, 1);
lean_inc_ref(v_params_4970_);
lean_inc_ref(v_type_4971_);
lean_inc_ref(v_decl_4917_);
v___x_4985_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_4973_, v_decl_4917_, v_type_4971_, v_params_4970_, v_a_4984_, v_a_4885_);
if (lean_ptr_tag(v___x_4985_) == 0)
{
lean_object* v_a_4986_; lean_object* v___x_4987_; lean_object* v___x_4988_; lean_object* v___x_4989_; 
v_a_4986_ = lean_ctor_get(v___x_4985_, 0);
lean_inc(v_a_4986_);
lean_dec_ref_known(v___x_4985_, 1);
v___x_4987_ = lean_st_ref_get(v_a_4883_);
v___x_4988_ = lean_st_ref_take(v_a_4883_);
lean_dec(v___x_4988_);
v___x_4989_ = lean_st_ref_put(v_a_4883_, v___x_4977_);
v_fst_4920_ = v_a_4986_;
v_snd_4921_ = v___x_4987_;
goto v___jp_4919_;
}
else
{
lean_object* v_a_4990_; lean_object* v___x_4992_; uint8_t v_isShared_4993_; uint8_t v_isSharedCheck_4997_; 
lean_dec(v___x_4977_);
lean_dec_ref_known(v_code_4881_, 2);
v_a_4990_ = lean_ctor_get(v___x_4985_, 0);
v_isSharedCheck_4997_ = !lean_is_exclusive(v___x_4985_);
if (v_isSharedCheck_4997_ == 0)
{
v___x_4992_ = v___x_4985_;
v_isShared_4993_ = v_isSharedCheck_4997_;
goto v_resetjp_4991_;
}
else
{
lean_inc(v_a_4990_);
lean_dec(v___x_4985_);
v___x_4992_ = lean_box(0);
v_isShared_4993_ = v_isSharedCheck_4997_;
goto v_resetjp_4991_;
}
v_resetjp_4991_:
{
lean_object* v___x_4995_; 
if (v_isShared_4993_ == 0)
{
v___x_4995_ = v___x_4992_;
goto v_reusejp_4994_;
}
else
{
lean_object* v_reuseFailAlloc_4996_; 
v_reuseFailAlloc_4996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4996_, 0, v_a_4990_);
v___x_4995_ = v_reuseFailAlloc_4996_;
goto v_reusejp_4994_;
}
v_reusejp_4994_:
{
return v___x_4995_;
}
}
}
}
else
{
lean_dec(v___x_4977_);
lean_dec_ref_known(v_code_4881_, 2);
return v___x_4983_;
}
}
else
{
lean_dec(v___x_4977_);
lean_dec_ref_known(v_code_4881_, 2);
return v___x_4981_;
}
}
else
{
size_t v___x_4998_; size_t v___x_4999_; lean_object* v___x_5000_; lean_object* v___x_5001_; lean_object* v___x_5002_; lean_object* v___x_5003_; lean_object* v___x_5004_; lean_object* v___x_5005_; 
v___x_4998_ = ((size_t)0ULL);
v___x_4999_ = lean_usize_of_nat(v___x_4975_);
lean_inc_ref(v_a_4882_);
v___x_5000_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_params_4970_, v___x_4998_, v___x_4999_, v_a_4882_);
v___x_5001_ = lean_st_ref_get(v_a_4883_);
v___x_5002_ = lean_st_ref_take(v_a_4883_);
lean_dec(v___x_5002_);
v___x_5003_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5004_ = lean_st_ref_put(v_a_4883_, v___x_5003_);
lean_inc_ref(v_value_4972_);
v___x_5005_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_value_4972_, v___x_5000_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_, v_a_4887_);
if (lean_ptr_tag(v___x_5005_) == 0)
{
lean_object* v_a_5006_; lean_object* v___x_5007_; 
v_a_5006_ = lean_ctor_get(v___x_5005_, 0);
lean_inc(v_a_5006_);
lean_dec_ref_known(v___x_5005_, 1);
v___x_5007_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_4970_, v_a_5006_, v___x_5000_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_, v_a_4887_);
lean_dec_ref(v___x_5000_);
if (lean_ptr_tag(v___x_5007_) == 0)
{
lean_object* v_a_5008_; lean_object* v___x_5009_; 
v_a_5008_ = lean_ctor_get(v___x_5007_, 0);
lean_inc(v_a_5008_);
lean_dec_ref_known(v___x_5007_, 1);
lean_inc_ref(v_params_4970_);
lean_inc_ref(v_type_4971_);
lean_inc_ref(v_decl_4917_);
v___x_5009_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_4973_, v_decl_4917_, v_type_4971_, v_params_4970_, v_a_5008_, v_a_4885_);
if (lean_ptr_tag(v___x_5009_) == 0)
{
lean_object* v_a_5010_; lean_object* v___x_5011_; lean_object* v___x_5012_; lean_object* v___x_5013_; 
v_a_5010_ = lean_ctor_get(v___x_5009_, 0);
lean_inc(v_a_5010_);
lean_dec_ref_known(v___x_5009_, 1);
v___x_5011_ = lean_st_ref_get(v_a_4883_);
v___x_5012_ = lean_st_ref_take(v_a_4883_);
lean_dec(v___x_5012_);
v___x_5013_ = lean_st_ref_put(v_a_4883_, v___x_5001_);
v_fst_4920_ = v_a_5010_;
v_snd_4921_ = v___x_5011_;
goto v___jp_4919_;
}
else
{
lean_object* v_a_5014_; lean_object* v___x_5016_; uint8_t v_isShared_5017_; uint8_t v_isSharedCheck_5021_; 
lean_dec(v___x_5001_);
lean_dec_ref_known(v_code_4881_, 2);
v_a_5014_ = lean_ctor_get(v___x_5009_, 0);
v_isSharedCheck_5021_ = !lean_is_exclusive(v___x_5009_);
if (v_isSharedCheck_5021_ == 0)
{
v___x_5016_ = v___x_5009_;
v_isShared_5017_ = v_isSharedCheck_5021_;
goto v_resetjp_5015_;
}
else
{
lean_inc(v_a_5014_);
lean_dec(v___x_5009_);
v___x_5016_ = lean_box(0);
v_isShared_5017_ = v_isSharedCheck_5021_;
goto v_resetjp_5015_;
}
v_resetjp_5015_:
{
lean_object* v___x_5019_; 
if (v_isShared_5017_ == 0)
{
v___x_5019_ = v___x_5016_;
goto v_reusejp_5018_;
}
else
{
lean_object* v_reuseFailAlloc_5020_; 
v_reuseFailAlloc_5020_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5020_, 0, v_a_5014_);
v___x_5019_ = v_reuseFailAlloc_5020_;
goto v_reusejp_5018_;
}
v_reusejp_5018_:
{
return v___x_5019_;
}
}
}
}
else
{
lean_dec(v___x_5001_);
lean_dec_ref_known(v_code_4881_, 2);
return v___x_5007_;
}
}
else
{
lean_dec(v___x_5001_);
lean_dec_ref(v___x_5000_);
lean_dec_ref_known(v_code_4881_, 2);
return v___x_5005_;
}
}
v___jp_4919_:
{
lean_object* v_fvarId_4922_; lean_object* v_resetTargets_4923_; lean_object* v_unconditionalBorrows_4924_; lean_object* v_derivedValMap_4925_; lean_object* v_varMap_4926_; lean_object* v_jpLiveVarMap_4927_; lean_object* v_idx_4928_; lean_object* v___x_4929_; lean_object* v___x_4930_; lean_object* v___x_4931_; 
v_fvarId_4922_ = lean_ctor_get(v_fst_4920_, 0);
v_resetTargets_4923_ = lean_ctor_get(v_a_4882_, 0);
v_unconditionalBorrows_4924_ = lean_ctor_get(v_a_4882_, 1);
v_derivedValMap_4925_ = lean_ctor_get(v_a_4882_, 2);
v_varMap_4926_ = lean_ctor_get(v_a_4882_, 3);
v_jpLiveVarMap_4927_ = lean_ctor_get(v_a_4882_, 4);
v_idx_4928_ = lean_ctor_get(v_a_4882_, 5);
lean_inc(v_jpLiveVarMap_4927_);
lean_inc(v_fvarId_4922_);
v___x_4929_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_4922_, v_snd_4921_, v_jpLiveVarMap_4927_);
lean_inc(v_idx_4928_);
lean_inc(v_varMap_4926_);
lean_inc(v_derivedValMap_4925_);
lean_inc(v_unconditionalBorrows_4924_);
lean_inc_ref(v_resetTargets_4923_);
v___x_4930_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4930_, 0, v_resetTargets_4923_);
lean_ctor_set(v___x_4930_, 1, v_unconditionalBorrows_4924_);
lean_ctor_set(v___x_4930_, 2, v_derivedValMap_4925_);
lean_ctor_set(v___x_4930_, 3, v_varMap_4926_);
lean_ctor_set(v___x_4930_, 4, v___x_4929_);
lean_ctor_set(v___x_4930_, 5, v_idx_4928_);
lean_inc_ref(v_k_4918_);
v___x_4931_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_4918_, v___x_4930_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_, v_a_4887_);
lean_dec_ref_known(v___x_4930_, 6);
if (lean_ptr_tag(v___x_4931_) == 0)
{
lean_object* v_a_4932_; lean_object* v___x_4934_; uint8_t v_isShared_4935_; uint8_t v_isSharedCheck_4969_; 
v_a_4932_ = lean_ctor_get(v___x_4931_, 0);
v_isSharedCheck_4969_ = !lean_is_exclusive(v___x_4931_);
if (v_isSharedCheck_4969_ == 0)
{
v___x_4934_ = v___x_4931_;
v_isShared_4935_ = v_isSharedCheck_4969_;
goto v_resetjp_4933_;
}
else
{
lean_inc(v_a_4932_);
lean_dec(v___x_4931_);
v___x_4934_ = lean_box(0);
v_isShared_4935_ = v_isSharedCheck_4969_;
goto v_resetjp_4933_;
}
v_resetjp_4933_:
{
size_t v___x_4936_; size_t v___x_4937_; uint8_t v___x_4938_; 
v___x_4936_ = lean_ptr_addr(v_k_4918_);
v___x_4937_ = lean_ptr_addr(v_a_4932_);
v___x_4938_ = lean_usize_dec_eq(v___x_4936_, v___x_4937_);
if (v___x_4938_ == 0)
{
lean_object* v___x_4940_; uint8_t v_isShared_4941_; uint8_t v_isSharedCheck_4948_; 
v_isSharedCheck_4948_ = !lean_is_exclusive(v_code_4881_);
if (v_isSharedCheck_4948_ == 0)
{
lean_object* v_unused_4949_; lean_object* v_unused_4950_; 
v_unused_4949_ = lean_ctor_get(v_code_4881_, 1);
lean_dec(v_unused_4949_);
v_unused_4950_ = lean_ctor_get(v_code_4881_, 0);
lean_dec(v_unused_4950_);
v___x_4940_ = v_code_4881_;
v_isShared_4941_ = v_isSharedCheck_4948_;
goto v_resetjp_4939_;
}
else
{
lean_dec(v_code_4881_);
v___x_4940_ = lean_box(0);
v_isShared_4941_ = v_isSharedCheck_4948_;
goto v_resetjp_4939_;
}
v_resetjp_4939_:
{
lean_object* v___x_4943_; 
if (v_isShared_4941_ == 0)
{
lean_ctor_set(v___x_4940_, 1, v_a_4932_);
lean_ctor_set(v___x_4940_, 0, v_fst_4920_);
v___x_4943_ = v___x_4940_;
goto v_reusejp_4942_;
}
else
{
lean_object* v_reuseFailAlloc_4947_; 
v_reuseFailAlloc_4947_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4947_, 0, v_fst_4920_);
lean_ctor_set(v_reuseFailAlloc_4947_, 1, v_a_4932_);
v___x_4943_ = v_reuseFailAlloc_4947_;
goto v_reusejp_4942_;
}
v_reusejp_4942_:
{
lean_object* v___x_4945_; 
if (v_isShared_4935_ == 0)
{
lean_ctor_set(v___x_4934_, 0, v___x_4943_);
v___x_4945_ = v___x_4934_;
goto v_reusejp_4944_;
}
else
{
lean_object* v_reuseFailAlloc_4946_; 
v_reuseFailAlloc_4946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4946_, 0, v___x_4943_);
v___x_4945_ = v_reuseFailAlloc_4946_;
goto v_reusejp_4944_;
}
v_reusejp_4944_:
{
return v___x_4945_;
}
}
}
}
else
{
size_t v___x_4951_; size_t v___x_4952_; uint8_t v___x_4953_; 
v___x_4951_ = lean_ptr_addr(v_decl_4917_);
v___x_4952_ = lean_ptr_addr(v_fst_4920_);
v___x_4953_ = lean_usize_dec_eq(v___x_4951_, v___x_4952_);
if (v___x_4953_ == 0)
{
lean_object* v___x_4955_; uint8_t v_isShared_4956_; uint8_t v_isSharedCheck_4963_; 
v_isSharedCheck_4963_ = !lean_is_exclusive(v_code_4881_);
if (v_isSharedCheck_4963_ == 0)
{
lean_object* v_unused_4964_; lean_object* v_unused_4965_; 
v_unused_4964_ = lean_ctor_get(v_code_4881_, 1);
lean_dec(v_unused_4964_);
v_unused_4965_ = lean_ctor_get(v_code_4881_, 0);
lean_dec(v_unused_4965_);
v___x_4955_ = v_code_4881_;
v_isShared_4956_ = v_isSharedCheck_4963_;
goto v_resetjp_4954_;
}
else
{
lean_dec(v_code_4881_);
v___x_4955_ = lean_box(0);
v_isShared_4956_ = v_isSharedCheck_4963_;
goto v_resetjp_4954_;
}
v_resetjp_4954_:
{
lean_object* v___x_4958_; 
if (v_isShared_4956_ == 0)
{
lean_ctor_set(v___x_4955_, 1, v_a_4932_);
lean_ctor_set(v___x_4955_, 0, v_fst_4920_);
v___x_4958_ = v___x_4955_;
goto v_reusejp_4957_;
}
else
{
lean_object* v_reuseFailAlloc_4962_; 
v_reuseFailAlloc_4962_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4962_, 0, v_fst_4920_);
lean_ctor_set(v_reuseFailAlloc_4962_, 1, v_a_4932_);
v___x_4958_ = v_reuseFailAlloc_4962_;
goto v_reusejp_4957_;
}
v_reusejp_4957_:
{
lean_object* v___x_4960_; 
if (v_isShared_4935_ == 0)
{
lean_ctor_set(v___x_4934_, 0, v___x_4958_);
v___x_4960_ = v___x_4934_;
goto v_reusejp_4959_;
}
else
{
lean_object* v_reuseFailAlloc_4961_; 
v_reuseFailAlloc_4961_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4961_, 0, v___x_4958_);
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
else
{
lean_object* v___x_4967_; 
lean_dec(v_a_4932_);
lean_dec_ref(v_fst_4920_);
if (v_isShared_4935_ == 0)
{
lean_ctor_set(v___x_4934_, 0, v_code_4881_);
v___x_4967_ = v___x_4934_;
goto v_reusejp_4966_;
}
else
{
lean_object* v_reuseFailAlloc_4968_; 
v_reuseFailAlloc_4968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4968_, 0, v_code_4881_);
v___x_4967_ = v_reuseFailAlloc_4968_;
goto v_reusejp_4966_;
}
v_reusejp_4966_:
{
return v___x_4967_;
}
}
}
}
}
else
{
lean_dec_ref(v_fst_4920_);
lean_dec_ref_known(v_code_4881_, 2);
return v___x_4931_;
}
}
}
case 3:
{
lean_object* v_fvarId_5022_; lean_object* v_args_5023_; lean_object* v_jpLiveVarMap_5024_; lean_object* v___x_5025_; lean_object* v___x_5026_; 
v_fvarId_5022_ = lean_ctor_get(v_code_4881_, 0);
v_args_5023_ = lean_ctor_get(v_code_4881_, 1);
lean_inc_ref(v_args_5023_);
v_jpLiveVarMap_5024_ = lean_ctor_get(v_a_4882_, 4);
v___x_5025_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(v_jpLiveVarMap_5024_, v_fvarId_5022_);
v___x_5026_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_5025_, v_a_4882_);
if (lean_ptr_tag(v___x_5026_) == 0)
{
lean_object* v_a_5027_; lean_object* v___x_5028_; lean_object* v___x_5029_; uint8_t v___x_5030_; lean_object* v___x_5031_; 
v_a_5027_ = lean_ctor_get(v___x_5026_, 0);
lean_inc(v_a_5027_);
lean_dec_ref_known(v___x_5026_, 1);
v___x_5028_ = lean_st_ref_take(v_a_4883_);
lean_dec(v___x_5028_);
v___x_5029_ = lean_st_ref_put(v_a_4883_, v_a_5027_);
v___x_5030_ = 1;
v___x_5031_ = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_5030_, v_fvarId_5022_, v_a_4885_);
if (lean_ptr_tag(v___x_5031_) == 0)
{
lean_object* v_a_5032_; lean_object* v___y_5034_; 
v_a_5032_ = lean_ctor_get(v___x_5031_, 0);
lean_inc(v_a_5032_);
lean_dec_ref_known(v___x_5031_, 1);
if (!lean_is_scalar(v_a_5032_))
{
lean_object* v_val_5057_; 
v_val_5057_ = lean_ctor_get(v_a_5032_, 0);
lean_inc(v_val_5057_);
lean_dec_ref_known(v_a_5032_, 1);
v___y_5034_ = v_val_5057_;
goto v___jp_5033_;
}
else
{
lean_object* v___x_5055_; lean_object* v___x_5056_; 
v___x_5055_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11);
v___x_5056_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5(v___x_5055_);
v___y_5034_ = v___x_5056_;
goto v___jp_5033_;
}
v___jp_5033_:
{
lean_object* v_params_5035_; lean_object* v___x_5036_; 
v_params_5035_ = lean_ctor_get(v___y_5034_, 2);
lean_inc_ref(v_params_5035_);
lean_dec_ref(v___y_5034_);
v___x_5036_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_5023_, v_params_5035_, v_code_4881_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_, v_a_4887_);
if (lean_ptr_tag(v___x_5036_) == 0)
{
lean_object* v_a_5037_; lean_object* v___x_5038_; 
v_a_5037_ = lean_ctor_get(v___x_5036_, 0);
lean_inc(v_a_5037_);
lean_dec_ref_known(v___x_5036_, 1);
v___x_5038_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_5023_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_, v_a_4887_);
lean_dec_ref(v_args_5023_);
if (lean_ptr_tag(v___x_5038_) == 0)
{
lean_object* v___x_5040_; uint8_t v_isShared_5041_; uint8_t v_isSharedCheck_5045_; 
v_isSharedCheck_5045_ = !lean_is_exclusive(v___x_5038_);
if (v_isSharedCheck_5045_ == 0)
{
lean_object* v_unused_5046_; 
v_unused_5046_ = lean_ctor_get(v___x_5038_, 0);
lean_dec(v_unused_5046_);
v___x_5040_ = v___x_5038_;
v_isShared_5041_ = v_isSharedCheck_5045_;
goto v_resetjp_5039_;
}
else
{
lean_dec(v___x_5038_);
v___x_5040_ = lean_box(0);
v_isShared_5041_ = v_isSharedCheck_5045_;
goto v_resetjp_5039_;
}
v_resetjp_5039_:
{
lean_object* v___x_5043_; 
if (v_isShared_5041_ == 0)
{
lean_ctor_set(v___x_5040_, 0, v_a_5037_);
v___x_5043_ = v___x_5040_;
goto v_reusejp_5042_;
}
else
{
lean_object* v_reuseFailAlloc_5044_; 
v_reuseFailAlloc_5044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5044_, 0, v_a_5037_);
v___x_5043_ = v_reuseFailAlloc_5044_;
goto v_reusejp_5042_;
}
v_reusejp_5042_:
{
return v___x_5043_;
}
}
}
else
{
lean_object* v_a_5047_; lean_object* v___x_5049_; uint8_t v_isShared_5050_; uint8_t v_isSharedCheck_5054_; 
lean_dec(v_a_5037_);
v_a_5047_ = lean_ctor_get(v___x_5038_, 0);
v_isSharedCheck_5054_ = !lean_is_exclusive(v___x_5038_);
if (v_isSharedCheck_5054_ == 0)
{
v___x_5049_ = v___x_5038_;
v_isShared_5050_ = v_isSharedCheck_5054_;
goto v_resetjp_5048_;
}
else
{
lean_inc(v_a_5047_);
lean_dec(v___x_5038_);
v___x_5049_ = lean_box(0);
v_isShared_5050_ = v_isSharedCheck_5054_;
goto v_resetjp_5048_;
}
v_resetjp_5048_:
{
lean_object* v___x_5052_; 
if (v_isShared_5050_ == 0)
{
v___x_5052_ = v___x_5049_;
goto v_reusejp_5051_;
}
else
{
lean_object* v_reuseFailAlloc_5053_; 
v_reuseFailAlloc_5053_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5053_, 0, v_a_5047_);
v___x_5052_ = v_reuseFailAlloc_5053_;
goto v_reusejp_5051_;
}
v_reusejp_5051_:
{
return v___x_5052_;
}
}
}
}
else
{
lean_dec_ref(v_args_5023_);
return v___x_5036_;
}
}
}
else
{
lean_object* v_a_5058_; lean_object* v___x_5060_; uint8_t v_isShared_5061_; uint8_t v_isSharedCheck_5065_; 
lean_dec_ref(v_args_5023_);
lean_dec_ref_known(v_code_4881_, 2);
v_a_5058_ = lean_ctor_get(v___x_5031_, 0);
v_isSharedCheck_5065_ = !lean_is_exclusive(v___x_5031_);
if (v_isSharedCheck_5065_ == 0)
{
v___x_5060_ = v___x_5031_;
v_isShared_5061_ = v_isSharedCheck_5065_;
goto v_resetjp_5059_;
}
else
{
lean_inc(v_a_5058_);
lean_dec(v___x_5031_);
v___x_5060_ = lean_box(0);
v_isShared_5061_ = v_isSharedCheck_5065_;
goto v_resetjp_5059_;
}
v_resetjp_5059_:
{
lean_object* v___x_5063_; 
if (v_isShared_5061_ == 0)
{
v___x_5063_ = v___x_5060_;
goto v_reusejp_5062_;
}
else
{
lean_object* v_reuseFailAlloc_5064_; 
v_reuseFailAlloc_5064_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5064_, 0, v_a_5058_);
v___x_5063_ = v_reuseFailAlloc_5064_;
goto v_reusejp_5062_;
}
v_reusejp_5062_:
{
return v___x_5063_;
}
}
}
}
else
{
lean_object* v_a_5066_; lean_object* v___x_5068_; uint8_t v_isShared_5069_; uint8_t v_isSharedCheck_5073_; 
lean_dec_ref(v_args_5023_);
lean_dec_ref_known(v_code_4881_, 2);
v_a_5066_ = lean_ctor_get(v___x_5026_, 0);
v_isSharedCheck_5073_ = !lean_is_exclusive(v___x_5026_);
if (v_isSharedCheck_5073_ == 0)
{
v___x_5068_ = v___x_5026_;
v_isShared_5069_ = v_isSharedCheck_5073_;
goto v_resetjp_5067_;
}
else
{
lean_inc(v_a_5066_);
lean_dec(v___x_5026_);
v___x_5068_ = lean_box(0);
v_isShared_5069_ = v_isSharedCheck_5073_;
goto v_resetjp_5067_;
}
v_resetjp_5067_:
{
lean_object* v___x_5071_; 
if (v_isShared_5069_ == 0)
{
v___x_5071_ = v___x_5068_;
goto v_reusejp_5070_;
}
else
{
lean_object* v_reuseFailAlloc_5072_; 
v_reuseFailAlloc_5072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5072_, 0, v_a_5066_);
v___x_5071_ = v_reuseFailAlloc_5072_;
goto v_reusejp_5070_;
}
v_reusejp_5070_:
{
return v___x_5071_;
}
}
}
}
case 4:
{
lean_object* v_cases_5074_; lean_object* v_typeName_5075_; lean_object* v_resultType_5076_; lean_object* v_discr_5077_; lean_object* v_alts_5078_; size_t v_sz_5079_; size_t v___x_5080_; lean_object* v___x_5081_; 
v_cases_5074_ = lean_ctor_get(v_code_4881_, 0);
v_typeName_5075_ = lean_ctor_get(v_cases_5074_, 0);
v_resultType_5076_ = lean_ctor_get(v_cases_5074_, 1);
v_discr_5077_ = lean_ctor_get(v_cases_5074_, 2);
v_alts_5078_ = lean_ctor_get(v_cases_5074_, 3);
v_sz_5079_ = lean_array_size(v_alts_5078_);
v___x_5080_ = ((size_t)0ULL);
lean_inc_ref(v_alts_5078_);
lean_inc_ref(v_cases_5074_);
v___x_5081_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(v_cases_5074_, v_sz_5079_, v___x_5080_, v_alts_5078_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_, v_a_4887_);
if (lean_ptr_tag(v___x_5081_) == 0)
{
lean_object* v_a_5082_; lean_object* v___y_5084_; lean_object* v___x_5129_; lean_object* v___x_5130_; lean_object* v___x_5131_; uint8_t v___x_5132_; 
v_a_5082_ = lean_ctor_get(v___x_5081_, 0);
lean_inc(v_a_5082_);
lean_dec_ref_known(v___x_5081_, 1);
v___x_5129_ = lean_unsigned_to_nat(0u);
v___x_5130_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5131_ = lean_array_get_size(v_a_5082_);
v___x_5132_ = lean_nat_dec_lt(v___x_5129_, v___x_5131_);
if (v___x_5132_ == 0)
{
v___y_5084_ = v___x_5130_;
goto v___jp_5083_;
}
else
{
size_t v___x_5133_; lean_object* v___x_5134_; 
v___x_5133_ = lean_usize_of_nat(v___x_5131_);
v___x_5134_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(v_a_5082_, v___x_5080_, v___x_5133_, v___x_5130_);
v___y_5084_ = v___x_5134_;
goto v___jp_5083_;
}
v___jp_5083_:
{
lean_object* v___x_5085_; lean_object* v___x_5086_; lean_object* v___x_5087_; 
v___x_5085_ = lean_st_ref_take(v_a_4883_);
lean_dec(v___x_5085_);
v___x_5086_ = lean_st_ref_put(v_a_4883_, v___y_5084_);
lean_inc(v_discr_5077_);
v___x_5087_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_discr_5077_, v_a_4882_, v_a_4883_);
if (lean_ptr_tag(v___x_5087_) == 0)
{
size_t v_sz_5088_; lean_object* v___x_5089_; 
lean_dec_ref_known(v___x_5087_, 1);
v_sz_5088_ = lean_array_size(v_a_5082_);
lean_inc(v_discr_5077_);
v___x_5089_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(v_discr_5077_, v_sz_5088_, v___x_5080_, v_a_5082_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_, v_a_4887_);
if (lean_ptr_tag(v___x_5089_) == 0)
{
lean_object* v_a_5090_; lean_object* v___x_5092_; uint8_t v_isShared_5093_; uint8_t v_isSharedCheck_5112_; 
v_a_5090_ = lean_ctor_get(v___x_5089_, 0);
v_isSharedCheck_5112_ = !lean_is_exclusive(v___x_5089_);
if (v_isSharedCheck_5112_ == 0)
{
v___x_5092_ = v___x_5089_;
v_isShared_5093_ = v_isSharedCheck_5112_;
goto v_resetjp_5091_;
}
else
{
lean_inc(v_a_5090_);
lean_dec(v___x_5089_);
v___x_5092_ = lean_box(0);
v_isShared_5093_ = v_isSharedCheck_5112_;
goto v_resetjp_5091_;
}
v_resetjp_5091_:
{
size_t v___x_5094_; size_t v___x_5095_; uint8_t v___x_5096_; 
v___x_5094_ = lean_ptr_addr(v_alts_5078_);
v___x_5095_ = lean_ptr_addr(v_a_5090_);
v___x_5096_ = lean_usize_dec_eq(v___x_5094_, v___x_5095_);
if (v___x_5096_ == 0)
{
lean_object* v___x_5098_; uint8_t v_isShared_5099_; uint8_t v_isSharedCheck_5107_; 
lean_inc(v_discr_5077_);
lean_inc_ref(v_resultType_5076_);
lean_inc(v_typeName_5075_);
v_isSharedCheck_5107_ = !lean_is_exclusive(v_code_4881_);
if (v_isSharedCheck_5107_ == 0)
{
lean_object* v_unused_5108_; 
v_unused_5108_ = lean_ctor_get(v_code_4881_, 0);
lean_dec(v_unused_5108_);
v___x_5098_ = v_code_4881_;
v_isShared_5099_ = v_isSharedCheck_5107_;
goto v_resetjp_5097_;
}
else
{
lean_dec(v_code_4881_);
v___x_5098_ = lean_box(0);
v_isShared_5099_ = v_isSharedCheck_5107_;
goto v_resetjp_5097_;
}
v_resetjp_5097_:
{
lean_object* v___x_5100_; lean_object* v___x_5102_; 
v___x_5100_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5100_, 0, v_typeName_5075_);
lean_ctor_set(v___x_5100_, 1, v_resultType_5076_);
lean_ctor_set(v___x_5100_, 2, v_discr_5077_);
lean_ctor_set(v___x_5100_, 3, v_a_5090_);
if (v_isShared_5099_ == 0)
{
lean_ctor_set(v___x_5098_, 0, v___x_5100_);
v___x_5102_ = v___x_5098_;
goto v_reusejp_5101_;
}
else
{
lean_object* v_reuseFailAlloc_5106_; 
v_reuseFailAlloc_5106_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5106_, 0, v___x_5100_);
v___x_5102_ = v_reuseFailAlloc_5106_;
goto v_reusejp_5101_;
}
v_reusejp_5101_:
{
lean_object* v___x_5104_; 
if (v_isShared_5093_ == 0)
{
lean_ctor_set(v___x_5092_, 0, v___x_5102_);
v___x_5104_ = v___x_5092_;
goto v_reusejp_5103_;
}
else
{
lean_object* v_reuseFailAlloc_5105_; 
v_reuseFailAlloc_5105_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5105_, 0, v___x_5102_);
v___x_5104_ = v_reuseFailAlloc_5105_;
goto v_reusejp_5103_;
}
v_reusejp_5103_:
{
return v___x_5104_;
}
}
}
}
else
{
lean_object* v___x_5110_; 
lean_dec(v_a_5090_);
if (v_isShared_5093_ == 0)
{
lean_ctor_set(v___x_5092_, 0, v_code_4881_);
v___x_5110_ = v___x_5092_;
goto v_reusejp_5109_;
}
else
{
lean_object* v_reuseFailAlloc_5111_; 
v_reuseFailAlloc_5111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5111_, 0, v_code_4881_);
v___x_5110_ = v_reuseFailAlloc_5111_;
goto v_reusejp_5109_;
}
v_reusejp_5109_:
{
return v___x_5110_;
}
}
}
}
else
{
lean_object* v_a_5113_; lean_object* v___x_5115_; uint8_t v_isShared_5116_; uint8_t v_isSharedCheck_5120_; 
lean_dec_ref_known(v_code_4881_, 1);
v_a_5113_ = lean_ctor_get(v___x_5089_, 0);
v_isSharedCheck_5120_ = !lean_is_exclusive(v___x_5089_);
if (v_isSharedCheck_5120_ == 0)
{
v___x_5115_ = v___x_5089_;
v_isShared_5116_ = v_isSharedCheck_5120_;
goto v_resetjp_5114_;
}
else
{
lean_inc(v_a_5113_);
lean_dec(v___x_5089_);
v___x_5115_ = lean_box(0);
v_isShared_5116_ = v_isSharedCheck_5120_;
goto v_resetjp_5114_;
}
v_resetjp_5114_:
{
lean_object* v___x_5118_; 
if (v_isShared_5116_ == 0)
{
v___x_5118_ = v___x_5115_;
goto v_reusejp_5117_;
}
else
{
lean_object* v_reuseFailAlloc_5119_; 
v_reuseFailAlloc_5119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5119_, 0, v_a_5113_);
v___x_5118_ = v_reuseFailAlloc_5119_;
goto v_reusejp_5117_;
}
v_reusejp_5117_:
{
return v___x_5118_;
}
}
}
}
else
{
lean_object* v_a_5121_; lean_object* v___x_5123_; uint8_t v_isShared_5124_; uint8_t v_isSharedCheck_5128_; 
lean_dec(v_a_5082_);
lean_dec_ref_known(v_code_4881_, 1);
v_a_5121_ = lean_ctor_get(v___x_5087_, 0);
v_isSharedCheck_5128_ = !lean_is_exclusive(v___x_5087_);
if (v_isSharedCheck_5128_ == 0)
{
v___x_5123_ = v___x_5087_;
v_isShared_5124_ = v_isSharedCheck_5128_;
goto v_resetjp_5122_;
}
else
{
lean_inc(v_a_5121_);
lean_dec(v___x_5087_);
v___x_5123_ = lean_box(0);
v_isShared_5124_ = v_isSharedCheck_5128_;
goto v_resetjp_5122_;
}
v_resetjp_5122_:
{
lean_object* v___x_5126_; 
if (v_isShared_5124_ == 0)
{
v___x_5126_ = v___x_5123_;
goto v_reusejp_5125_;
}
else
{
lean_object* v_reuseFailAlloc_5127_; 
v_reuseFailAlloc_5127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5127_, 0, v_a_5121_);
v___x_5126_ = v_reuseFailAlloc_5127_;
goto v_reusejp_5125_;
}
v_reusejp_5125_:
{
return v___x_5126_;
}
}
}
}
}
else
{
lean_object* v_a_5135_; lean_object* v___x_5137_; uint8_t v_isShared_5138_; uint8_t v_isSharedCheck_5142_; 
lean_dec_ref_known(v_code_4881_, 1);
v_a_5135_ = lean_ctor_get(v___x_5081_, 0);
v_isSharedCheck_5142_ = !lean_is_exclusive(v___x_5081_);
if (v_isSharedCheck_5142_ == 0)
{
v___x_5137_ = v___x_5081_;
v_isShared_5138_ = v_isSharedCheck_5142_;
goto v_resetjp_5136_;
}
else
{
lean_inc(v_a_5135_);
lean_dec(v___x_5081_);
v___x_5137_ = lean_box(0);
v_isShared_5138_ = v_isSharedCheck_5142_;
goto v_resetjp_5136_;
}
v_resetjp_5136_:
{
lean_object* v___x_5140_; 
if (v_isShared_5138_ == 0)
{
v___x_5140_ = v___x_5137_;
goto v_reusejp_5139_;
}
else
{
lean_object* v_reuseFailAlloc_5141_; 
v_reuseFailAlloc_5141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5141_, 0, v_a_5135_);
v___x_5140_ = v_reuseFailAlloc_5141_;
goto v_reusejp_5139_;
}
v_reusejp_5139_:
{
return v___x_5140_;
}
}
}
}
case 5:
{
lean_object* v_fvarId_5143_; lean_object* v___x_5144_; lean_object* v___x_5145_; 
v_fvarId_5143_ = lean_ctor_get(v_code_4881_, 0);
v___x_5144_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5145_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_5144_, v_a_4882_);
if (lean_ptr_tag(v___x_5145_) == 0)
{
lean_object* v_a_5146_; lean_object* v___x_5147_; lean_object* v___x_5148_; lean_object* v_varMap_5149_; lean_object* v___x_5150_; lean_object* v___x_5151_; 
v_a_5146_ = lean_ctor_get(v___x_5145_, 0);
lean_inc(v_a_5146_);
lean_dec_ref_known(v___x_5145_, 1);
v___x_5147_ = lean_st_ref_take(v_a_4883_);
lean_dec(v___x_5147_);
v___x_5148_ = lean_st_ref_put(v_a_4883_, v_a_5146_);
v_varMap_5149_ = lean_ctor_get(v_a_4882_, 3);
v___x_5150_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_5149_, v_fvarId_5143_);
lean_inc(v_fvarId_5143_);
v___x_5151_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_5143_, v_a_4882_, v_a_4883_);
if (lean_ptr_tag(v___x_5151_) == 0)
{
lean_object* v___x_5153_; uint8_t v_isShared_5154_; uint8_t v_isSharedCheck_5175_; 
v_isSharedCheck_5175_ = !lean_is_exclusive(v___x_5151_);
if (v_isSharedCheck_5175_ == 0)
{
lean_object* v_unused_5176_; 
v_unused_5176_ = lean_ctor_get(v___x_5151_, 0);
lean_dec(v_unused_5176_);
v___x_5153_ = v___x_5151_;
v_isShared_5154_ = v_isSharedCheck_5175_;
goto v_resetjp_5152_;
}
else
{
lean_dec(v___x_5151_);
v___x_5153_ = lean_box(0);
v_isShared_5154_ = v_isSharedCheck_5175_;
goto v_resetjp_5152_;
}
v_resetjp_5152_:
{
lean_object* v___x_5155_; uint8_t v_isPossibleRef_5156_; 
v___x_5155_ = lean_st_ref_get(v_a_4883_);
v_isPossibleRef_5156_ = lean_ctor_get_uint8(v___x_5150_, sizeof(void*)*2);
if (v_isPossibleRef_5156_ == 0)
{
lean_object* v___x_5158_; 
lean_dec(v___x_5155_);
lean_dec_ref(v___x_5150_);
if (v_isShared_5154_ == 0)
{
lean_ctor_set(v___x_5153_, 0, v_code_4881_);
v___x_5158_ = v___x_5153_;
goto v_reusejp_5157_;
}
else
{
lean_object* v_reuseFailAlloc_5159_; 
v_reuseFailAlloc_5159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5159_, 0, v_code_4881_);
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
uint8_t v_isDefiniteRef_5160_; uint8_t v_persistent_5161_; lean_object* v_borrows_5162_; uint8_t v___x_5163_; 
v_isDefiniteRef_5160_ = lean_ctor_get_uint8(v___x_5150_, sizeof(void*)*2 + 1);
v_persistent_5161_ = lean_ctor_get_uint8(v___x_5150_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_5150_);
v_borrows_5162_ = lean_ctor_get(v___x_5155_, 1);
lean_inc_ref(v_borrows_5162_);
lean_dec(v___x_5155_);
v___x_5163_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_5162_, v_fvarId_5143_);
lean_dec_ref(v_borrows_5162_);
if (v___x_5163_ == 0)
{
lean_object* v___x_5165_; 
if (v_isShared_5154_ == 0)
{
lean_ctor_set(v___x_5153_, 0, v_code_4881_);
v___x_5165_ = v___x_5153_;
goto v_reusejp_5164_;
}
else
{
lean_object* v_reuseFailAlloc_5166_; 
v_reuseFailAlloc_5166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5166_, 0, v_code_4881_);
v___x_5165_ = v_reuseFailAlloc_5166_;
goto v_reusejp_5164_;
}
v_reusejp_5164_:
{
return v___x_5165_;
}
}
else
{
lean_object* v___x_5167_; uint8_t v___y_5169_; 
lean_inc(v_fvarId_5143_);
v___x_5167_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_5160_ == 0)
{
v___y_5169_ = v___x_5163_;
goto v___jp_5168_;
}
else
{
uint8_t v___x_5174_; 
v___x_5174_ = 0;
v___y_5169_ = v___x_5174_;
goto v___jp_5168_;
}
v___jp_5168_:
{
lean_object* v___x_5170_; lean_object* v___x_5172_; 
v___x_5170_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_5170_, 0, v_fvarId_5143_);
lean_ctor_set(v___x_5170_, 1, v___x_5167_);
lean_ctor_set(v___x_5170_, 2, v_code_4881_);
lean_ctor_set_uint8(v___x_5170_, sizeof(void*)*3, v___y_5169_);
lean_ctor_set_uint8(v___x_5170_, sizeof(void*)*3 + 1, v_persistent_5161_);
if (v_isShared_5154_ == 0)
{
lean_ctor_set(v___x_5153_, 0, v___x_5170_);
v___x_5172_ = v___x_5153_;
goto v_reusejp_5171_;
}
else
{
lean_object* v_reuseFailAlloc_5173_; 
v_reuseFailAlloc_5173_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5173_, 0, v___x_5170_);
v___x_5172_ = v_reuseFailAlloc_5173_;
goto v_reusejp_5171_;
}
v_reusejp_5171_:
{
return v___x_5172_;
}
}
}
}
}
}
else
{
lean_object* v_a_5177_; lean_object* v___x_5179_; uint8_t v_isShared_5180_; uint8_t v_isSharedCheck_5184_; 
lean_dec_ref(v___x_5150_);
lean_dec_ref_known(v_code_4881_, 1);
v_a_5177_ = lean_ctor_get(v___x_5151_, 0);
v_isSharedCheck_5184_ = !lean_is_exclusive(v___x_5151_);
if (v_isSharedCheck_5184_ == 0)
{
v___x_5179_ = v___x_5151_;
v_isShared_5180_ = v_isSharedCheck_5184_;
goto v_resetjp_5178_;
}
else
{
lean_inc(v_a_5177_);
lean_dec(v___x_5151_);
v___x_5179_ = lean_box(0);
v_isShared_5180_ = v_isSharedCheck_5184_;
goto v_resetjp_5178_;
}
v_resetjp_5178_:
{
lean_object* v___x_5182_; 
if (v_isShared_5180_ == 0)
{
v___x_5182_ = v___x_5179_;
goto v_reusejp_5181_;
}
else
{
lean_object* v_reuseFailAlloc_5183_; 
v_reuseFailAlloc_5183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5183_, 0, v_a_5177_);
v___x_5182_ = v_reuseFailAlloc_5183_;
goto v_reusejp_5181_;
}
v_reusejp_5181_:
{
return v___x_5182_;
}
}
}
}
else
{
lean_object* v_a_5185_; lean_object* v___x_5187_; uint8_t v_isShared_5188_; uint8_t v_isSharedCheck_5192_; 
lean_dec_ref_known(v_code_4881_, 1);
v_a_5185_ = lean_ctor_get(v___x_5145_, 0);
v_isSharedCheck_5192_ = !lean_is_exclusive(v___x_5145_);
if (v_isSharedCheck_5192_ == 0)
{
v___x_5187_ = v___x_5145_;
v_isShared_5188_ = v_isSharedCheck_5192_;
goto v_resetjp_5186_;
}
else
{
lean_inc(v_a_5185_);
lean_dec(v___x_5145_);
v___x_5187_ = lean_box(0);
v_isShared_5188_ = v_isSharedCheck_5192_;
goto v_resetjp_5186_;
}
v_resetjp_5186_:
{
lean_object* v___x_5190_; 
if (v_isShared_5188_ == 0)
{
v___x_5190_ = v___x_5187_;
goto v_reusejp_5189_;
}
else
{
lean_object* v_reuseFailAlloc_5191_; 
v_reuseFailAlloc_5191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5191_, 0, v_a_5185_);
v___x_5190_ = v_reuseFailAlloc_5191_;
goto v_reusejp_5189_;
}
v_reusejp_5189_:
{
return v___x_5190_;
}
}
}
}
case 6:
{
lean_object* v___x_5193_; lean_object* v___x_5194_; 
v___x_5193_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5194_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_5193_, v_a_4882_);
if (lean_ptr_tag(v___x_5194_) == 0)
{
lean_object* v_a_5195_; lean_object* v___x_5197_; uint8_t v_isShared_5198_; uint8_t v_isSharedCheck_5204_; 
v_a_5195_ = lean_ctor_get(v___x_5194_, 0);
v_isSharedCheck_5204_ = !lean_is_exclusive(v___x_5194_);
if (v_isSharedCheck_5204_ == 0)
{
v___x_5197_ = v___x_5194_;
v_isShared_5198_ = v_isSharedCheck_5204_;
goto v_resetjp_5196_;
}
else
{
lean_inc(v_a_5195_);
lean_dec(v___x_5194_);
v___x_5197_ = lean_box(0);
v_isShared_5198_ = v_isSharedCheck_5204_;
goto v_resetjp_5196_;
}
v_resetjp_5196_:
{
lean_object* v___x_5199_; lean_object* v___x_5200_; lean_object* v___x_5202_; 
v___x_5199_ = lean_st_ref_take(v_a_4883_);
lean_dec(v___x_5199_);
v___x_5200_ = lean_st_ref_put(v_a_4883_, v_a_5195_);
if (v_isShared_5198_ == 0)
{
lean_ctor_set(v___x_5197_, 0, v_code_4881_);
v___x_5202_ = v___x_5197_;
goto v_reusejp_5201_;
}
else
{
lean_object* v_reuseFailAlloc_5203_; 
v_reuseFailAlloc_5203_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5203_, 0, v_code_4881_);
v___x_5202_ = v_reuseFailAlloc_5203_;
goto v_reusejp_5201_;
}
v_reusejp_5201_:
{
return v___x_5202_;
}
}
}
else
{
lean_object* v_a_5205_; lean_object* v___x_5207_; uint8_t v_isShared_5208_; uint8_t v_isSharedCheck_5212_; 
lean_dec_ref_known(v_code_4881_, 1);
v_a_5205_ = lean_ctor_get(v___x_5194_, 0);
v_isSharedCheck_5212_ = !lean_is_exclusive(v___x_5194_);
if (v_isSharedCheck_5212_ == 0)
{
v___x_5207_ = v___x_5194_;
v_isShared_5208_ = v_isSharedCheck_5212_;
goto v_resetjp_5206_;
}
else
{
lean_inc(v_a_5205_);
lean_dec(v___x_5194_);
v___x_5207_ = lean_box(0);
v_isShared_5208_ = v_isSharedCheck_5212_;
goto v_resetjp_5206_;
}
v_resetjp_5206_:
{
lean_object* v___x_5210_; 
if (v_isShared_5208_ == 0)
{
v___x_5210_ = v___x_5207_;
goto v_reusejp_5209_;
}
else
{
lean_object* v_reuseFailAlloc_5211_; 
v_reuseFailAlloc_5211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5211_, 0, v_a_5205_);
v___x_5210_ = v_reuseFailAlloc_5211_;
goto v_reusejp_5209_;
}
v_reusejp_5209_:
{
return v___x_5210_;
}
}
}
}
case 8:
{
lean_object* v_fvarId_5213_; lean_object* v_i_5214_; lean_object* v_y_5215_; lean_object* v_k_5216_; lean_object* v___x_5217_; 
v_fvarId_5213_ = lean_ctor_get(v_code_4881_, 0);
v_i_5214_ = lean_ctor_get(v_code_4881_, 1);
v_y_5215_ = lean_ctor_get(v_code_4881_, 2);
v_k_5216_ = lean_ctor_get(v_code_4881_, 3);
lean_inc_ref(v_k_5216_);
v___x_5217_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_5216_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_, v_a_4887_);
if (lean_ptr_tag(v___x_5217_) == 0)
{
lean_object* v_a_5218_; lean_object* v___x_5219_; 
v_a_5218_ = lean_ctor_get(v___x_5217_, 0);
lean_inc(v_a_5218_);
lean_dec_ref_known(v___x_5217_, 1);
lean_inc(v_fvarId_5213_);
v___x_5219_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_5213_, v_a_4882_, v_a_4883_);
if (lean_ptr_tag(v___x_5219_) == 0)
{
lean_object* v___x_5221_; uint8_t v_isShared_5222_; uint8_t v_isSharedCheck_5243_; 
v_isSharedCheck_5243_ = !lean_is_exclusive(v___x_5219_);
if (v_isSharedCheck_5243_ == 0)
{
lean_object* v_unused_5244_; 
v_unused_5244_ = lean_ctor_get(v___x_5219_, 0);
lean_dec(v_unused_5244_);
v___x_5221_ = v___x_5219_;
v_isShared_5222_ = v_isSharedCheck_5243_;
goto v_resetjp_5220_;
}
else
{
lean_dec(v___x_5219_);
v___x_5221_ = lean_box(0);
v_isShared_5222_ = v_isSharedCheck_5243_;
goto v_resetjp_5220_;
}
v_resetjp_5220_:
{
size_t v___x_5223_; size_t v___x_5224_; uint8_t v___x_5225_; 
v___x_5223_ = lean_ptr_addr(v_k_5216_);
v___x_5224_ = lean_ptr_addr(v_a_5218_);
v___x_5225_ = lean_usize_dec_eq(v___x_5223_, v___x_5224_);
if (v___x_5225_ == 0)
{
lean_object* v___x_5227_; uint8_t v_isShared_5228_; uint8_t v_isSharedCheck_5235_; 
lean_inc(v_y_5215_);
lean_inc(v_i_5214_);
lean_inc(v_fvarId_5213_);
v_isSharedCheck_5235_ = !lean_is_exclusive(v_code_4881_);
if (v_isSharedCheck_5235_ == 0)
{
lean_object* v_unused_5236_; lean_object* v_unused_5237_; lean_object* v_unused_5238_; lean_object* v_unused_5239_; 
v_unused_5236_ = lean_ctor_get(v_code_4881_, 3);
lean_dec(v_unused_5236_);
v_unused_5237_ = lean_ctor_get(v_code_4881_, 2);
lean_dec(v_unused_5237_);
v_unused_5238_ = lean_ctor_get(v_code_4881_, 1);
lean_dec(v_unused_5238_);
v_unused_5239_ = lean_ctor_get(v_code_4881_, 0);
lean_dec(v_unused_5239_);
v___x_5227_ = v_code_4881_;
v_isShared_5228_ = v_isSharedCheck_5235_;
goto v_resetjp_5226_;
}
else
{
lean_dec(v_code_4881_);
v___x_5227_ = lean_box(0);
v_isShared_5228_ = v_isSharedCheck_5235_;
goto v_resetjp_5226_;
}
v_resetjp_5226_:
{
lean_object* v___x_5230_; 
if (v_isShared_5228_ == 0)
{
lean_ctor_set(v___x_5227_, 3, v_a_5218_);
v___x_5230_ = v___x_5227_;
goto v_reusejp_5229_;
}
else
{
lean_object* v_reuseFailAlloc_5234_; 
v_reuseFailAlloc_5234_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5234_, 0, v_fvarId_5213_);
lean_ctor_set(v_reuseFailAlloc_5234_, 1, v_i_5214_);
lean_ctor_set(v_reuseFailAlloc_5234_, 2, v_y_5215_);
lean_ctor_set(v_reuseFailAlloc_5234_, 3, v_a_5218_);
v___x_5230_ = v_reuseFailAlloc_5234_;
goto v_reusejp_5229_;
}
v_reusejp_5229_:
{
lean_object* v___x_5232_; 
if (v_isShared_5222_ == 0)
{
lean_ctor_set(v___x_5221_, 0, v___x_5230_);
v___x_5232_ = v___x_5221_;
goto v_reusejp_5231_;
}
else
{
lean_object* v_reuseFailAlloc_5233_; 
v_reuseFailAlloc_5233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5233_, 0, v___x_5230_);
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
lean_object* v___x_5241_; 
lean_dec(v_a_5218_);
if (v_isShared_5222_ == 0)
{
lean_ctor_set(v___x_5221_, 0, v_code_4881_);
v___x_5241_ = v___x_5221_;
goto v_reusejp_5240_;
}
else
{
lean_object* v_reuseFailAlloc_5242_; 
v_reuseFailAlloc_5242_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5242_, 0, v_code_4881_);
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
lean_object* v_a_5245_; lean_object* v___x_5247_; uint8_t v_isShared_5248_; uint8_t v_isSharedCheck_5252_; 
lean_dec(v_a_5218_);
lean_dec_ref_known(v_code_4881_, 4);
v_a_5245_ = lean_ctor_get(v___x_5219_, 0);
v_isSharedCheck_5252_ = !lean_is_exclusive(v___x_5219_);
if (v_isSharedCheck_5252_ == 0)
{
v___x_5247_ = v___x_5219_;
v_isShared_5248_ = v_isSharedCheck_5252_;
goto v_resetjp_5246_;
}
else
{
lean_inc(v_a_5245_);
lean_dec(v___x_5219_);
v___x_5247_ = lean_box(0);
v_isShared_5248_ = v_isSharedCheck_5252_;
goto v_resetjp_5246_;
}
v_resetjp_5246_:
{
lean_object* v___x_5250_; 
if (v_isShared_5248_ == 0)
{
v___x_5250_ = v___x_5247_;
goto v_reusejp_5249_;
}
else
{
lean_object* v_reuseFailAlloc_5251_; 
v_reuseFailAlloc_5251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5251_, 0, v_a_5245_);
v___x_5250_ = v_reuseFailAlloc_5251_;
goto v_reusejp_5249_;
}
v_reusejp_5249_:
{
return v___x_5250_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_4881_, 4);
return v___x_5217_;
}
}
case 9:
{
lean_object* v_fvarId_5253_; lean_object* v_i_5254_; lean_object* v_offset_5255_; lean_object* v_y_5256_; lean_object* v_ty_5257_; lean_object* v_k_5258_; lean_object* v___x_5259_; 
v_fvarId_5253_ = lean_ctor_get(v_code_4881_, 0);
v_i_5254_ = lean_ctor_get(v_code_4881_, 1);
v_offset_5255_ = lean_ctor_get(v_code_4881_, 2);
v_y_5256_ = lean_ctor_get(v_code_4881_, 3);
v_ty_5257_ = lean_ctor_get(v_code_4881_, 4);
v_k_5258_ = lean_ctor_get(v_code_4881_, 5);
lean_inc_ref(v_k_5258_);
v___x_5259_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_5258_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_, v_a_4887_);
if (lean_ptr_tag(v___x_5259_) == 0)
{
lean_object* v_a_5260_; lean_object* v___x_5261_; 
v_a_5260_ = lean_ctor_get(v___x_5259_, 0);
lean_inc(v_a_5260_);
lean_dec_ref_known(v___x_5259_, 1);
lean_inc(v_fvarId_5253_);
v___x_5261_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_5253_, v_a_4882_, v_a_4883_);
if (lean_ptr_tag(v___x_5261_) == 0)
{
lean_object* v___x_5263_; uint8_t v_isShared_5264_; uint8_t v_isSharedCheck_5287_; 
v_isSharedCheck_5287_ = !lean_is_exclusive(v___x_5261_);
if (v_isSharedCheck_5287_ == 0)
{
lean_object* v_unused_5288_; 
v_unused_5288_ = lean_ctor_get(v___x_5261_, 0);
lean_dec(v_unused_5288_);
v___x_5263_ = v___x_5261_;
v_isShared_5264_ = v_isSharedCheck_5287_;
goto v_resetjp_5262_;
}
else
{
lean_dec(v___x_5261_);
v___x_5263_ = lean_box(0);
v_isShared_5264_ = v_isSharedCheck_5287_;
goto v_resetjp_5262_;
}
v_resetjp_5262_:
{
size_t v___x_5265_; size_t v___x_5266_; uint8_t v___x_5267_; 
v___x_5265_ = lean_ptr_addr(v_k_5258_);
v___x_5266_ = lean_ptr_addr(v_a_5260_);
v___x_5267_ = lean_usize_dec_eq(v___x_5265_, v___x_5266_);
if (v___x_5267_ == 0)
{
lean_object* v___x_5269_; uint8_t v_isShared_5270_; uint8_t v_isSharedCheck_5277_; 
lean_inc_ref(v_ty_5257_);
lean_inc(v_y_5256_);
lean_inc(v_offset_5255_);
lean_inc(v_i_5254_);
lean_inc(v_fvarId_5253_);
v_isSharedCheck_5277_ = !lean_is_exclusive(v_code_4881_);
if (v_isSharedCheck_5277_ == 0)
{
lean_object* v_unused_5278_; lean_object* v_unused_5279_; lean_object* v_unused_5280_; lean_object* v_unused_5281_; lean_object* v_unused_5282_; lean_object* v_unused_5283_; 
v_unused_5278_ = lean_ctor_get(v_code_4881_, 5);
lean_dec(v_unused_5278_);
v_unused_5279_ = lean_ctor_get(v_code_4881_, 4);
lean_dec(v_unused_5279_);
v_unused_5280_ = lean_ctor_get(v_code_4881_, 3);
lean_dec(v_unused_5280_);
v_unused_5281_ = lean_ctor_get(v_code_4881_, 2);
lean_dec(v_unused_5281_);
v_unused_5282_ = lean_ctor_get(v_code_4881_, 1);
lean_dec(v_unused_5282_);
v_unused_5283_ = lean_ctor_get(v_code_4881_, 0);
lean_dec(v_unused_5283_);
v___x_5269_ = v_code_4881_;
v_isShared_5270_ = v_isSharedCheck_5277_;
goto v_resetjp_5268_;
}
else
{
lean_dec(v_code_4881_);
v___x_5269_ = lean_box(0);
v_isShared_5270_ = v_isSharedCheck_5277_;
goto v_resetjp_5268_;
}
v_resetjp_5268_:
{
lean_object* v___x_5272_; 
if (v_isShared_5270_ == 0)
{
lean_ctor_set(v___x_5269_, 5, v_a_5260_);
v___x_5272_ = v___x_5269_;
goto v_reusejp_5271_;
}
else
{
lean_object* v_reuseFailAlloc_5276_; 
v_reuseFailAlloc_5276_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5276_, 0, v_fvarId_5253_);
lean_ctor_set(v_reuseFailAlloc_5276_, 1, v_i_5254_);
lean_ctor_set(v_reuseFailAlloc_5276_, 2, v_offset_5255_);
lean_ctor_set(v_reuseFailAlloc_5276_, 3, v_y_5256_);
lean_ctor_set(v_reuseFailAlloc_5276_, 4, v_ty_5257_);
lean_ctor_set(v_reuseFailAlloc_5276_, 5, v_a_5260_);
v___x_5272_ = v_reuseFailAlloc_5276_;
goto v_reusejp_5271_;
}
v_reusejp_5271_:
{
lean_object* v___x_5274_; 
if (v_isShared_5264_ == 0)
{
lean_ctor_set(v___x_5263_, 0, v___x_5272_);
v___x_5274_ = v___x_5263_;
goto v_reusejp_5273_;
}
else
{
lean_object* v_reuseFailAlloc_5275_; 
v_reuseFailAlloc_5275_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5275_, 0, v___x_5272_);
v___x_5274_ = v_reuseFailAlloc_5275_;
goto v_reusejp_5273_;
}
v_reusejp_5273_:
{
return v___x_5274_;
}
}
}
}
else
{
lean_object* v___x_5285_; 
lean_dec(v_a_5260_);
if (v_isShared_5264_ == 0)
{
lean_ctor_set(v___x_5263_, 0, v_code_4881_);
v___x_5285_ = v___x_5263_;
goto v_reusejp_5284_;
}
else
{
lean_object* v_reuseFailAlloc_5286_; 
v_reuseFailAlloc_5286_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5286_, 0, v_code_4881_);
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
lean_object* v_a_5289_; lean_object* v___x_5291_; uint8_t v_isShared_5292_; uint8_t v_isSharedCheck_5296_; 
lean_dec(v_a_5260_);
lean_dec_ref_known(v_code_4881_, 6);
v_a_5289_ = lean_ctor_get(v___x_5261_, 0);
v_isSharedCheck_5296_ = !lean_is_exclusive(v___x_5261_);
if (v_isSharedCheck_5296_ == 0)
{
v___x_5291_ = v___x_5261_;
v_isShared_5292_ = v_isSharedCheck_5296_;
goto v_resetjp_5290_;
}
else
{
lean_inc(v_a_5289_);
lean_dec(v___x_5261_);
v___x_5291_ = lean_box(0);
v_isShared_5292_ = v_isSharedCheck_5296_;
goto v_resetjp_5290_;
}
v_resetjp_5290_:
{
lean_object* v___x_5294_; 
if (v_isShared_5292_ == 0)
{
v___x_5294_ = v___x_5291_;
goto v_reusejp_5293_;
}
else
{
lean_object* v_reuseFailAlloc_5295_; 
v_reuseFailAlloc_5295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5295_, 0, v_a_5289_);
v___x_5294_ = v_reuseFailAlloc_5295_;
goto v_reusejp_5293_;
}
v_reusejp_5293_:
{
return v___x_5294_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_4881_, 6);
return v___x_5259_;
}
}
default: 
{
lean_object* v___x_5297_; lean_object* v___x_5298_; 
lean_dec_ref(v_code_4881_);
v___x_5297_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1);
v___x_5298_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(v___x_5297_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_, v_a_4887_);
return v___x_5298_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(lean_object* v_cases_5299_, size_t v_sz_5300_, size_t v_i_5301_, lean_object* v_bs_5302_, lean_object* v___y_5303_, lean_object* v___y_5304_, lean_object* v___y_5305_, lean_object* v___y_5306_, lean_object* v___y_5307_, lean_object* v___y_5308_){
_start:
{
uint8_t v___x_5310_; 
v___x_5310_ = lean_usize_dec_lt(v_i_5301_, v_sz_5300_);
if (v___x_5310_ == 0)
{
lean_object* v___x_5311_; 
lean_dec_ref(v_cases_5299_);
v___x_5311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5311_, 0, v_bs_5302_);
return v___x_5311_;
}
else
{
lean_object* v_v_5312_; lean_object* v___x_5313_; lean_object* v_bs_x27_5314_; lean_object* v___x_5315_; lean_object* v_a_5317_; lean_object* v___x_5326_; lean_object* v___x_5327_; lean_object* v___x_5328_; 
v_v_5312_ = lean_array_uget(v_bs_5302_, v_i_5301_);
v___x_5313_ = lean_unsigned_to_nat(0u);
v_bs_x27_5314_ = lean_array_uset(v_bs_5302_, v_i_5301_, v___x_5313_);
v___x_5315_ = lean_st_ref_get(v___y_5304_);
v___x_5326_ = lean_st_ref_take(v___y_5304_);
lean_dec(v___x_5326_);
v___x_5327_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5328_ = lean_st_ref_put(v___y_5304_, v___x_5327_);
if (lean_obj_tag(v_v_5312_) == 1)
{
lean_object* v_info_5329_; lean_object* v_code_5330_; lean_object* v_discr_5331_; lean_object* v_resetTargets_5332_; lean_object* v_unconditionalBorrows_5333_; lean_object* v_derivedValMap_5334_; lean_object* v_varMap_5335_; lean_object* v_jpLiveVarMap_5336_; lean_object* v_idx_5337_; lean_object* v___y_5339_; lean_object* v___x_5354_; 
v_info_5329_ = lean_ctor_get(v_v_5312_, 0);
v_code_5330_ = lean_ctor_get(v_v_5312_, 1);
v_discr_5331_ = lean_ctor_get(v_cases_5299_, 2);
v_resetTargets_5332_ = lean_ctor_get(v___y_5303_, 0);
v_unconditionalBorrows_5333_ = lean_ctor_get(v___y_5303_, 1);
v_derivedValMap_5334_ = lean_ctor_get(v___y_5303_, 2);
v_varMap_5335_ = lean_ctor_get(v___y_5303_, 3);
v_jpLiveVarMap_5336_ = lean_ctor_get(v___y_5303_, 4);
v_idx_5337_ = lean_ctor_get(v___y_5303_, 5);
v___x_5354_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_varMap_5335_, v_discr_5331_);
if (!lean_is_scalar(v___x_5354_))
{
lean_object* v_val_5355_; lean_object* v___x_5357_; uint8_t v_isShared_5358_; uint8_t v_isSharedCheck_5376_; 
v_val_5355_ = lean_ctor_get(v___x_5354_, 0);
v_isSharedCheck_5376_ = !lean_is_exclusive(v___x_5354_);
if (v_isSharedCheck_5376_ == 0)
{
v___x_5357_ = v___x_5354_;
v_isShared_5358_ = v_isSharedCheck_5376_;
goto v_resetjp_5356_;
}
else
{
lean_inc(v_val_5355_);
lean_dec(v___x_5354_);
v___x_5357_ = lean_box(0);
v_isShared_5358_ = v_isSharedCheck_5376_;
goto v_resetjp_5356_;
}
v_resetjp_5356_:
{
uint8_t v_persistent_5359_; lean_object* v___x_5361_; uint8_t v_isShared_5362_; uint8_t v_isSharedCheck_5373_; 
v_persistent_5359_ = lean_ctor_get_uint8(v_val_5355_, sizeof(void*)*2 + 2);
v_isSharedCheck_5373_ = !lean_is_exclusive(v_val_5355_);
if (v_isSharedCheck_5373_ == 0)
{
lean_object* v_unused_5374_; lean_object* v_unused_5375_; 
v_unused_5374_ = lean_ctor_get(v_val_5355_, 1);
lean_dec(v_unused_5374_);
v_unused_5375_ = lean_ctor_get(v_val_5355_, 0);
lean_dec(v_unused_5375_);
v___x_5361_ = v_val_5355_;
v_isShared_5362_ = v_isSharedCheck_5373_;
goto v_resetjp_5360_;
}
else
{
lean_dec(v_val_5355_);
v___x_5361_ = lean_box(0);
v_isShared_5362_ = v_isSharedCheck_5373_;
goto v_resetjp_5360_;
}
v_resetjp_5360_:
{
uint8_t v___x_5363_; lean_object* v___x_5364_; lean_object* v___x_5365_; lean_object* v___x_5367_; 
v___x_5363_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_info_5329_);
v___x_5364_ = lean_unsigned_to_nat(1u);
v___x_5365_ = lean_nat_add(v_idx_5337_, v___x_5364_);
lean_inc_ref(v_info_5329_);
if (v_isShared_5358_ == 0)
{
lean_ctor_set(v___x_5357_, 0, v_info_5329_);
v___x_5367_ = v___x_5357_;
goto v_reusejp_5366_;
}
else
{
lean_object* v_reuseFailAlloc_5372_; 
v_reuseFailAlloc_5372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5372_, 0, v_info_5329_);
v___x_5367_ = v_reuseFailAlloc_5372_;
goto v_reusejp_5366_;
}
v_reusejp_5366_:
{
lean_object* v___x_5369_; 
if (v_isShared_5362_ == 0)
{
lean_ctor_set(v___x_5361_, 1, v___x_5367_);
lean_ctor_set(v___x_5361_, 0, v___x_5365_);
v___x_5369_ = v___x_5361_;
goto v_reusejp_5368_;
}
else
{
lean_object* v_reuseFailAlloc_5371_; 
v_reuseFailAlloc_5371_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_5371_, 0, v___x_5365_);
lean_ctor_set(v_reuseFailAlloc_5371_, 1, v___x_5367_);
lean_ctor_set_uint8(v_reuseFailAlloc_5371_, sizeof(void*)*2 + 2, v_persistent_5359_);
v___x_5369_ = v_reuseFailAlloc_5371_;
goto v_reusejp_5368_;
}
v_reusejp_5368_:
{
lean_object* v___x_5370_; 
lean_ctor_set_uint8(v___x_5369_, sizeof(void*)*2, v___x_5363_);
lean_ctor_set_uint8(v___x_5369_, sizeof(void*)*2 + 1, v___x_5363_);
lean_inc(v_varMap_5335_);
lean_inc(v_discr_5331_);
v___x_5370_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_5331_, v___x_5369_, v_varMap_5335_);
v___y_5339_ = v___x_5370_;
goto v___jp_5338_;
}
}
}
}
}
else
{
lean_inc(v_varMap_5335_);
v___y_5339_ = v_varMap_5335_;
goto v___jp_5338_;
}
v___jp_5338_:
{
lean_object* v___x_5340_; lean_object* v___x_5341_; lean_object* v___x_5342_; lean_object* v___x_5343_; 
v___x_5340_ = lean_unsigned_to_nat(1u);
v___x_5341_ = lean_nat_add(v_idx_5337_, v___x_5340_);
lean_inc(v_jpLiveVarMap_5336_);
lean_inc(v_derivedValMap_5334_);
lean_inc(v_unconditionalBorrows_5333_);
lean_inc_ref(v_resetTargets_5332_);
v___x_5342_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5342_, 0, v_resetTargets_5332_);
lean_ctor_set(v___x_5342_, 1, v_unconditionalBorrows_5333_);
lean_ctor_set(v___x_5342_, 2, v_derivedValMap_5334_);
lean_ctor_set(v___x_5342_, 3, v___y_5339_);
lean_ctor_set(v___x_5342_, 4, v_jpLiveVarMap_5336_);
lean_ctor_set(v___x_5342_, 5, v___x_5341_);
lean_inc_ref(v_code_5330_);
v___x_5343_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5330_, v___x_5342_, v___y_5304_, v___y_5305_, v___y_5306_, v___y_5307_, v___y_5308_);
lean_dec_ref_known(v___x_5342_, 6);
if (lean_ptr_tag(v___x_5343_) == 0)
{
lean_object* v_a_5344_; lean_object* v___x_5345_; 
v_a_5344_ = lean_ctor_get(v___x_5343_, 0);
lean_inc(v_a_5344_);
lean_dec_ref_known(v___x_5343_, 1);
v___x_5345_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_5312_, v_a_5344_);
v_a_5317_ = v___x_5345_;
goto v___jp_5316_;
}
else
{
lean_object* v_a_5346_; lean_object* v___x_5348_; uint8_t v_isShared_5349_; uint8_t v_isSharedCheck_5353_; 
lean_dec_ref_known(v_v_5312_, 2);
lean_dec(v___x_5315_);
lean_dec_ref(v_bs_x27_5314_);
lean_dec_ref(v_cases_5299_);
v_a_5346_ = lean_ctor_get(v___x_5343_, 0);
v_isSharedCheck_5353_ = !lean_is_exclusive(v___x_5343_);
if (v_isSharedCheck_5353_ == 0)
{
v___x_5348_ = v___x_5343_;
v_isShared_5349_ = v_isSharedCheck_5353_;
goto v_resetjp_5347_;
}
else
{
lean_inc(v_a_5346_);
lean_dec(v___x_5343_);
v___x_5348_ = lean_box(0);
v_isShared_5349_ = v_isSharedCheck_5353_;
goto v_resetjp_5347_;
}
v_resetjp_5347_:
{
lean_object* v___x_5351_; 
if (v_isShared_5349_ == 0)
{
v___x_5351_ = v___x_5348_;
goto v_reusejp_5350_;
}
else
{
lean_object* v_reuseFailAlloc_5352_; 
v_reuseFailAlloc_5352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5352_, 0, v_a_5346_);
v___x_5351_ = v_reuseFailAlloc_5352_;
goto v_reusejp_5350_;
}
v_reusejp_5350_:
{
return v___x_5351_;
}
}
}
}
}
else
{
lean_object* v_code_5377_; lean_object* v___x_5378_; 
v_code_5377_ = lean_ctor_get(v_v_5312_, 0);
lean_inc_ref(v_code_5377_);
v___x_5378_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5377_, v___y_5303_, v___y_5304_, v___y_5305_, v___y_5306_, v___y_5307_, v___y_5308_);
if (lean_ptr_tag(v___x_5378_) == 0)
{
lean_object* v_a_5379_; lean_object* v___x_5380_; 
v_a_5379_ = lean_ctor_get(v___x_5378_, 0);
lean_inc(v_a_5379_);
lean_dec_ref_known(v___x_5378_, 1);
v___x_5380_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_5312_, v_a_5379_);
v_a_5317_ = v___x_5380_;
goto v___jp_5316_;
}
else
{
lean_object* v_a_5381_; lean_object* v___x_5383_; uint8_t v_isShared_5384_; uint8_t v_isSharedCheck_5388_; 
lean_dec_ref_known(v_v_5312_, 1);
lean_dec(v___x_5315_);
lean_dec_ref(v_bs_x27_5314_);
lean_dec_ref(v_cases_5299_);
v_a_5381_ = lean_ctor_get(v___x_5378_, 0);
v_isSharedCheck_5388_ = !lean_is_exclusive(v___x_5378_);
if (v_isSharedCheck_5388_ == 0)
{
v___x_5383_ = v___x_5378_;
v_isShared_5384_ = v_isSharedCheck_5388_;
goto v_resetjp_5382_;
}
else
{
lean_inc(v_a_5381_);
lean_dec(v___x_5378_);
v___x_5383_ = lean_box(0);
v_isShared_5384_ = v_isSharedCheck_5388_;
goto v_resetjp_5382_;
}
v_resetjp_5382_:
{
lean_object* v___x_5386_; 
if (v_isShared_5384_ == 0)
{
v___x_5386_ = v___x_5383_;
goto v_reusejp_5385_;
}
else
{
lean_object* v_reuseFailAlloc_5387_; 
v_reuseFailAlloc_5387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5387_, 0, v_a_5381_);
v___x_5386_ = v_reuseFailAlloc_5387_;
goto v_reusejp_5385_;
}
v_reusejp_5385_:
{
return v___x_5386_;
}
}
}
}
v___jp_5316_:
{
lean_object* v___x_5318_; lean_object* v___x_5319_; lean_object* v___x_5320_; lean_object* v___x_5321_; size_t v___x_5322_; size_t v___x_5323_; lean_object* v___x_5324_; 
v___x_5318_ = lean_st_ref_get(v___y_5304_);
v___x_5319_ = lean_st_ref_take(v___y_5304_);
lean_dec(v___x_5319_);
v___x_5320_ = lean_st_ref_put(v___y_5304_, v___x_5315_);
v___x_5321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5321_, 0, v_a_5317_);
lean_ctor_set(v___x_5321_, 1, v___x_5318_);
v___x_5322_ = ((size_t)1ULL);
v___x_5323_ = lean_usize_add(v_i_5301_, v___x_5322_);
v___x_5324_ = lean_array_uset(v_bs_x27_5314_, v_i_5301_, v___x_5321_);
v_i_5301_ = v___x_5323_;
v_bs_5302_ = v___x_5324_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6___boxed(lean_object* v_cases_5389_, lean_object* v_sz_5390_, lean_object* v_i_5391_, lean_object* v_bs_5392_, lean_object* v___y_5393_, lean_object* v___y_5394_, lean_object* v___y_5395_, lean_object* v___y_5396_, lean_object* v___y_5397_, lean_object* v___y_5398_, lean_object* v___y_5399_){
_start:
{
size_t v_sz_boxed_5400_; size_t v_i_boxed_5401_; lean_object* v_res_5402_; 
v_sz_boxed_5400_ = lean_unbox_usize(v_sz_5390_);
lean_dec(v_sz_5390_);
v_i_boxed_5401_ = lean_unbox_usize(v_i_5391_);
lean_dec(v_i_5391_);
v_res_5402_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(v_cases_5389_, v_sz_boxed_5400_, v_i_boxed_5401_, v_bs_5392_, v___y_5393_, v___y_5394_, v___y_5395_, v___y_5396_, v___y_5397_, v___y_5398_);
lean_dec(v___y_5398_);
lean_dec_ref(v___y_5397_);
lean_dec(v___y_5396_);
lean_dec_ref(v___y_5395_);
lean_dec(v___y_5394_);
lean_dec_ref(v___y_5393_);
return v_res_5402_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___boxed(lean_object* v_code_5403_, lean_object* v_a_5404_, lean_object* v_a_5405_, lean_object* v_a_5406_, lean_object* v_a_5407_, lean_object* v_a_5408_, lean_object* v_a_5409_, lean_object* v_a_5410_){
_start:
{
lean_object* v_res_5411_; 
v_res_5411_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5403_, v_a_5404_, v_a_5405_, v_a_5406_, v_a_5407_, v_a_5408_, v_a_5409_);
lean_dec(v_a_5409_);
lean_dec_ref(v_a_5408_);
lean_dec(v_a_5407_);
lean_dec_ref(v_a_5406_);
lean_dec(v_a_5405_);
lean_dec_ref(v_a_5404_);
return v_res_5411_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1(lean_object* v_00_u03b2_5412_, lean_object* v_m_5413_, lean_object* v_a_5414_, lean_object* v_b_5415_){
_start:
{
lean_object* v___x_5416_; 
v___x_5416_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(v_m_5413_, v_a_5414_, v_b_5415_);
return v___x_5416_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_5417_, lean_object* v_a_5418_, lean_object* v_b_5419_, lean_object* v_x_5420_){
_start:
{
lean_object* v___x_5421_; 
v___x_5421_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(v_a_5418_, v_b_5419_, v_x_5420_);
return v___x_5421_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(lean_object* v_decl_5422_, lean_object* v_code_5423_, lean_object* v_a_5424_, lean_object* v_a_5425_, lean_object* v_a_5426_, lean_object* v_a_5427_, lean_object* v_a_5428_, lean_object* v_a_5429_){
_start:
{
lean_object* v_toSignature_5431_; lean_object* v_params_5432_; lean_object* v___x_5433_; lean_object* v___x_5434_; uint8_t v___x_5435_; 
v_toSignature_5431_ = lean_ctor_get(v_decl_5422_, 0);
v_params_5432_ = lean_ctor_get(v_toSignature_5431_, 3);
v___x_5433_ = lean_unsigned_to_nat(0u);
v___x_5434_ = lean_array_get_size(v_params_5432_);
v___x_5435_ = lean_nat_dec_lt(v___x_5433_, v___x_5434_);
if (v___x_5435_ == 0)
{
lean_object* v___x_5436_; 
v___x_5436_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5423_, v_a_5424_, v_a_5425_, v_a_5426_, v_a_5427_, v_a_5428_, v_a_5429_);
if (lean_ptr_tag(v___x_5436_) == 0)
{
lean_object* v_a_5437_; lean_object* v___x_5438_; 
v_a_5437_ = lean_ctor_get(v___x_5436_, 0);
lean_inc(v_a_5437_);
lean_dec_ref_known(v___x_5436_, 1);
v___x_5438_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_5432_, v_a_5437_, v_a_5424_, v_a_5425_, v_a_5426_, v_a_5427_, v_a_5428_, v_a_5429_);
return v___x_5438_;
}
else
{
return v___x_5436_;
}
}
else
{
size_t v___x_5439_; size_t v___x_5440_; lean_object* v___x_5441_; lean_object* v___x_5442_; 
v___x_5439_ = ((size_t)0ULL);
v___x_5440_ = lean_usize_of_nat(v___x_5434_);
lean_inc_ref(v_a_5424_);
v___x_5441_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_params_5432_, v___x_5439_, v___x_5440_, v_a_5424_);
v___x_5442_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5423_, v___x_5441_, v_a_5425_, v_a_5426_, v_a_5427_, v_a_5428_, v_a_5429_);
if (lean_ptr_tag(v___x_5442_) == 0)
{
lean_object* v_a_5443_; lean_object* v___x_5444_; 
v_a_5443_ = lean_ctor_get(v___x_5442_, 0);
lean_inc(v_a_5443_);
lean_dec_ref_known(v___x_5442_, 1);
v___x_5444_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_5432_, v_a_5443_, v___x_5441_, v_a_5425_, v_a_5426_, v_a_5427_, v_a_5428_, v_a_5429_);
lean_dec_ref(v___x_5441_);
return v___x_5444_;
}
else
{
lean_dec_ref(v___x_5441_);
return v___x_5442_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go___boxed(lean_object* v_decl_5445_, lean_object* v_code_5446_, lean_object* v_a_5447_, lean_object* v_a_5448_, lean_object* v_a_5449_, lean_object* v_a_5450_, lean_object* v_a_5451_, lean_object* v_a_5452_, lean_object* v_a_5453_){
_start:
{
lean_object* v_res_5454_; 
v_res_5454_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(v_decl_5445_, v_code_5446_, v_a_5447_, v_a_5448_, v_a_5449_, v_a_5450_, v_a_5451_, v_a_5452_);
lean_dec(v_a_5452_);
lean_dec_ref(v_a_5451_);
lean_dec(v_a_5450_);
lean_dec_ref(v_a_5449_);
lean_dec(v_a_5448_);
lean_dec_ref(v_a_5447_);
lean_dec_ref(v_decl_5445_);
return v_res_5454_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(lean_object* v_f_5455_, lean_object* v_v_5456_, lean_object* v___y_5457_, lean_object* v___y_5458_, lean_object* v___y_5459_, lean_object* v___y_5460_){
_start:
{
if (lean_ptr_tag(v_v_5456_) == 0)
{
lean_object* v_code_5462_; lean_object* v___x_5464_; uint8_t v_isShared_5465_; uint8_t v_isSharedCheck_5486_; 
v_code_5462_ = lean_ctor_get(v_v_5456_, 0);
v_isSharedCheck_5486_ = !lean_is_exclusive(v_v_5456_);
if (v_isSharedCheck_5486_ == 0)
{
v___x_5464_ = v_v_5456_;
v_isShared_5465_ = v_isSharedCheck_5486_;
goto v_resetjp_5463_;
}
else
{
lean_inc(v_code_5462_);
lean_dec(v_v_5456_);
v___x_5464_ = lean_box(0);
v_isShared_5465_ = v_isSharedCheck_5486_;
goto v_resetjp_5463_;
}
v_resetjp_5463_:
{
lean_object* v___x_5466_; 
lean_inc(v___y_5460_);
lean_inc_ref(v___y_5459_);
lean_inc(v___y_5458_);
lean_inc_ref(v___y_5457_);
v___x_5466_ = lean_apply_6(v_f_5455_, v_code_5462_, v___y_5457_, v___y_5458_, v___y_5459_, v___y_5460_, lean_box(0));
if (lean_ptr_tag(v___x_5466_) == 0)
{
lean_object* v_a_5467_; lean_object* v___x_5469_; uint8_t v_isShared_5470_; uint8_t v_isSharedCheck_5477_; 
v_a_5467_ = lean_ctor_get(v___x_5466_, 0);
v_isSharedCheck_5477_ = !lean_is_exclusive(v___x_5466_);
if (v_isSharedCheck_5477_ == 0)
{
v___x_5469_ = v___x_5466_;
v_isShared_5470_ = v_isSharedCheck_5477_;
goto v_resetjp_5468_;
}
else
{
lean_inc(v_a_5467_);
lean_dec(v___x_5466_);
v___x_5469_ = lean_box(0);
v_isShared_5470_ = v_isSharedCheck_5477_;
goto v_resetjp_5468_;
}
v_resetjp_5468_:
{
lean_object* v___x_5472_; 
if (v_isShared_5465_ == 0)
{
lean_ctor_set(v___x_5464_, 0, v_a_5467_);
v___x_5472_ = v___x_5464_;
goto v_reusejp_5471_;
}
else
{
lean_object* v_reuseFailAlloc_5476_; 
v_reuseFailAlloc_5476_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5476_, 0, v_a_5467_);
v___x_5472_ = v_reuseFailAlloc_5476_;
goto v_reusejp_5471_;
}
v_reusejp_5471_:
{
lean_object* v___x_5474_; 
if (v_isShared_5470_ == 0)
{
lean_ctor_set(v___x_5469_, 0, v___x_5472_);
v___x_5474_ = v___x_5469_;
goto v_reusejp_5473_;
}
else
{
lean_object* v_reuseFailAlloc_5475_; 
v_reuseFailAlloc_5475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5475_, 0, v___x_5472_);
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
else
{
lean_object* v_a_5478_; lean_object* v___x_5480_; uint8_t v_isShared_5481_; uint8_t v_isSharedCheck_5485_; 
lean_del_object(v___x_5464_);
v_a_5478_ = lean_ctor_get(v___x_5466_, 0);
v_isSharedCheck_5485_ = !lean_is_exclusive(v___x_5466_);
if (v_isSharedCheck_5485_ == 0)
{
v___x_5480_ = v___x_5466_;
v_isShared_5481_ = v_isSharedCheck_5485_;
goto v_resetjp_5479_;
}
else
{
lean_inc(v_a_5478_);
lean_dec(v___x_5466_);
v___x_5480_ = lean_box(0);
v_isShared_5481_ = v_isSharedCheck_5485_;
goto v_resetjp_5479_;
}
v_resetjp_5479_:
{
lean_object* v___x_5483_; 
if (v_isShared_5481_ == 0)
{
v___x_5483_ = v___x_5480_;
goto v_reusejp_5482_;
}
else
{
lean_object* v_reuseFailAlloc_5484_; 
v_reuseFailAlloc_5484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5484_, 0, v_a_5478_);
v___x_5483_ = v_reuseFailAlloc_5484_;
goto v_reusejp_5482_;
}
v_reusejp_5482_:
{
return v___x_5483_;
}
}
}
}
}
else
{
lean_object* v___x_5487_; 
lean_dec_ref(v_f_5455_);
v___x_5487_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5487_, 0, v_v_5456_);
return v___x_5487_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg___boxed(lean_object* v_f_5488_, lean_object* v_v_5489_, lean_object* v___y_5490_, lean_object* v___y_5491_, lean_object* v___y_5492_, lean_object* v___y_5493_, lean_object* v___y_5494_){
_start:
{
lean_object* v_res_5495_; 
v_res_5495_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(v_f_5488_, v_v_5489_, v___y_5490_, v___y_5491_, v___y_5492_, v___y_5493_);
lean_dec(v___y_5493_);
lean_dec_ref(v___y_5492_);
lean_dec(v___y_5491_);
lean_dec_ref(v___y_5490_);
return v_res_5495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0(uint8_t v_pu_5496_, lean_object* v_f_5497_, lean_object* v_v_5498_, lean_object* v___y_5499_, lean_object* v___y_5500_, lean_object* v___y_5501_, lean_object* v___y_5502_){
_start:
{
lean_object* v___x_5504_; 
v___x_5504_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(v_f_5497_, v_v_5498_, v___y_5499_, v___y_5500_, v___y_5501_, v___y_5502_);
return v___x_5504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___boxed(lean_object* v_pu_5505_, lean_object* v_f_5506_, lean_object* v_v_5507_, lean_object* v___y_5508_, lean_object* v___y_5509_, lean_object* v___y_5510_, lean_object* v___y_5511_, lean_object* v___y_5512_){
_start:
{
uint8_t v_pu_boxed_5513_; lean_object* v_res_5514_; 
v_pu_boxed_5513_ = lean_unbox(v_pu_5505_);
v_res_5514_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0(v_pu_boxed_5513_, v_f_5506_, v_v_5507_, v___y_5508_, v___y_5509_, v___y_5510_, v___y_5511_);
lean_dec(v___y_5511_);
lean_dec_ref(v___y_5510_);
lean_dec(v___y_5509_);
lean_dec_ref(v___y_5508_);
return v_res_5514_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0(lean_object* v_decl_5515_, lean_object* v_code_5516_, lean_object* v___y_5517_, lean_object* v___y_5518_, lean_object* v___y_5519_, lean_object* v___y_5520_){
_start:
{
lean_object* v___x_5522_; lean_object* v___x_5523_; lean_object* v___x_5524_; lean_object* v___x_5525_; lean_object* v___x_5526_; lean_object* v___x_5527_; lean_object* v___x_5528_; lean_object* v___x_5529_; 
lean_inc_ref(v_code_5516_);
v___x_5522_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets(v_code_5516_);
v___x_5523_ = lean_box(0);
v___x_5524_ = lean_box(1);
v___x_5525_ = lean_unsigned_to_nat(0u);
v___x_5526_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5526_, 0, v___x_5522_);
lean_ctor_set(v___x_5526_, 1, v___x_5523_);
lean_ctor_set(v___x_5526_, 2, v___x_5524_);
lean_ctor_set(v___x_5526_, 3, v___x_5524_);
lean_ctor_set(v___x_5526_, 4, v___x_5524_);
lean_ctor_set(v___x_5526_, 5, v___x_5525_);
v___x_5527_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5528_ = lean_st_mk_ref(v___x_5527_);
v___x_5529_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(v_decl_5515_, v_code_5516_, v___x_5526_, v___x_5528_, v___y_5517_, v___y_5518_, v___y_5519_, v___y_5520_);
lean_dec_ref_known(v___x_5526_, 6);
if (lean_ptr_tag(v___x_5529_) == 0)
{
lean_object* v_a_5530_; lean_object* v___x_5532_; uint8_t v_isShared_5533_; uint8_t v_isSharedCheck_5538_; 
v_a_5530_ = lean_ctor_get(v___x_5529_, 0);
v_isSharedCheck_5538_ = !lean_is_exclusive(v___x_5529_);
if (v_isSharedCheck_5538_ == 0)
{
v___x_5532_ = v___x_5529_;
v_isShared_5533_ = v_isSharedCheck_5538_;
goto v_resetjp_5531_;
}
else
{
lean_inc(v_a_5530_);
lean_dec(v___x_5529_);
v___x_5532_ = lean_box(0);
v_isShared_5533_ = v_isSharedCheck_5538_;
goto v_resetjp_5531_;
}
v_resetjp_5531_:
{
lean_object* v___x_5534_; lean_object* v___x_5536_; 
v___x_5534_ = lean_st_ref_get(v___x_5528_);
lean_dec(v___x_5528_);
lean_dec(v___x_5534_);
if (v_isShared_5533_ == 0)
{
v___x_5536_ = v___x_5532_;
goto v_reusejp_5535_;
}
else
{
lean_object* v_reuseFailAlloc_5537_; 
v_reuseFailAlloc_5537_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5537_, 0, v_a_5530_);
v___x_5536_ = v_reuseFailAlloc_5537_;
goto v_reusejp_5535_;
}
v_reusejp_5535_:
{
return v___x_5536_;
}
}
}
else
{
lean_dec(v___x_5528_);
return v___x_5529_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0___boxed(lean_object* v_decl_5539_, lean_object* v_code_5540_, lean_object* v___y_5541_, lean_object* v___y_5542_, lean_object* v___y_5543_, lean_object* v___y_5544_, lean_object* v___y_5545_){
_start:
{
lean_object* v_res_5546_; 
v_res_5546_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0(v_decl_5539_, v_code_5540_, v___y_5541_, v___y_5542_, v___y_5543_, v___y_5544_);
lean_dec(v___y_5544_);
lean_dec_ref(v___y_5543_);
lean_dec(v___y_5542_);
lean_dec_ref(v___y_5541_);
lean_dec_ref(v_decl_5539_);
return v_res_5546_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(lean_object* v_decl_5547_, lean_object* v_a_5548_, lean_object* v_a_5549_, lean_object* v_a_5550_, lean_object* v_a_5551_){
_start:
{
lean_object* v_toSignature_5553_; lean_object* v_value_5554_; uint8_t v_recursive_5555_; lean_object* v_inlineAttr_x3f_5556_; lean_object* v___f_5557_; lean_object* v___x_5558_; 
v_toSignature_5553_ = lean_ctor_get(v_decl_5547_, 0);
lean_inc_ref(v_toSignature_5553_);
v_value_5554_ = lean_ctor_get(v_decl_5547_, 1);
lean_inc_ref(v_value_5554_);
v_recursive_5555_ = lean_ctor_get_uint8(v_decl_5547_, sizeof(void*)*3);
v_inlineAttr_x3f_5556_ = lean_ctor_get(v_decl_5547_, 2);
lean_inc(v_inlineAttr_x3f_5556_);
v___f_5557_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0___boxed), 7, 1);
lean_closure_set(v___f_5557_, 0, v_decl_5547_);
v___x_5558_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(v___f_5557_, v_value_5554_, v_a_5548_, v_a_5549_, v_a_5550_, v_a_5551_);
if (lean_ptr_tag(v___x_5558_) == 0)
{
lean_object* v_a_5559_; lean_object* v___x_5561_; uint8_t v_isShared_5562_; uint8_t v_isSharedCheck_5567_; 
v_a_5559_ = lean_ctor_get(v___x_5558_, 0);
v_isSharedCheck_5567_ = !lean_is_exclusive(v___x_5558_);
if (v_isSharedCheck_5567_ == 0)
{
v___x_5561_ = v___x_5558_;
v_isShared_5562_ = v_isSharedCheck_5567_;
goto v_resetjp_5560_;
}
else
{
lean_inc(v_a_5559_);
lean_dec(v___x_5558_);
v___x_5561_ = lean_box(0);
v_isShared_5562_ = v_isSharedCheck_5567_;
goto v_resetjp_5560_;
}
v_resetjp_5560_:
{
lean_object* v___x_5563_; lean_object* v___x_5565_; 
v___x_5563_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_5563_, 0, v_toSignature_5553_);
lean_ctor_set(v___x_5563_, 1, v_a_5559_);
lean_ctor_set(v___x_5563_, 2, v_inlineAttr_x3f_5556_);
lean_ctor_set_uint8(v___x_5563_, sizeof(void*)*3, v_recursive_5555_);
if (v_isShared_5562_ == 0)
{
lean_ctor_set(v___x_5561_, 0, v___x_5563_);
v___x_5565_ = v___x_5561_;
goto v_reusejp_5564_;
}
else
{
lean_object* v_reuseFailAlloc_5566_; 
v_reuseFailAlloc_5566_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5566_, 0, v___x_5563_);
v___x_5565_ = v_reuseFailAlloc_5566_;
goto v_reusejp_5564_;
}
v_reusejp_5564_:
{
return v___x_5565_;
}
}
}
else
{
lean_object* v_a_5568_; lean_object* v___x_5570_; uint8_t v_isShared_5571_; uint8_t v_isSharedCheck_5575_; 
lean_dec(v_inlineAttr_x3f_5556_);
lean_dec_ref(v_toSignature_5553_);
v_a_5568_ = lean_ctor_get(v___x_5558_, 0);
v_isSharedCheck_5575_ = !lean_is_exclusive(v___x_5558_);
if (v_isSharedCheck_5575_ == 0)
{
v___x_5570_ = v___x_5558_;
v_isShared_5571_ = v_isSharedCheck_5575_;
goto v_resetjp_5569_;
}
else
{
lean_inc(v_a_5568_);
lean_dec(v___x_5558_);
v___x_5570_ = lean_box(0);
v_isShared_5571_ = v_isSharedCheck_5575_;
goto v_resetjp_5569_;
}
v_resetjp_5569_:
{
lean_object* v___x_5573_; 
if (v_isShared_5571_ == 0)
{
v___x_5573_ = v___x_5570_;
goto v_reusejp_5572_;
}
else
{
lean_object* v_reuseFailAlloc_5574_; 
v_reuseFailAlloc_5574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5574_, 0, v_a_5568_);
v___x_5573_ = v_reuseFailAlloc_5574_;
goto v_reusejp_5572_;
}
v_reusejp_5572_:
{
return v___x_5573_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___boxed(lean_object* v_decl_5576_, lean_object* v_a_5577_, lean_object* v_a_5578_, lean_object* v_a_5579_, lean_object* v_a_5580_, lean_object* v_a_5581_){
_start:
{
lean_object* v_res_5582_; 
v_res_5582_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(v_decl_5576_, v_a_5577_, v_a_5578_, v_a_5579_, v_a_5580_);
lean_dec(v_a_5580_);
lean_dec_ref(v_a_5579_);
lean_dec(v_a_5578_);
lean_dec_ref(v_a_5577_);
return v_res_5582_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(size_t v_sz_5583_, size_t v_i_5584_, lean_object* v_bs_5585_, lean_object* v___y_5586_, lean_object* v___y_5587_, lean_object* v___y_5588_, lean_object* v___y_5589_){
_start:
{
uint8_t v___x_5591_; 
v___x_5591_ = lean_usize_dec_lt(v_i_5584_, v_sz_5583_);
if (v___x_5591_ == 0)
{
lean_object* v___x_5592_; 
v___x_5592_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5592_, 0, v_bs_5585_);
return v___x_5592_;
}
else
{
lean_object* v_v_5593_; lean_object* v___x_5594_; lean_object* v_bs_x27_5595_; lean_object* v___x_5596_; 
v_v_5593_ = lean_array_uget(v_bs_5585_, v_i_5584_);
v___x_5594_ = lean_unsigned_to_nat(0u);
v_bs_x27_5595_ = lean_array_uset(v_bs_5585_, v_i_5584_, v___x_5594_);
v___x_5596_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(v_v_5593_, v___y_5586_, v___y_5587_, v___y_5588_, v___y_5589_);
if (lean_ptr_tag(v___x_5596_) == 0)
{
lean_object* v_a_5597_; size_t v___x_5598_; size_t v___x_5599_; lean_object* v___x_5600_; 
v_a_5597_ = lean_ctor_get(v___x_5596_, 0);
lean_inc(v_a_5597_);
lean_dec_ref_known(v___x_5596_, 1);
v___x_5598_ = ((size_t)1ULL);
v___x_5599_ = lean_usize_add(v_i_5584_, v___x_5598_);
v___x_5600_ = lean_array_uset(v_bs_x27_5595_, v_i_5584_, v_a_5597_);
v_i_5584_ = v___x_5599_;
v_bs_5585_ = v___x_5600_;
goto _start;
}
else
{
lean_object* v_a_5602_; lean_object* v___x_5604_; uint8_t v_isShared_5605_; uint8_t v_isSharedCheck_5609_; 
lean_dec_ref(v_bs_x27_5595_);
v_a_5602_ = lean_ctor_get(v___x_5596_, 0);
v_isSharedCheck_5609_ = !lean_is_exclusive(v___x_5596_);
if (v_isSharedCheck_5609_ == 0)
{
v___x_5604_ = v___x_5596_;
v_isShared_5605_ = v_isSharedCheck_5609_;
goto v_resetjp_5603_;
}
else
{
lean_inc(v_a_5602_);
lean_dec(v___x_5596_);
v___x_5604_ = lean_box(0);
v_isShared_5605_ = v_isSharedCheck_5609_;
goto v_resetjp_5603_;
}
v_resetjp_5603_:
{
lean_object* v___x_5607_; 
if (v_isShared_5605_ == 0)
{
v___x_5607_ = v___x_5604_;
goto v_reusejp_5606_;
}
else
{
lean_object* v_reuseFailAlloc_5608_; 
v_reuseFailAlloc_5608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5608_, 0, v_a_5602_);
v___x_5607_ = v_reuseFailAlloc_5608_;
goto v_reusejp_5606_;
}
v_reusejp_5606_:
{
return v___x_5607_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0___boxed(lean_object* v_sz_5610_, lean_object* v_i_5611_, lean_object* v_bs_5612_, lean_object* v___y_5613_, lean_object* v___y_5614_, lean_object* v___y_5615_, lean_object* v___y_5616_, lean_object* v___y_5617_){
_start:
{
size_t v_sz_boxed_5618_; size_t v_i_boxed_5619_; lean_object* v_res_5620_; 
v_sz_boxed_5618_ = lean_unbox_usize(v_sz_5610_);
lean_dec(v_sz_5610_);
v_i_boxed_5619_ = lean_unbox_usize(v_i_5611_);
lean_dec(v_i_5611_);
v_res_5620_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(v_sz_boxed_5618_, v_i_boxed_5619_, v_bs_5612_, v___y_5613_, v___y_5614_, v___y_5615_, v___y_5616_);
lean_dec(v___y_5616_);
lean_dec_ref(v___y_5615_);
lean_dec(v___y_5614_);
lean_dec_ref(v___y_5613_);
return v_res_5620_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runExplicitRc(lean_object* v_decls_5621_, lean_object* v_a_5622_, lean_object* v_a_5623_, lean_object* v_a_5624_, lean_object* v_a_5625_){
_start:
{
size_t v_sz_5627_; size_t v___x_5628_; lean_object* v___x_5629_; 
v_sz_5627_ = lean_array_size(v_decls_5621_);
v___x_5628_ = ((size_t)0ULL);
v___x_5629_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(v_sz_5627_, v___x_5628_, v_decls_5621_, v_a_5622_, v_a_5623_, v_a_5624_, v_a_5625_);
return v___x_5629_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runExplicitRc___boxed(lean_object* v_decls_5630_, lean_object* v_a_5631_, lean_object* v_a_5632_, lean_object* v_a_5633_, lean_object* v_a_5634_, lean_object* v_a_5635_){
_start:
{
lean_object* v_res_5636_; 
v_res_5636_ = l_Lean_Compiler_LCNF_runExplicitRc(v_decls_5630_, v_a_5631_, v_a_5632_, v_a_5633_, v_a_5634_);
lean_dec(v_a_5634_);
lean_dec_ref(v_a_5633_);
lean_dec(v_a_5632_);
lean_dec_ref(v_a_5631_);
return v_res_5636_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_explicitRc___closed__3(void){
_start:
{
lean_object* v___x_5641_; lean_object* v___x_5642_; uint8_t v___x_5643_; lean_object* v___x_5644_; lean_object* v___x_5645_; 
v___x_5641_ = lean_unsigned_to_nat(0u);
v___x_5642_ = ((lean_object*)(l_Lean_Compiler_LCNF_explicitRc___closed__2));
v___x_5643_ = 2;
v___x_5644_ = ((lean_object*)(l_Lean_Compiler_LCNF_explicitRc___closed__1));
v___x_5645_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_5644_, v___x_5643_, v___x_5642_, v___x_5641_);
return v___x_5645_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_explicitRc(void){
_start:
{
lean_object* v___x_5646_; 
v___x_5646_ = lean_obj_once(&l_Lean_Compiler_LCNF_explicitRc___closed__3, &l_Lean_Compiler_LCNF_explicitRc___closed__3_once, _init_l_Lean_Compiler_LCNF_explicitRc___closed__3);
return v___x_5646_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5702_; lean_object* v___x_5703_; lean_object* v___x_5704_; 
v___x_5702_ = lean_unsigned_to_nat(3791338971u);
v___x_5703_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5704_ = l_Lean_Name_num___override(v___x_5703_, v___x_5702_);
return v___x_5704_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5706_; lean_object* v___x_5707_; lean_object* v___x_5708_; 
v___x_5706_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5707_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5708_ = l_Lean_Name_str___override(v___x_5707_, v___x_5706_);
return v___x_5708_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5710_; lean_object* v___x_5711_; lean_object* v___x_5712_; 
v___x_5710_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5711_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5712_ = l_Lean_Name_str___override(v___x_5711_, v___x_5710_);
return v___x_5712_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5713_; lean_object* v___x_5714_; lean_object* v___x_5715_; 
v___x_5713_ = lean_unsigned_to_nat(2u);
v___x_5714_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5715_ = l_Lean_Name_num___override(v___x_5714_, v___x_5713_);
return v___x_5715_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5717_; uint8_t v___x_5718_; lean_object* v___x_5719_; lean_object* v___x_5720_; 
v___x_5717_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5718_ = 1;
v___x_5719_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5720_ = l_Lean_registerTraceClass(v___x_5717_, v___x_5718_, v___x_5719_);
return v___x_5720_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2____boxed(lean_object* v_a_5721_){
_start:
{
lean_object* v_res_5722_; 
v_res_5722_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_();
return v_res_5722_;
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
