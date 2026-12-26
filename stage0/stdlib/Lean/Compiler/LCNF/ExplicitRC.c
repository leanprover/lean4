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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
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
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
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
if (lean_obj_tag(v_x_5_) == 0)
{
uint8_t v___x_6_; 
v___x_6_ = 0;
return v___x_6_;
}
else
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
if (lean_obj_tag(v_x_16_) == 0)
{
return v_x_15_;
}
else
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
lean_object* v_es_48_; lean_object* v___x_49_; lean_object* v_source_50_; lean_object* v_target_51_; lean_object* v___x_52_; lean_object* v___x_53_; 
v_es_48_ = lean_array_fget(v_source_44_, v_i_43_);
v___x_49_ = lean_box(0);
v_source_50_ = lean_array_fset(v_source_44_, v_i_43_, v___x_49_);
v_target_51_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3_spec__5___redArg(v_target_45_, v_es_48_);
v___x_52_ = lean_unsigned_to_nat(1u);
v___x_53_ = lean_nat_add(v_i_43_, v___x_52_);
lean_dec(v_i_43_);
v_i_43_ = v___x_53_;
v_source_44_ = v_source_50_;
v_target_45_ = v_target_51_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1___redArg(lean_object* v_data_55_){
_start:
{
lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v_nbuckets_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; 
v___x_56_ = lean_array_get_size(v_data_55_);
v___x_57_ = lean_unsigned_to_nat(2u);
v_nbuckets_58_ = lean_nat_mul(v___x_56_, v___x_57_);
v___x_59_ = lean_unsigned_to_nat(0u);
v___x_60_ = lean_box(0);
v___x_61_ = lean_mk_array(v_nbuckets_58_, v___x_60_);
v___x_62_ = lean_array_propagate_mark(v_data_55_, v___x_61_);
v___x_63_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3___redArg(v___x_59_, v_data_55_, v___x_62_);
return v___x_63_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(lean_object* v_m_64_, lean_object* v_a_65_, lean_object* v_b_66_){
_start:
{
lean_object* v_size_67_; lean_object* v_buckets_68_; lean_object* v___x_69_; uint64_t v___x_70_; uint64_t v___x_71_; uint64_t v___x_72_; uint64_t v_fold_73_; uint64_t v___x_74_; uint64_t v___x_75_; uint64_t v___x_76_; size_t v___x_77_; size_t v___x_78_; size_t v___x_79_; size_t v___x_80_; size_t v___x_81_; lean_object* v_bkt_82_; uint8_t v___x_83_; 
v_size_67_ = lean_ctor_get(v_m_64_, 0);
v_buckets_68_ = lean_ctor_get(v_m_64_, 1);
v___x_69_ = lean_array_get_size(v_buckets_68_);
v___x_70_ = l_Lean_instHashableFVarId_hash(v_a_65_);
v___x_71_ = 32ULL;
v___x_72_ = lean_uint64_shift_right(v___x_70_, v___x_71_);
v_fold_73_ = lean_uint64_xor(v___x_70_, v___x_72_);
v___x_74_ = 16ULL;
v___x_75_ = lean_uint64_shift_right(v_fold_73_, v___x_74_);
v___x_76_ = lean_uint64_xor(v_fold_73_, v___x_75_);
v___x_77_ = lean_uint64_to_usize(v___x_76_);
v___x_78_ = lean_usize_of_nat(v___x_69_);
v___x_79_ = ((size_t)1ULL);
v___x_80_ = lean_usize_sub(v___x_78_, v___x_79_);
v___x_81_ = lean_usize_land(v___x_77_, v___x_80_);
v_bkt_82_ = lean_array_uget_borrowed(v_buckets_68_, v___x_81_);
v___x_83_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_65_, v_bkt_82_);
if (v___x_83_ == 0)
{
lean_object* v___x_85_; uint8_t v_isShared_86_; uint8_t v_isSharedCheck_104_; 
lean_inc_ref(v_buckets_68_);
lean_inc(v_size_67_);
v_isSharedCheck_104_ = !lean_is_exclusive(v_m_64_);
if (v_isSharedCheck_104_ == 0)
{
lean_object* v_unused_105_; lean_object* v_unused_106_; 
v_unused_105_ = lean_ctor_get(v_m_64_, 1);
lean_dec(v_unused_105_);
v_unused_106_ = lean_ctor_get(v_m_64_, 0);
lean_dec(v_unused_106_);
v___x_85_ = v_m_64_;
v_isShared_86_ = v_isSharedCheck_104_;
goto v_resetjp_84_;
}
else
{
lean_dec(v_m_64_);
v___x_85_ = lean_box(0);
v_isShared_86_ = v_isSharedCheck_104_;
goto v_resetjp_84_;
}
v_resetjp_84_:
{
lean_object* v___x_87_; lean_object* v_size_x27_88_; lean_object* v___x_89_; lean_object* v_buckets_x27_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; uint8_t v___x_96_; 
v___x_87_ = lean_unsigned_to_nat(1u);
v_size_x27_88_ = lean_nat_add(v_size_67_, v___x_87_);
lean_dec(v_size_67_);
lean_inc(v_bkt_82_);
v___x_89_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_89_, 0, v_a_65_);
lean_ctor_set(v___x_89_, 1, v_b_66_);
lean_ctor_set(v___x_89_, 2, v_bkt_82_);
v_buckets_x27_90_ = lean_array_uset(v_buckets_68_, v___x_81_, v___x_89_);
v___x_91_ = lean_unsigned_to_nat(4u);
v___x_92_ = lean_nat_mul(v_size_x27_88_, v___x_91_);
v___x_93_ = lean_unsigned_to_nat(3u);
v___x_94_ = lean_nat_div(v___x_92_, v___x_93_);
lean_dec(v___x_92_);
v___x_95_ = lean_array_get_size(v_buckets_x27_90_);
v___x_96_ = lean_nat_dec_le(v___x_94_, v___x_95_);
lean_dec(v___x_94_);
if (v___x_96_ == 0)
{
lean_object* v_val_97_; lean_object* v___x_99_; 
v_val_97_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1___redArg(v_buckets_x27_90_);
if (v_isShared_86_ == 0)
{
lean_ctor_set(v___x_85_, 1, v_val_97_);
lean_ctor_set(v___x_85_, 0, v_size_x27_88_);
v___x_99_ = v___x_85_;
goto v_reusejp_98_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v_size_x27_88_);
lean_ctor_set(v_reuseFailAlloc_100_, 1, v_val_97_);
v___x_99_ = v_reuseFailAlloc_100_;
goto v_reusejp_98_;
}
v_reusejp_98_:
{
return v___x_99_;
}
}
else
{
lean_object* v___x_102_; 
if (v_isShared_86_ == 0)
{
lean_ctor_set(v___x_85_, 1, v_buckets_x27_90_);
lean_ctor_set(v___x_85_, 0, v_size_x27_88_);
v___x_102_ = v___x_85_;
goto v_reusejp_101_;
}
else
{
lean_object* v_reuseFailAlloc_103_; 
v_reuseFailAlloc_103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_103_, 0, v_size_x27_88_);
lean_ctor_set(v_reuseFailAlloc_103_, 1, v_buckets_x27_90_);
v___x_102_ = v_reuseFailAlloc_103_;
goto v_reusejp_101_;
}
v_reusejp_101_:
{
return v___x_102_;
}
}
}
}
else
{
lean_dec(v_b_66_);
lean_dec(v_a_65_);
return v_m_64_;
}
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__3(void){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_110_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_111_ = lean_unsigned_to_nat(61u);
v___x_112_ = lean_unsigned_to_nat(49u);
v___x_113_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__1));
v___x_114_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_115_ = l_mkPanicMessageWithDecl(v___x_114_, v___x_113_, v___x_112_, v___x_111_, v___x_110_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go(lean_object* v_code_116_, lean_object* v_s_117_){
_start:
{
switch(lean_obj_tag(v_code_116_))
{
case 0:
{
lean_object* v_decl_118_; lean_object* v_value_119_; 
v_decl_118_ = lean_ctor_get(v_code_116_, 0);
v_value_119_ = lean_ctor_get(v_decl_118_, 3);
if (lean_obj_tag(v_value_119_) == 11)
{
lean_object* v_k_120_; lean_object* v_var_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
lean_inc_ref(v_value_119_);
v_k_120_ = lean_ctor_get(v_code_116_, 1);
lean_inc_ref(v_k_120_);
lean_dec_ref_known(v_code_116_, 2);
v_var_121_ = lean_ctor_get(v_value_119_, 1);
lean_inc(v_var_121_);
lean_dec_ref_known(v_value_119_, 2);
v___x_122_ = lean_box(0);
v___x_123_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_s_117_, v_var_121_, v___x_122_);
v_code_116_ = v_k_120_;
v_s_117_ = v___x_123_;
goto _start;
}
else
{
lean_object* v_k_125_; 
v_k_125_ = lean_ctor_get(v_code_116_, 1);
lean_inc_ref(v_k_125_);
lean_dec_ref_known(v_code_116_, 2);
v_code_116_ = v_k_125_;
goto _start;
}
}
case 2:
{
lean_object* v_decl_127_; lean_object* v_k_128_; lean_object* v_value_129_; lean_object* v___x_130_; 
v_decl_127_ = lean_ctor_get(v_code_116_, 0);
lean_inc_ref(v_decl_127_);
v_k_128_ = lean_ctor_get(v_code_116_, 1);
lean_inc_ref(v_k_128_);
lean_dec_ref_known(v_code_116_, 2);
v_value_129_ = lean_ctor_get(v_decl_127_, 4);
lean_inc_ref(v_value_129_);
lean_dec_ref(v_decl_127_);
v___x_130_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go(v_value_129_, v_s_117_);
v_code_116_ = v_k_128_;
v_s_117_ = v___x_130_;
goto _start;
}
case 3:
{
lean_dec_ref_known(v_code_116_, 2);
return v_s_117_;
}
case 4:
{
lean_object* v_cases_132_; lean_object* v_alts_133_; lean_object* v___x_134_; lean_object* v___x_135_; uint8_t v___x_136_; 
v_cases_132_ = lean_ctor_get(v_code_116_, 0);
lean_inc_ref(v_cases_132_);
lean_dec_ref_known(v_code_116_, 1);
v_alts_133_ = lean_ctor_get(v_cases_132_, 3);
lean_inc_ref(v_alts_133_);
lean_dec_ref(v_cases_132_);
v___x_134_ = lean_unsigned_to_nat(0u);
v___x_135_ = lean_array_get_size(v_alts_133_);
v___x_136_ = lean_nat_dec_lt(v___x_134_, v___x_135_);
if (v___x_136_ == 0)
{
lean_dec_ref(v_alts_133_);
return v_s_117_;
}
else
{
size_t v___x_137_; size_t v___x_138_; lean_object* v___x_139_; 
v___x_137_ = ((size_t)0ULL);
v___x_138_ = lean_usize_of_nat(v___x_135_);
v___x_139_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__1(v_alts_133_, v___x_137_, v___x_138_, v_s_117_);
lean_dec_ref(v_alts_133_);
return v___x_139_;
}
}
case 5:
{
lean_dec_ref_known(v_code_116_, 1);
return v_s_117_;
}
case 6:
{
lean_dec_ref_known(v_code_116_, 1);
return v_s_117_;
}
case 8:
{
lean_object* v_k_140_; 
v_k_140_ = lean_ctor_get(v_code_116_, 3);
lean_inc_ref(v_k_140_);
lean_dec_ref_known(v_code_116_, 4);
v_code_116_ = v_k_140_;
goto _start;
}
case 9:
{
lean_object* v_k_142_; 
v_k_142_ = lean_ctor_get(v_code_116_, 5);
lean_inc_ref(v_k_142_);
lean_dec_ref_known(v_code_116_, 6);
v_code_116_ = v_k_142_;
goto _start;
}
default: 
{
lean_object* v___x_144_; lean_object* v___x_145_; 
lean_dec_ref(v_s_117_);
lean_dec_ref(v_code_116_);
v___x_144_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__3, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__3);
v___x_145_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__2(v___x_144_);
return v___x_145_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__1(lean_object* v_as_146_, size_t v_i_147_, size_t v_stop_148_, lean_object* v_b_149_){
_start:
{
lean_object* v___y_151_; uint8_t v___x_156_; 
v___x_156_ = lean_usize_dec_eq(v_i_147_, v_stop_148_);
if (v___x_156_ == 0)
{
lean_object* v___x_157_; 
v___x_157_ = lean_array_uget_borrowed(v_as_146_, v_i_147_);
switch(lean_obj_tag(v___x_157_))
{
case 0:
{
lean_object* v_code_158_; 
v_code_158_ = lean_ctor_get(v___x_157_, 2);
lean_inc_ref(v_code_158_);
v___y_151_ = v_code_158_;
goto v___jp_150_;
}
case 1:
{
lean_object* v_code_159_; 
v_code_159_ = lean_ctor_get(v___x_157_, 1);
lean_inc_ref(v_code_159_);
v___y_151_ = v_code_159_;
goto v___jp_150_;
}
default: 
{
lean_object* v_code_160_; 
v_code_160_ = lean_ctor_get(v___x_157_, 0);
lean_inc_ref(v_code_160_);
v___y_151_ = v_code_160_;
goto v___jp_150_;
}
}
}
else
{
return v_b_149_;
}
v___jp_150_:
{
lean_object* v___x_152_; size_t v___x_153_; size_t v___x_154_; 
v___x_152_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go(v___y_151_, v_b_149_);
v___x_153_ = ((size_t)1ULL);
v___x_154_ = lean_usize_add(v_i_147_, v___x_153_);
v_i_147_ = v___x_154_;
v_b_149_ = v___x_152_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__1___boxed(lean_object* v_as_161_, lean_object* v_i_162_, lean_object* v_stop_163_, lean_object* v_b_164_){
_start:
{
size_t v_i_boxed_165_; size_t v_stop_boxed_166_; lean_object* v_res_167_; 
v_i_boxed_165_ = lean_unbox_usize(v_i_162_);
lean_dec(v_i_162_);
v_stop_boxed_166_ = lean_unbox_usize(v_stop_163_);
lean_dec(v_stop_163_);
v_res_167_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__1(v_as_161_, v_i_boxed_165_, v_stop_boxed_166_, v_b_164_);
lean_dec_ref(v_as_161_);
return v_res_167_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0(lean_object* v_00_u03b2_168_, lean_object* v_m_169_, lean_object* v_a_170_, lean_object* v_b_171_){
_start:
{
lean_object* v___x_172_; 
v___x_172_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_m_169_, v_a_170_, v_b_171_);
return v___x_172_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0(lean_object* v_00_u03b2_173_, lean_object* v_a_174_, lean_object* v_x_175_){
_start:
{
uint8_t v___x_176_; 
v___x_176_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_174_, v_x_175_);
return v___x_176_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___boxed(lean_object* v_00_u03b2_177_, lean_object* v_a_178_, lean_object* v_x_179_){
_start:
{
uint8_t v_res_180_; lean_object* v_r_181_; 
v_res_180_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0(v_00_u03b2_177_, v_a_178_, v_x_179_);
lean_dec(v_x_179_);
lean_dec(v_a_178_);
v_r_181_ = lean_box(v_res_180_);
return v_r_181_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1(lean_object* v_00_u03b2_182_, lean_object* v_data_183_){
_start:
{
lean_object* v___x_184_; 
v___x_184_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1___redArg(v_data_183_);
return v___x_184_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_185_, lean_object* v_i_186_, lean_object* v_source_187_, lean_object* v_target_188_){
_start:
{
lean_object* v___x_189_; 
v___x_189_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3___redArg(v_i_186_, v_source_187_, v_target_188_);
return v___x_189_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_190_, lean_object* v_x_191_, lean_object* v_x_192_){
_start:
{
lean_object* v___x_193_; 
v___x_193_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1_spec__3_spec__5___redArg(v_x_191_, v_x_192_);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets(lean_object* v_code_194_){
_start:
{
lean_object* v___x_195_; lean_object* v___x_196_; 
v___x_195_ = l_Lean_instEmptyCollectionFVarIdHashSet;
v___x_196_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go(v_code_194_, v___x_195_);
return v___x_196_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__0(void){
_start:
{
lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; 
v___x_203_ = lean_box(0);
v___x_204_ = lean_unsigned_to_nat(16u);
v___x_205_ = lean_mk_array(v___x_204_, v___x_203_);
return v___x_205_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__1(void){
_start:
{
lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; 
v___x_206_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__0, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__0_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__0);
v___x_207_ = lean_unsigned_to_nat(0u);
v___x_208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_208_, 0, v___x_207_);
lean_ctor_set(v___x_208_, 1, v___x_206_);
return v___x_208_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2(void){
_start:
{
lean_object* v___x_209_; lean_object* v___x_210_; 
v___x_209_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__1, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__1_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__1);
v___x_210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_210_, 0, v___x_209_);
lean_ctor_set(v___x_210_, 1, v___x_209_);
return v___x_210_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default(void){
_start:
{
lean_object* v___x_211_; 
v___x_211_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
return v___x_211_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_instInhabitedLiveVars(void){
_start:
{
lean_object* v___x_212_; 
v___x_212_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
return v___x_212_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___lam__0(lean_object* v___x_213_, lean_object* v___x_214_, lean_object* v_a_215_, lean_object* v_b_216_, lean_object* v_acc_217_){
_start:
{
lean_object* v_r_218_; lean_object* v___x_219_; 
v_r_218_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_213_, v___x_214_, v_acc_217_, v_a_215_, v_b_216_);
v___x_219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_219_, 0, v_r_218_);
return v___x_219_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___lam__1(lean_object* v___x_220_, lean_object* v___f_221_, lean_object* v_a_222_, lean_object* v_x_223_, lean_object* v___y_224_){
_start:
{
lean_object* v___x_225_; 
v___x_225_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v___x_220_, v___f_221_, v_a_222_, v___y_224_);
return v___x_225_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union(lean_object* v_liveVars1_255_, lean_object* v_liveVars2_256_){
_start:
{
lean_object* v_vars_257_; lean_object* v_borrows_258_; lean_object* v_vars_259_; lean_object* v_borrows_260_; lean_object* v___x_262_; uint8_t v_isShared_263_; uint8_t v_isSharedCheck_309_; 
v_vars_257_ = lean_ctor_get(v_liveVars1_255_, 0);
lean_inc_ref(v_vars_257_);
v_borrows_258_ = lean_ctor_get(v_liveVars1_255_, 1);
lean_inc_ref(v_borrows_258_);
lean_dec_ref(v_liveVars1_255_);
v_vars_259_ = lean_ctor_get(v_liveVars2_256_, 0);
v_borrows_260_ = lean_ctor_get(v_liveVars2_256_, 1);
v_isSharedCheck_309_ = !lean_is_exclusive(v_liveVars2_256_);
if (v_isSharedCheck_309_ == 0)
{
v___x_262_ = v_liveVars2_256_;
v_isShared_263_ = v_isSharedCheck_309_;
goto v_resetjp_261_;
}
else
{
lean_inc(v_borrows_260_);
lean_inc(v_vars_259_);
lean_dec(v_liveVars2_256_);
v___x_262_ = lean_box(0);
v_isShared_263_ = v_isSharedCheck_309_;
goto v_resetjp_261_;
}
v_resetjp_261_:
{
lean_object* v___x_264_; lean_object* v_size_265_; lean_object* v_buckets_266_; lean_object* v_size_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___y_271_; uint8_t v___x_298_; 
v___x_264_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v_size_265_ = lean_ctor_get(v_vars_257_, 0);
v_buckets_266_ = lean_ctor_get(v_vars_257_, 1);
v_size_267_ = lean_ctor_get(v_vars_259_, 0);
v___x_268_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_269_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_298_ = lean_nat_dec_le(v_size_265_, v_size_267_);
if (v___x_298_ == 0)
{
lean_object* v___x_299_; uint8_t v___x_300_; 
v___x_299_ = lean_unsigned_to_nat(0u);
v___x_300_ = lean_nat_dec_eq(v_size_267_, v___x_299_);
if (v___x_300_ == 0)
{
lean_object* v___f_301_; lean_object* v___x_302_; 
v___f_301_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__13));
v___x_302_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(v___f_301_, v___x_268_, v___x_269_, v_vars_257_, v_vars_259_);
v___y_271_ = v___x_302_;
goto v___jp_270_;
}
else
{
lean_dec_ref(v_vars_259_);
v___y_271_ = v_vars_257_;
goto v___jp_270_;
}
}
else
{
lean_object* v___x_303_; uint8_t v___x_304_; 
lean_inc_ref(v_buckets_266_);
lean_inc(v_size_265_);
lean_dec_ref(v_vars_257_);
v___x_303_ = lean_unsigned_to_nat(0u);
v___x_304_ = lean_nat_dec_eq(v_size_265_, v___x_303_);
lean_dec(v_size_265_);
if (v___x_304_ == 0)
{
lean_object* v___f_305_; size_t v_sz_306_; size_t v___x_307_; lean_object* v___x_308_; 
v___f_305_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__14));
v_sz_306_ = lean_array_size(v_buckets_266_);
v___x_307_ = ((size_t)0ULL);
v___x_308_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_264_, v_buckets_266_, v___f_305_, v_sz_306_, v___x_307_, v_vars_259_);
v___y_271_ = v___x_308_;
goto v___jp_270_;
}
else
{
lean_dec_ref(v_buckets_266_);
v___y_271_ = v_vars_259_;
goto v___jp_270_;
}
}
v___jp_270_:
{
lean_object* v_size_272_; lean_object* v_buckets_273_; lean_object* v_size_274_; uint8_t v___x_275_; 
v_size_272_ = lean_ctor_get(v_borrows_258_, 0);
v_buckets_273_ = lean_ctor_get(v_borrows_258_, 1);
v_size_274_ = lean_ctor_get(v_borrows_260_, 0);
v___x_275_ = lean_nat_dec_le(v_size_272_, v_size_274_);
if (v___x_275_ == 0)
{
lean_object* v___x_276_; uint8_t v___x_277_; 
v___x_276_ = lean_unsigned_to_nat(0u);
v___x_277_ = lean_nat_dec_eq(v_size_274_, v___x_276_);
if (v___x_277_ == 0)
{
lean_object* v___f_278_; lean_object* v___x_279_; lean_object* v___x_281_; 
v___f_278_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__13));
v___x_279_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(v___f_278_, v___x_268_, v___x_269_, v_borrows_258_, v_borrows_260_);
if (v_isShared_263_ == 0)
{
lean_ctor_set(v___x_262_, 1, v___x_279_);
lean_ctor_set(v___x_262_, 0, v___y_271_);
v___x_281_ = v___x_262_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_282_; 
v_reuseFailAlloc_282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_282_, 0, v___y_271_);
lean_ctor_set(v_reuseFailAlloc_282_, 1, v___x_279_);
v___x_281_ = v_reuseFailAlloc_282_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
return v___x_281_;
}
}
else
{
lean_object* v___x_284_; 
lean_dec_ref(v_borrows_260_);
if (v_isShared_263_ == 0)
{
lean_ctor_set(v___x_262_, 1, v_borrows_258_);
lean_ctor_set(v___x_262_, 0, v___y_271_);
v___x_284_ = v___x_262_;
goto v_reusejp_283_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v___y_271_);
lean_ctor_set(v_reuseFailAlloc_285_, 1, v_borrows_258_);
v___x_284_ = v_reuseFailAlloc_285_;
goto v_reusejp_283_;
}
v_reusejp_283_:
{
return v___x_284_;
}
}
}
else
{
lean_object* v___x_286_; uint8_t v___x_287_; 
lean_inc_ref(v_buckets_273_);
lean_inc(v_size_272_);
lean_dec_ref(v_borrows_258_);
v___x_286_ = lean_unsigned_to_nat(0u);
v___x_287_ = lean_nat_dec_eq(v_size_272_, v___x_286_);
lean_dec(v_size_272_);
if (v___x_287_ == 0)
{
lean_object* v___f_288_; size_t v_sz_289_; size_t v___x_290_; lean_object* v___x_291_; lean_object* v___x_293_; 
v___f_288_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__14));
v_sz_289_ = lean_array_size(v_buckets_273_);
v___x_290_ = ((size_t)0ULL);
v___x_291_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_264_, v_buckets_273_, v___f_288_, v_sz_289_, v___x_290_, v_borrows_260_);
if (v_isShared_263_ == 0)
{
lean_ctor_set(v___x_262_, 1, v___x_291_);
lean_ctor_set(v___x_262_, 0, v___y_271_);
v___x_293_ = v___x_262_;
goto v_reusejp_292_;
}
else
{
lean_object* v_reuseFailAlloc_294_; 
v_reuseFailAlloc_294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_294_, 0, v___y_271_);
lean_ctor_set(v_reuseFailAlloc_294_, 1, v___x_291_);
v___x_293_ = v_reuseFailAlloc_294_;
goto v_reusejp_292_;
}
v_reusejp_292_:
{
return v___x_293_;
}
}
else
{
lean_object* v___x_296_; 
lean_dec_ref(v_buckets_273_);
if (v_isShared_263_ == 0)
{
lean_ctor_set(v___x_262_, 0, v___y_271_);
v___x_296_ = v___x_262_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v___y_271_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v_borrows_260_);
v___x_296_ = v_reuseFailAlloc_297_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
return v___x_296_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_erase(lean_object* v_liveVars_310_, lean_object* v_fvarId_311_){
_start:
{
lean_object* v_vars_312_; lean_object* v_borrows_313_; lean_object* v___x_315_; uint8_t v_isShared_316_; uint8_t v_isSharedCheck_324_; 
v_vars_312_ = lean_ctor_get(v_liveVars_310_, 0);
v_borrows_313_ = lean_ctor_get(v_liveVars_310_, 1);
v_isSharedCheck_324_ = !lean_is_exclusive(v_liveVars_310_);
if (v_isSharedCheck_324_ == 0)
{
v___x_315_ = v_liveVars_310_;
v_isShared_316_ = v_isSharedCheck_324_;
goto v_resetjp_314_;
}
else
{
lean_inc(v_borrows_313_);
lean_inc(v_vars_312_);
lean_dec(v_liveVars_310_);
v___x_315_ = lean_box(0);
v_isShared_316_ = v_isSharedCheck_324_;
goto v_resetjp_314_;
}
v_resetjp_314_:
{
lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v_vars_319_; lean_object* v_borrows_320_; lean_object* v___x_322_; 
v___x_317_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_318_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
lean_inc(v_fvarId_311_);
v_vars_319_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_317_, v___x_318_, v_vars_312_, v_fvarId_311_);
v_borrows_320_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_317_, v___x_318_, v_borrows_313_, v_fvarId_311_);
if (v_isShared_316_ == 0)
{
lean_ctor_set(v___x_315_, 1, v_borrows_320_);
lean_ctor_set(v___x_315_, 0, v_vars_319_);
v___x_322_ = v___x_315_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v_vars_319_);
lean_ctor_set(v_reuseFailAlloc_323_, 1, v_borrows_320_);
v___x_322_ = v_reuseFailAlloc_323_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
return v___x_322_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_insertBorrow(lean_object* v_liveVars_325_, lean_object* v_fvarId_326_){
_start:
{
lean_object* v_vars_327_; lean_object* v_borrows_328_; lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_339_; 
v_vars_327_ = lean_ctor_get(v_liveVars_325_, 0);
v_borrows_328_ = lean_ctor_get(v_liveVars_325_, 1);
v_isSharedCheck_339_ = !lean_is_exclusive(v_liveVars_325_);
if (v_isSharedCheck_339_ == 0)
{
v___x_330_ = v_liveVars_325_;
v_isShared_331_ = v_isSharedCheck_339_;
goto v_resetjp_329_;
}
else
{
lean_inc(v_borrows_328_);
lean_inc(v_vars_327_);
lean_dec(v_liveVars_325_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_339_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_337_; 
v___x_332_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_333_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_334_ = lean_box(0);
v___x_335_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_332_, v___x_333_, v_borrows_328_, v_fvarId_326_, v___x_334_);
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 1, v___x_335_);
v___x_337_ = v___x_330_;
goto v_reusejp_336_;
}
else
{
lean_object* v_reuseFailAlloc_338_; 
v_reuseFailAlloc_338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_338_, 0, v_vars_327_);
lean_ctor_set(v_reuseFailAlloc_338_, 1, v___x_335_);
v___x_337_ = v_reuseFailAlloc_338_;
goto v_reusejp_336_;
}
v_reusejp_336_:
{
return v___x_337_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_insertLive(lean_object* v_liveVars_340_, lean_object* v_fvarId_341_){
_start:
{
lean_object* v_vars_342_; lean_object* v_borrows_343_; lean_object* v___x_345_; uint8_t v_isShared_346_; uint8_t v_isSharedCheck_354_; 
v_vars_342_ = lean_ctor_get(v_liveVars_340_, 0);
v_borrows_343_ = lean_ctor_get(v_liveVars_340_, 1);
v_isSharedCheck_354_ = !lean_is_exclusive(v_liveVars_340_);
if (v_isSharedCheck_354_ == 0)
{
v___x_345_ = v_liveVars_340_;
v_isShared_346_ = v_isSharedCheck_354_;
goto v_resetjp_344_;
}
else
{
lean_inc(v_borrows_343_);
lean_inc(v_vars_342_);
lean_dec(v_liveVars_340_);
v___x_345_ = lean_box(0);
v_isShared_346_ = v_isSharedCheck_354_;
goto v_resetjp_344_;
}
v_resetjp_344_:
{
lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_352_; 
v___x_347_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_348_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_349_ = lean_box(0);
v___x_350_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_347_, v___x_348_, v_vars_342_, v_fvarId_341_, v___x_349_);
if (v_isShared_346_ == 0)
{
lean_ctor_set(v___x_345_, 0, v___x_350_);
v___x_352_ = v___x_345_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_353_; 
v_reuseFailAlloc_353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_353_, 0, v___x_350_);
lean_ctor_set(v_reuseFailAlloc_353_, 1, v_borrows_343_);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg(lean_object* v_fvarId_363_, lean_object* v_a_364_){
_start:
{
lean_object* v_varMap_366_; lean_object* v___f_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; 
v_varMap_366_ = lean_ctor_get(v_a_364_, 3);
v___f_367_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_368_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_varMap_366_);
v___x_369_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_367_, v___x_368_, v_varMap_366_, v_fvarId_363_);
v___x_370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_370_, 0, v___x_369_);
return v___x_370_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___boxed(lean_object* v_fvarId_371_, lean_object* v_a_372_, lean_object* v_a_373_){
_start:
{
lean_object* v_res_374_; 
v_res_374_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg(v_fvarId_371_, v_a_372_);
lean_dec_ref(v_a_372_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo(lean_object* v_fvarId_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_){
_start:
{
lean_object* v_varMap_383_; lean_object* v___f_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; 
v_varMap_383_ = lean_ctor_get(v_a_376_, 3);
v___f_384_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_385_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_varMap_383_);
v___x_386_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_384_, v___x_385_, v_varMap_383_, v_fvarId_375_);
v___x_387_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_387_, 0, v___x_386_);
return v___x_387_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___boxed(lean_object* v_fvarId_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_){
_start:
{
lean_object* v_res_396_; 
v_res_396_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo(v_fvarId_388_, v_a_389_, v_a_390_, v_a_391_, v_a_392_, v_a_393_, v_a_394_);
lean_dec(v_a_394_);
lean_dec_ref(v_a_393_);
lean_dec(v_a_392_);
lean_dec_ref(v_a_391_);
lean_dec(v_a_390_);
lean_dec_ref(v_a_389_);
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg(lean_object* v_fvarId_397_, lean_object* v_a_398_){
_start:
{
lean_object* v_jpLiveVarMap_400_; lean_object* v___f_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; 
v_jpLiveVarMap_400_ = lean_ctor_get(v_a_398_, 4);
v___f_401_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_402_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
lean_inc(v_jpLiveVarMap_400_);
v___x_403_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_401_, v___x_402_, v_jpLiveVarMap_400_, v_fvarId_397_);
v___x_404_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_404_, 0, v___x_403_);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg___boxed(lean_object* v_fvarId_405_, lean_object* v_a_406_, lean_object* v_a_407_){
_start:
{
lean_object* v_res_408_; 
v_res_408_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg(v_fvarId_405_, v_a_406_);
lean_dec_ref(v_a_406_);
return v_res_408_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars(lean_object* v_fvarId_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_){
_start:
{
lean_object* v_jpLiveVarMap_417_; lean_object* v___f_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; 
v_jpLiveVarMap_417_ = lean_ctor_get(v_a_410_, 4);
v___f_418_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_419_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
lean_inc(v_jpLiveVarMap_417_);
v___x_420_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_418_, v___x_419_, v_jpLiveVarMap_417_, v_fvarId_409_);
v___x_421_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_421_, 0, v___x_420_);
return v___x_421_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___boxed(lean_object* v_fvarId_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_){
_start:
{
lean_object* v_res_430_; 
v_res_430_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars(v_fvarId_422_, v_a_423_, v_a_424_, v_a_425_, v_a_426_, v_a_427_, v_a_428_);
lean_dec(v_a_428_);
lean_dec_ref(v_a_427_);
lean_dec(v_a_426_);
lean_dec_ref(v_a_425_);
lean_dec(v_a_424_);
lean_dec_ref(v_a_423_);
return v_res_430_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg(lean_object* v_fvarId_431_, lean_object* v_a_432_){
_start:
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v_vars_437_; uint8_t v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; 
v___x_434_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_435_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_436_ = lean_st_ref_get(v_a_432_);
v_vars_437_ = lean_ctor_get(v___x_436_, 0);
lean_inc_ref(v_vars_437_);
lean_dec(v___x_436_);
v___x_438_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_434_, v___x_435_, v_vars_437_, v_fvarId_431_);
lean_dec_ref(v_vars_437_);
v___x_439_ = lean_box(v___x_438_);
v___x_440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_440_, 0, v___x_439_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg___boxed(lean_object* v_fvarId_441_, lean_object* v_a_442_, lean_object* v_a_443_){
_start:
{
lean_object* v_res_444_; 
v_res_444_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg(v_fvarId_441_, v_a_442_);
lean_dec(v_a_442_);
return v_res_444_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive(lean_object* v_fvarId_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_){
_start:
{
lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v_vars_456_; uint8_t v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
v___x_453_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_454_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_455_ = lean_st_ref_get(v_a_447_);
v_vars_456_ = lean_ctor_get(v___x_455_, 0);
lean_inc_ref(v_vars_456_);
lean_dec(v___x_455_);
v___x_457_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_453_, v___x_454_, v_vars_456_, v_fvarId_445_);
lean_dec_ref(v_vars_456_);
v___x_458_ = lean_box(v___x_457_);
v___x_459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_459_, 0, v___x_458_);
return v___x_459_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___boxed(lean_object* v_fvarId_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_){
_start:
{
lean_object* v_res_468_; 
v_res_468_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive(v_fvarId_460_, v_a_461_, v_a_462_, v_a_463_, v_a_464_, v_a_465_, v_a_466_);
lean_dec(v_a_466_);
lean_dec_ref(v_a_465_);
lean_dec(v_a_464_);
lean_dec_ref(v_a_463_);
lean_dec(v_a_462_);
lean_dec_ref(v_a_461_);
return v_res_468_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg(lean_object* v_fvarId_469_, lean_object* v_a_470_){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v_borrows_475_; uint8_t v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; 
v___x_472_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_473_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_474_ = lean_st_ref_get(v_a_470_);
v_borrows_475_ = lean_ctor_get(v___x_474_, 1);
lean_inc_ref(v_borrows_475_);
lean_dec(v___x_474_);
v___x_476_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_472_, v___x_473_, v_borrows_475_, v_fvarId_469_);
lean_dec_ref(v_borrows_475_);
v___x_477_ = lean_box(v___x_476_);
v___x_478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_478_, 0, v___x_477_);
return v___x_478_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg___boxed(lean_object* v_fvarId_479_, lean_object* v_a_480_, lean_object* v_a_481_){
_start:
{
lean_object* v_res_482_; 
v_res_482_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg(v_fvarId_479_, v_a_480_);
lean_dec(v_a_480_);
return v_res_482_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed(lean_object* v_fvarId_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_){
_start:
{
lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v_borrows_494_; uint8_t v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; 
v___x_491_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_492_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_493_ = lean_st_ref_get(v_a_485_);
v_borrows_494_ = lean_ctor_get(v___x_493_, 1);
lean_inc_ref(v_borrows_494_);
lean_dec(v___x_493_);
v___x_495_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_491_, v___x_492_, v_borrows_494_, v_fvarId_483_);
lean_dec_ref(v_borrows_494_);
v___x_496_ = lean_box(v___x_495_);
v___x_497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_497_, 0, v___x_496_);
return v___x_497_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___boxed(lean_object* v_fvarId_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_){
_start:
{
lean_object* v_res_506_; 
v_res_506_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed(v_fvarId_498_, v_a_499_, v_a_500_, v_a_501_, v_a_502_, v_a_503_, v_a_504_);
lean_dec(v_a_504_);
lean_dec_ref(v_a_503_);
lean_dec(v_a_502_);
lean_dec_ref(v_a_501_);
lean_dec(v_a_500_);
lean_dec_ref(v_a_499_);
return v_res_506_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg(lean_object* v_f_507_, lean_object* v_a_508_){
_start:
{
lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; 
v___x_510_ = lean_st_ref_take(v_a_508_);
v___x_511_ = lean_box(0);
v___x_512_ = lean_apply_1(v_f_507_, v___x_510_);
v___x_513_ = lean_st_ref_put(v_a_508_, v___x_512_);
v___x_514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_514_, 0, v___x_511_);
return v___x_514_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg___boxed(lean_object* v_f_515_, lean_object* v_a_516_, lean_object* v_a_517_){
_start:
{
lean_object* v_res_518_; 
v_res_518_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg(v_f_515_, v_a_516_);
lean_dec(v_a_516_);
return v_res_518_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive(lean_object* v_f_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_){
_start:
{
lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; 
v___x_527_ = lean_st_ref_take(v_a_521_);
v___x_528_ = lean_box(0);
v___x_529_ = lean_apply_1(v_f_519_, v___x_527_);
v___x_530_ = lean_st_ref_put(v_a_521_, v___x_529_);
v___x_531_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_531_, 0, v___x_528_);
return v___x_531_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___boxed(lean_object* v_f_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_){
_start:
{
lean_object* v_res_540_; 
v_res_540_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive(v_f_532_, v_a_533_, v_a_534_, v_a_535_, v_a_536_, v_a_537_, v_a_538_);
lean_dec(v_a_538_);
lean_dec_ref(v_a_537_);
lean_dec(v_a_536_);
lean_dec_ref(v_a_535_);
lean_dec(v_a_534_);
lean_dec_ref(v_a_533_);
return v_res_540_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__0(lean_object* v_child_541_, lean_object* v_k_542_, lean_object* v_t_543_){
_start:
{
if (lean_obj_tag(v_t_543_) == 0)
{
lean_object* v_size_544_; lean_object* v_k_545_; lean_object* v_v_546_; lean_object* v_l_547_; lean_object* v_r_548_; lean_object* v___x_550_; uint8_t v_isShared_551_; uint8_t v_isSharedCheck_574_; 
v_size_544_ = lean_ctor_get(v_t_543_, 0);
v_k_545_ = lean_ctor_get(v_t_543_, 1);
v_v_546_ = lean_ctor_get(v_t_543_, 2);
v_l_547_ = lean_ctor_get(v_t_543_, 3);
v_r_548_ = lean_ctor_get(v_t_543_, 4);
v_isSharedCheck_574_ = !lean_is_exclusive(v_t_543_);
if (v_isSharedCheck_574_ == 0)
{
v___x_550_ = v_t_543_;
v_isShared_551_ = v_isSharedCheck_574_;
goto v_resetjp_549_;
}
else
{
lean_inc(v_r_548_);
lean_inc(v_l_547_);
lean_inc(v_v_546_);
lean_inc(v_k_545_);
lean_inc(v_size_544_);
lean_dec(v_t_543_);
v___x_550_ = lean_box(0);
v_isShared_551_ = v_isSharedCheck_574_;
goto v_resetjp_549_;
}
v_resetjp_549_:
{
uint8_t v___x_552_; 
v___x_552_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_542_, v_k_545_);
switch(v___x_552_)
{
case 0:
{
lean_object* v___x_553_; lean_object* v___x_555_; 
v___x_553_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__0(v_child_541_, v_k_542_, v_l_547_);
if (v_isShared_551_ == 0)
{
lean_ctor_set(v___x_550_, 3, v___x_553_);
v___x_555_ = v___x_550_;
goto v_reusejp_554_;
}
else
{
lean_object* v_reuseFailAlloc_556_; 
v_reuseFailAlloc_556_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_556_, 0, v_size_544_);
lean_ctor_set(v_reuseFailAlloc_556_, 1, v_k_545_);
lean_ctor_set(v_reuseFailAlloc_556_, 2, v_v_546_);
lean_ctor_set(v_reuseFailAlloc_556_, 3, v___x_553_);
lean_ctor_set(v_reuseFailAlloc_556_, 4, v_r_548_);
v___x_555_ = v_reuseFailAlloc_556_;
goto v_reusejp_554_;
}
v_reusejp_554_:
{
return v___x_555_;
}
}
case 1:
{
lean_object* v_parents_557_; lean_object* v_children_558_; lean_object* v___x_560_; uint8_t v_isShared_561_; uint8_t v_isSharedCheck_569_; 
lean_dec(v_k_545_);
v_parents_557_ = lean_ctor_get(v_v_546_, 0);
v_children_558_ = lean_ctor_get(v_v_546_, 1);
v_isSharedCheck_569_ = !lean_is_exclusive(v_v_546_);
if (v_isSharedCheck_569_ == 0)
{
v___x_560_ = v_v_546_;
v_isShared_561_ = v_isSharedCheck_569_;
goto v_resetjp_559_;
}
else
{
lean_inc(v_children_558_);
lean_inc(v_parents_557_);
lean_dec(v_v_546_);
v___x_560_ = lean_box(0);
v_isShared_561_ = v_isSharedCheck_569_;
goto v_resetjp_559_;
}
v_resetjp_559_:
{
lean_object* v___x_562_; lean_object* v___x_564_; 
v___x_562_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_562_, 0, v_child_541_);
lean_ctor_set(v___x_562_, 1, v_children_558_);
if (v_isShared_561_ == 0)
{
lean_ctor_set(v___x_560_, 1, v___x_562_);
v___x_564_ = v___x_560_;
goto v_reusejp_563_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v_parents_557_);
lean_ctor_set(v_reuseFailAlloc_568_, 1, v___x_562_);
v___x_564_ = v_reuseFailAlloc_568_;
goto v_reusejp_563_;
}
v_reusejp_563_:
{
lean_object* v___x_566_; 
if (v_isShared_551_ == 0)
{
lean_ctor_set(v___x_550_, 2, v___x_564_);
lean_ctor_set(v___x_550_, 1, v_k_542_);
v___x_566_ = v___x_550_;
goto v_reusejp_565_;
}
else
{
lean_object* v_reuseFailAlloc_567_; 
v_reuseFailAlloc_567_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_567_, 0, v_size_544_);
lean_ctor_set(v_reuseFailAlloc_567_, 1, v_k_542_);
lean_ctor_set(v_reuseFailAlloc_567_, 2, v___x_564_);
lean_ctor_set(v_reuseFailAlloc_567_, 3, v_l_547_);
lean_ctor_set(v_reuseFailAlloc_567_, 4, v_r_548_);
v___x_566_ = v_reuseFailAlloc_567_;
goto v_reusejp_565_;
}
v_reusejp_565_:
{
return v___x_566_;
}
}
}
}
default: 
{
lean_object* v___x_570_; lean_object* v___x_572_; 
v___x_570_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__0(v_child_541_, v_k_542_, v_r_548_);
if (v_isShared_551_ == 0)
{
lean_ctor_set(v___x_550_, 4, v___x_570_);
v___x_572_ = v___x_550_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v_size_544_);
lean_ctor_set(v_reuseFailAlloc_573_, 1, v_k_545_);
lean_ctor_set(v_reuseFailAlloc_573_, 2, v_v_546_);
lean_ctor_set(v_reuseFailAlloc_573_, 3, v_l_547_);
lean_ctor_set(v_reuseFailAlloc_573_, 4, v___x_570_);
v___x_572_ = v_reuseFailAlloc_573_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
return v___x_572_;
}
}
}
}
}
else
{
lean_dec(v_k_542_);
lean_dec(v_child_541_);
return v_t_543_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3(lean_object* v_child_575_, lean_object* v_as_576_, size_t v_i_577_, size_t v_stop_578_, lean_object* v_b_579_){
_start:
{
uint8_t v___x_580_; 
v___x_580_ = lean_usize_dec_eq(v_i_577_, v_stop_578_);
if (v___x_580_ == 0)
{
lean_object* v___x_581_; lean_object* v___x_582_; size_t v___x_583_; size_t v___x_584_; 
v___x_581_ = lean_array_uget_borrowed(v_as_576_, v_i_577_);
lean_inc(v___x_581_);
lean_inc(v_child_575_);
v___x_582_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__0(v_child_575_, v___x_581_, v_b_579_);
v___x_583_ = ((size_t)1ULL);
v___x_584_ = lean_usize_add(v_i_577_, v___x_583_);
v_i_577_ = v___x_584_;
v_b_579_ = v___x_582_;
goto _start;
}
else
{
lean_dec(v_child_575_);
return v_b_579_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3___boxed(lean_object* v_child_586_, lean_object* v_as_587_, lean_object* v_i_588_, lean_object* v_stop_589_, lean_object* v_b_590_){
_start:
{
size_t v_i_boxed_591_; size_t v_stop_boxed_592_; lean_object* v_res_593_; 
v_i_boxed_591_ = lean_unbox_usize(v_i_588_);
lean_dec(v_i_588_);
v_stop_boxed_592_ = lean_unbox_usize(v_stop_589_);
lean_dec(v_stop_589_);
v_res_593_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3(v_child_586_, v_as_587_, v_i_boxed_591_, v_stop_boxed_592_, v_b_590_);
lean_dec_ref(v_as_587_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(lean_object* v_k_594_, lean_object* v_v_595_, lean_object* v_t_596_){
_start:
{
if (lean_obj_tag(v_t_596_) == 0)
{
lean_object* v_size_597_; lean_object* v_k_598_; lean_object* v_v_599_; lean_object* v_l_600_; lean_object* v_r_601_; lean_object* v___x_603_; uint8_t v_isShared_604_; uint8_t v_isSharedCheck_881_; 
v_size_597_ = lean_ctor_get(v_t_596_, 0);
v_k_598_ = lean_ctor_get(v_t_596_, 1);
v_v_599_ = lean_ctor_get(v_t_596_, 2);
v_l_600_ = lean_ctor_get(v_t_596_, 3);
v_r_601_ = lean_ctor_get(v_t_596_, 4);
v_isSharedCheck_881_ = !lean_is_exclusive(v_t_596_);
if (v_isSharedCheck_881_ == 0)
{
v___x_603_ = v_t_596_;
v_isShared_604_ = v_isSharedCheck_881_;
goto v_resetjp_602_;
}
else
{
lean_inc(v_r_601_);
lean_inc(v_l_600_);
lean_inc(v_v_599_);
lean_inc(v_k_598_);
lean_inc(v_size_597_);
lean_dec(v_t_596_);
v___x_603_ = lean_box(0);
v_isShared_604_ = v_isSharedCheck_881_;
goto v_resetjp_602_;
}
v_resetjp_602_:
{
uint8_t v___x_605_; 
v___x_605_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_594_, v_k_598_);
switch(v___x_605_)
{
case 0:
{
lean_object* v_impl_606_; lean_object* v___x_607_; 
lean_dec(v_size_597_);
v_impl_606_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_k_594_, v_v_595_, v_l_600_);
v___x_607_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_601_) == 0)
{
lean_object* v_size_608_; lean_object* v_size_609_; lean_object* v_k_610_; lean_object* v_v_611_; lean_object* v_l_612_; lean_object* v_r_613_; lean_object* v___x_614_; lean_object* v___x_615_; uint8_t v___x_616_; 
v_size_608_ = lean_ctor_get(v_r_601_, 0);
v_size_609_ = lean_ctor_get(v_impl_606_, 0);
v_k_610_ = lean_ctor_get(v_impl_606_, 1);
v_v_611_ = lean_ctor_get(v_impl_606_, 2);
v_l_612_ = lean_ctor_get(v_impl_606_, 3);
v_r_613_ = lean_ctor_get(v_impl_606_, 4);
lean_inc(v_r_613_);
v___x_614_ = lean_unsigned_to_nat(3u);
v___x_615_ = lean_nat_mul(v___x_614_, v_size_608_);
v___x_616_ = lean_nat_dec_lt(v___x_615_, v_size_609_);
lean_dec(v___x_615_);
if (v___x_616_ == 0)
{
lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_620_; 
lean_dec(v_r_613_);
v___x_617_ = lean_nat_add(v___x_607_, v_size_609_);
v___x_618_ = lean_nat_add(v___x_617_, v_size_608_);
lean_dec(v___x_617_);
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 3, v_impl_606_);
lean_ctor_set(v___x_603_, 0, v___x_618_);
v___x_620_ = v___x_603_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v___x_618_);
lean_ctor_set(v_reuseFailAlloc_621_, 1, v_k_598_);
lean_ctor_set(v_reuseFailAlloc_621_, 2, v_v_599_);
lean_ctor_set(v_reuseFailAlloc_621_, 3, v_impl_606_);
lean_ctor_set(v_reuseFailAlloc_621_, 4, v_r_601_);
v___x_620_ = v_reuseFailAlloc_621_;
goto v_reusejp_619_;
}
v_reusejp_619_:
{
return v___x_620_;
}
}
else
{
lean_object* v___x_623_; uint8_t v_isShared_624_; uint8_t v_isSharedCheck_687_; 
lean_inc(v_l_612_);
lean_inc(v_v_611_);
lean_inc(v_k_610_);
lean_inc(v_size_609_);
v_isSharedCheck_687_ = !lean_is_exclusive(v_impl_606_);
if (v_isSharedCheck_687_ == 0)
{
lean_object* v_unused_688_; lean_object* v_unused_689_; lean_object* v_unused_690_; lean_object* v_unused_691_; lean_object* v_unused_692_; 
v_unused_688_ = lean_ctor_get(v_impl_606_, 4);
lean_dec(v_unused_688_);
v_unused_689_ = lean_ctor_get(v_impl_606_, 3);
lean_dec(v_unused_689_);
v_unused_690_ = lean_ctor_get(v_impl_606_, 2);
lean_dec(v_unused_690_);
v_unused_691_ = lean_ctor_get(v_impl_606_, 1);
lean_dec(v_unused_691_);
v_unused_692_ = lean_ctor_get(v_impl_606_, 0);
lean_dec(v_unused_692_);
v___x_623_ = v_impl_606_;
v_isShared_624_ = v_isSharedCheck_687_;
goto v_resetjp_622_;
}
else
{
lean_dec(v_impl_606_);
v___x_623_ = lean_box(0);
v_isShared_624_ = v_isSharedCheck_687_;
goto v_resetjp_622_;
}
v_resetjp_622_:
{
lean_object* v_size_625_; lean_object* v_size_626_; lean_object* v_k_627_; lean_object* v_v_628_; lean_object* v_l_629_; lean_object* v_r_630_; lean_object* v___x_631_; lean_object* v___x_632_; uint8_t v___x_633_; 
v_size_625_ = lean_ctor_get(v_l_612_, 0);
v_size_626_ = lean_ctor_get(v_r_613_, 0);
v_k_627_ = lean_ctor_get(v_r_613_, 1);
v_v_628_ = lean_ctor_get(v_r_613_, 2);
v_l_629_ = lean_ctor_get(v_r_613_, 3);
v_r_630_ = lean_ctor_get(v_r_613_, 4);
v___x_631_ = lean_unsigned_to_nat(2u);
v___x_632_ = lean_nat_mul(v___x_631_, v_size_625_);
v___x_633_ = lean_nat_dec_lt(v_size_626_, v___x_632_);
lean_dec(v___x_632_);
if (v___x_633_ == 0)
{
lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_662_; 
lean_inc(v_r_630_);
lean_inc(v_l_629_);
lean_inc(v_v_628_);
lean_inc(v_k_627_);
v_isSharedCheck_662_ = !lean_is_exclusive(v_r_613_);
if (v_isSharedCheck_662_ == 0)
{
lean_object* v_unused_663_; lean_object* v_unused_664_; lean_object* v_unused_665_; lean_object* v_unused_666_; lean_object* v_unused_667_; 
v_unused_663_ = lean_ctor_get(v_r_613_, 4);
lean_dec(v_unused_663_);
v_unused_664_ = lean_ctor_get(v_r_613_, 3);
lean_dec(v_unused_664_);
v_unused_665_ = lean_ctor_get(v_r_613_, 2);
lean_dec(v_unused_665_);
v_unused_666_ = lean_ctor_get(v_r_613_, 1);
lean_dec(v_unused_666_);
v_unused_667_ = lean_ctor_get(v_r_613_, 0);
lean_dec(v_unused_667_);
v___x_635_ = v_r_613_;
v_isShared_636_ = v_isSharedCheck_662_;
goto v_resetjp_634_;
}
else
{
lean_dec(v_r_613_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_662_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___y_640_; lean_object* v___y_641_; lean_object* v___y_642_; lean_object* v___x_650_; lean_object* v___y_652_; 
v___x_637_ = lean_nat_add(v___x_607_, v_size_609_);
lean_dec(v_size_609_);
v___x_638_ = lean_nat_add(v___x_637_, v_size_608_);
lean_dec(v___x_637_);
v___x_650_ = lean_nat_add(v___x_607_, v_size_625_);
if (lean_obj_tag(v_l_629_) == 0)
{
lean_object* v_size_660_; 
v_size_660_ = lean_ctor_get(v_l_629_, 0);
lean_inc(v_size_660_);
v___y_652_ = v_size_660_;
goto v___jp_651_;
}
else
{
lean_object* v___x_661_; 
v___x_661_ = lean_unsigned_to_nat(0u);
v___y_652_ = v___x_661_;
goto v___jp_651_;
}
v___jp_639_:
{
lean_object* v___x_643_; lean_object* v___x_645_; 
v___x_643_ = lean_nat_add(v___y_641_, v___y_642_);
lean_dec(v___y_642_);
lean_dec(v___y_641_);
if (v_isShared_636_ == 0)
{
lean_ctor_set(v___x_635_, 4, v_r_601_);
lean_ctor_set(v___x_635_, 3, v_r_630_);
lean_ctor_set(v___x_635_, 2, v_v_599_);
lean_ctor_set(v___x_635_, 1, v_k_598_);
lean_ctor_set(v___x_635_, 0, v___x_643_);
v___x_645_ = v___x_635_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v___x_643_);
lean_ctor_set(v_reuseFailAlloc_649_, 1, v_k_598_);
lean_ctor_set(v_reuseFailAlloc_649_, 2, v_v_599_);
lean_ctor_set(v_reuseFailAlloc_649_, 3, v_r_630_);
lean_ctor_set(v_reuseFailAlloc_649_, 4, v_r_601_);
v___x_645_ = v_reuseFailAlloc_649_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
lean_object* v___x_647_; 
if (v_isShared_624_ == 0)
{
lean_ctor_set(v___x_623_, 4, v___x_645_);
lean_ctor_set(v___x_623_, 3, v___y_640_);
lean_ctor_set(v___x_623_, 2, v_v_628_);
lean_ctor_set(v___x_623_, 1, v_k_627_);
lean_ctor_set(v___x_623_, 0, v___x_638_);
v___x_647_ = v___x_623_;
goto v_reusejp_646_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v___x_638_);
lean_ctor_set(v_reuseFailAlloc_648_, 1, v_k_627_);
lean_ctor_set(v_reuseFailAlloc_648_, 2, v_v_628_);
lean_ctor_set(v_reuseFailAlloc_648_, 3, v___y_640_);
lean_ctor_set(v_reuseFailAlloc_648_, 4, v___x_645_);
v___x_647_ = v_reuseFailAlloc_648_;
goto v_reusejp_646_;
}
v_reusejp_646_:
{
return v___x_647_;
}
}
}
v___jp_651_:
{
lean_object* v___x_653_; lean_object* v___x_655_; 
v___x_653_ = lean_nat_add(v___x_650_, v___y_652_);
lean_dec(v___y_652_);
lean_dec(v___x_650_);
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 4, v_l_629_);
lean_ctor_set(v___x_603_, 3, v_l_612_);
lean_ctor_set(v___x_603_, 2, v_v_611_);
lean_ctor_set(v___x_603_, 1, v_k_610_);
lean_ctor_set(v___x_603_, 0, v___x_653_);
v___x_655_ = v___x_603_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v___x_653_);
lean_ctor_set(v_reuseFailAlloc_659_, 1, v_k_610_);
lean_ctor_set(v_reuseFailAlloc_659_, 2, v_v_611_);
lean_ctor_set(v_reuseFailAlloc_659_, 3, v_l_612_);
lean_ctor_set(v_reuseFailAlloc_659_, 4, v_l_629_);
v___x_655_ = v_reuseFailAlloc_659_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
lean_object* v___x_656_; 
v___x_656_ = lean_nat_add(v___x_607_, v_size_608_);
if (lean_obj_tag(v_r_630_) == 0)
{
lean_object* v_size_657_; 
v_size_657_ = lean_ctor_get(v_r_630_, 0);
lean_inc(v_size_657_);
v___y_640_ = v___x_655_;
v___y_641_ = v___x_656_;
v___y_642_ = v_size_657_;
goto v___jp_639_;
}
else
{
lean_object* v___x_658_; 
v___x_658_ = lean_unsigned_to_nat(0u);
v___y_640_ = v___x_655_;
v___y_641_ = v___x_656_;
v___y_642_ = v___x_658_;
goto v___jp_639_;
}
}
}
}
}
else
{
lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_673_; 
lean_del_object(v___x_603_);
v___x_668_ = lean_nat_add(v___x_607_, v_size_609_);
lean_dec(v_size_609_);
v___x_669_ = lean_nat_add(v___x_668_, v_size_608_);
lean_dec(v___x_668_);
v___x_670_ = lean_nat_add(v___x_607_, v_size_608_);
v___x_671_ = lean_nat_add(v___x_670_, v_size_626_);
lean_dec(v___x_670_);
lean_inc_ref(v_r_601_);
if (v_isShared_624_ == 0)
{
lean_ctor_set(v___x_623_, 4, v_r_601_);
lean_ctor_set(v___x_623_, 3, v_r_613_);
lean_ctor_set(v___x_623_, 2, v_v_599_);
lean_ctor_set(v___x_623_, 1, v_k_598_);
lean_ctor_set(v___x_623_, 0, v___x_671_);
v___x_673_ = v___x_623_;
goto v_reusejp_672_;
}
else
{
lean_object* v_reuseFailAlloc_686_; 
v_reuseFailAlloc_686_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_686_, 0, v___x_671_);
lean_ctor_set(v_reuseFailAlloc_686_, 1, v_k_598_);
lean_ctor_set(v_reuseFailAlloc_686_, 2, v_v_599_);
lean_ctor_set(v_reuseFailAlloc_686_, 3, v_r_613_);
lean_ctor_set(v_reuseFailAlloc_686_, 4, v_r_601_);
v___x_673_ = v_reuseFailAlloc_686_;
goto v_reusejp_672_;
}
v_reusejp_672_:
{
lean_object* v___x_675_; uint8_t v_isShared_676_; uint8_t v_isSharedCheck_680_; 
v_isSharedCheck_680_ = !lean_is_exclusive(v_r_601_);
if (v_isSharedCheck_680_ == 0)
{
lean_object* v_unused_681_; lean_object* v_unused_682_; lean_object* v_unused_683_; lean_object* v_unused_684_; lean_object* v_unused_685_; 
v_unused_681_ = lean_ctor_get(v_r_601_, 4);
lean_dec(v_unused_681_);
v_unused_682_ = lean_ctor_get(v_r_601_, 3);
lean_dec(v_unused_682_);
v_unused_683_ = lean_ctor_get(v_r_601_, 2);
lean_dec(v_unused_683_);
v_unused_684_ = lean_ctor_get(v_r_601_, 1);
lean_dec(v_unused_684_);
v_unused_685_ = lean_ctor_get(v_r_601_, 0);
lean_dec(v_unused_685_);
v___x_675_ = v_r_601_;
v_isShared_676_ = v_isSharedCheck_680_;
goto v_resetjp_674_;
}
else
{
lean_dec(v_r_601_);
v___x_675_ = lean_box(0);
v_isShared_676_ = v_isSharedCheck_680_;
goto v_resetjp_674_;
}
v_resetjp_674_:
{
lean_object* v___x_678_; 
if (v_isShared_676_ == 0)
{
lean_ctor_set(v___x_675_, 4, v___x_673_);
lean_ctor_set(v___x_675_, 3, v_l_612_);
lean_ctor_set(v___x_675_, 2, v_v_611_);
lean_ctor_set(v___x_675_, 1, v_k_610_);
lean_ctor_set(v___x_675_, 0, v___x_669_);
v___x_678_ = v___x_675_;
goto v_reusejp_677_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v___x_669_);
lean_ctor_set(v_reuseFailAlloc_679_, 1, v_k_610_);
lean_ctor_set(v_reuseFailAlloc_679_, 2, v_v_611_);
lean_ctor_set(v_reuseFailAlloc_679_, 3, v_l_612_);
lean_ctor_set(v_reuseFailAlloc_679_, 4, v___x_673_);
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
}
else
{
lean_object* v_l_693_; 
v_l_693_ = lean_ctor_get(v_impl_606_, 3);
if (lean_obj_tag(v_l_693_) == 0)
{
lean_object* v_r_694_; lean_object* v_k_695_; lean_object* v_v_696_; lean_object* v___x_698_; uint8_t v_isShared_699_; uint8_t v_isSharedCheck_707_; 
lean_inc_ref(v_l_693_);
v_r_694_ = lean_ctor_get(v_impl_606_, 4);
v_k_695_ = lean_ctor_get(v_impl_606_, 1);
v_v_696_ = lean_ctor_get(v_impl_606_, 2);
v_isSharedCheck_707_ = !lean_is_exclusive(v_impl_606_);
if (v_isSharedCheck_707_ == 0)
{
lean_object* v_unused_708_; lean_object* v_unused_709_; 
v_unused_708_ = lean_ctor_get(v_impl_606_, 3);
lean_dec(v_unused_708_);
v_unused_709_ = lean_ctor_get(v_impl_606_, 0);
lean_dec(v_unused_709_);
v___x_698_ = v_impl_606_;
v_isShared_699_ = v_isSharedCheck_707_;
goto v_resetjp_697_;
}
else
{
lean_inc(v_r_694_);
lean_inc(v_v_696_);
lean_inc(v_k_695_);
lean_dec(v_impl_606_);
v___x_698_ = lean_box(0);
v_isShared_699_ = v_isSharedCheck_707_;
goto v_resetjp_697_;
}
v_resetjp_697_:
{
lean_object* v___x_700_; lean_object* v___x_702_; 
v___x_700_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_694_);
if (v_isShared_699_ == 0)
{
lean_ctor_set(v___x_698_, 3, v_r_694_);
lean_ctor_set(v___x_698_, 2, v_v_599_);
lean_ctor_set(v___x_698_, 1, v_k_598_);
lean_ctor_set(v___x_698_, 0, v___x_607_);
v___x_702_ = v___x_698_;
goto v_reusejp_701_;
}
else
{
lean_object* v_reuseFailAlloc_706_; 
v_reuseFailAlloc_706_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_706_, 0, v___x_607_);
lean_ctor_set(v_reuseFailAlloc_706_, 1, v_k_598_);
lean_ctor_set(v_reuseFailAlloc_706_, 2, v_v_599_);
lean_ctor_set(v_reuseFailAlloc_706_, 3, v_r_694_);
lean_ctor_set(v_reuseFailAlloc_706_, 4, v_r_694_);
v___x_702_ = v_reuseFailAlloc_706_;
goto v_reusejp_701_;
}
v_reusejp_701_:
{
lean_object* v___x_704_; 
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 4, v___x_702_);
lean_ctor_set(v___x_603_, 3, v_l_693_);
lean_ctor_set(v___x_603_, 2, v_v_696_);
lean_ctor_set(v___x_603_, 1, v_k_695_);
lean_ctor_set(v___x_603_, 0, v___x_700_);
v___x_704_ = v___x_603_;
goto v_reusejp_703_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v___x_700_);
lean_ctor_set(v_reuseFailAlloc_705_, 1, v_k_695_);
lean_ctor_set(v_reuseFailAlloc_705_, 2, v_v_696_);
lean_ctor_set(v_reuseFailAlloc_705_, 3, v_l_693_);
lean_ctor_set(v_reuseFailAlloc_705_, 4, v___x_702_);
v___x_704_ = v_reuseFailAlloc_705_;
goto v_reusejp_703_;
}
v_reusejp_703_:
{
return v___x_704_;
}
}
}
}
else
{
lean_object* v_r_710_; 
v_r_710_ = lean_ctor_get(v_impl_606_, 4);
lean_inc(v_r_710_);
if (lean_obj_tag(v_r_710_) == 0)
{
lean_object* v_k_711_; lean_object* v_v_712_; lean_object* v___x_714_; uint8_t v_isShared_715_; uint8_t v_isSharedCheck_735_; 
lean_inc(v_l_693_);
v_k_711_ = lean_ctor_get(v_impl_606_, 1);
v_v_712_ = lean_ctor_get(v_impl_606_, 2);
v_isSharedCheck_735_ = !lean_is_exclusive(v_impl_606_);
if (v_isSharedCheck_735_ == 0)
{
lean_object* v_unused_736_; lean_object* v_unused_737_; lean_object* v_unused_738_; 
v_unused_736_ = lean_ctor_get(v_impl_606_, 4);
lean_dec(v_unused_736_);
v_unused_737_ = lean_ctor_get(v_impl_606_, 3);
lean_dec(v_unused_737_);
v_unused_738_ = lean_ctor_get(v_impl_606_, 0);
lean_dec(v_unused_738_);
v___x_714_ = v_impl_606_;
v_isShared_715_ = v_isSharedCheck_735_;
goto v_resetjp_713_;
}
else
{
lean_inc(v_v_712_);
lean_inc(v_k_711_);
lean_dec(v_impl_606_);
v___x_714_ = lean_box(0);
v_isShared_715_ = v_isSharedCheck_735_;
goto v_resetjp_713_;
}
v_resetjp_713_:
{
lean_object* v_k_716_; lean_object* v_v_717_; lean_object* v___x_719_; uint8_t v_isShared_720_; uint8_t v_isSharedCheck_731_; 
v_k_716_ = lean_ctor_get(v_r_710_, 1);
v_v_717_ = lean_ctor_get(v_r_710_, 2);
v_isSharedCheck_731_ = !lean_is_exclusive(v_r_710_);
if (v_isSharedCheck_731_ == 0)
{
lean_object* v_unused_732_; lean_object* v_unused_733_; lean_object* v_unused_734_; 
v_unused_732_ = lean_ctor_get(v_r_710_, 4);
lean_dec(v_unused_732_);
v_unused_733_ = lean_ctor_get(v_r_710_, 3);
lean_dec(v_unused_733_);
v_unused_734_ = lean_ctor_get(v_r_710_, 0);
lean_dec(v_unused_734_);
v___x_719_ = v_r_710_;
v_isShared_720_ = v_isSharedCheck_731_;
goto v_resetjp_718_;
}
else
{
lean_inc(v_v_717_);
lean_inc(v_k_716_);
lean_dec(v_r_710_);
v___x_719_ = lean_box(0);
v_isShared_720_ = v_isSharedCheck_731_;
goto v_resetjp_718_;
}
v_resetjp_718_:
{
lean_object* v___x_721_; lean_object* v___x_723_; 
v___x_721_ = lean_unsigned_to_nat(3u);
if (v_isShared_720_ == 0)
{
lean_ctor_set(v___x_719_, 4, v_l_693_);
lean_ctor_set(v___x_719_, 3, v_l_693_);
lean_ctor_set(v___x_719_, 2, v_v_712_);
lean_ctor_set(v___x_719_, 1, v_k_711_);
lean_ctor_set(v___x_719_, 0, v___x_607_);
v___x_723_ = v___x_719_;
goto v_reusejp_722_;
}
else
{
lean_object* v_reuseFailAlloc_730_; 
v_reuseFailAlloc_730_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_730_, 0, v___x_607_);
lean_ctor_set(v_reuseFailAlloc_730_, 1, v_k_711_);
lean_ctor_set(v_reuseFailAlloc_730_, 2, v_v_712_);
lean_ctor_set(v_reuseFailAlloc_730_, 3, v_l_693_);
lean_ctor_set(v_reuseFailAlloc_730_, 4, v_l_693_);
v___x_723_ = v_reuseFailAlloc_730_;
goto v_reusejp_722_;
}
v_reusejp_722_:
{
lean_object* v___x_725_; 
if (v_isShared_715_ == 0)
{
lean_ctor_set(v___x_714_, 4, v_l_693_);
lean_ctor_set(v___x_714_, 2, v_v_599_);
lean_ctor_set(v___x_714_, 1, v_k_598_);
lean_ctor_set(v___x_714_, 0, v___x_607_);
v___x_725_ = v___x_714_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_729_; 
v_reuseFailAlloc_729_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_729_, 0, v___x_607_);
lean_ctor_set(v_reuseFailAlloc_729_, 1, v_k_598_);
lean_ctor_set(v_reuseFailAlloc_729_, 2, v_v_599_);
lean_ctor_set(v_reuseFailAlloc_729_, 3, v_l_693_);
lean_ctor_set(v_reuseFailAlloc_729_, 4, v_l_693_);
v___x_725_ = v_reuseFailAlloc_729_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
lean_object* v___x_727_; 
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 4, v___x_725_);
lean_ctor_set(v___x_603_, 3, v___x_723_);
lean_ctor_set(v___x_603_, 2, v_v_717_);
lean_ctor_set(v___x_603_, 1, v_k_716_);
lean_ctor_set(v___x_603_, 0, v___x_721_);
v___x_727_ = v___x_603_;
goto v_reusejp_726_;
}
else
{
lean_object* v_reuseFailAlloc_728_; 
v_reuseFailAlloc_728_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_728_, 0, v___x_721_);
lean_ctor_set(v_reuseFailAlloc_728_, 1, v_k_716_);
lean_ctor_set(v_reuseFailAlloc_728_, 2, v_v_717_);
lean_ctor_set(v_reuseFailAlloc_728_, 3, v___x_723_);
lean_ctor_set(v_reuseFailAlloc_728_, 4, v___x_725_);
v___x_727_ = v_reuseFailAlloc_728_;
goto v_reusejp_726_;
}
v_reusejp_726_:
{
return v___x_727_;
}
}
}
}
}
}
else
{
lean_object* v___x_739_; lean_object* v___x_741_; 
v___x_739_ = lean_unsigned_to_nat(2u);
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 4, v_r_710_);
lean_ctor_set(v___x_603_, 3, v_impl_606_);
lean_ctor_set(v___x_603_, 0, v___x_739_);
v___x_741_ = v___x_603_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v___x_739_);
lean_ctor_set(v_reuseFailAlloc_742_, 1, v_k_598_);
lean_ctor_set(v_reuseFailAlloc_742_, 2, v_v_599_);
lean_ctor_set(v_reuseFailAlloc_742_, 3, v_impl_606_);
lean_ctor_set(v_reuseFailAlloc_742_, 4, v_r_710_);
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
case 1:
{
lean_object* v___x_744_; 
lean_dec(v_v_599_);
lean_dec(v_k_598_);
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 2, v_v_595_);
lean_ctor_set(v___x_603_, 1, v_k_594_);
v___x_744_ = v___x_603_;
goto v_reusejp_743_;
}
else
{
lean_object* v_reuseFailAlloc_745_; 
v_reuseFailAlloc_745_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_745_, 0, v_size_597_);
lean_ctor_set(v_reuseFailAlloc_745_, 1, v_k_594_);
lean_ctor_set(v_reuseFailAlloc_745_, 2, v_v_595_);
lean_ctor_set(v_reuseFailAlloc_745_, 3, v_l_600_);
lean_ctor_set(v_reuseFailAlloc_745_, 4, v_r_601_);
v___x_744_ = v_reuseFailAlloc_745_;
goto v_reusejp_743_;
}
v_reusejp_743_:
{
return v___x_744_;
}
}
default: 
{
lean_object* v_impl_746_; lean_object* v___x_747_; 
lean_dec(v_size_597_);
v_impl_746_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_k_594_, v_v_595_, v_r_601_);
v___x_747_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_600_) == 0)
{
lean_object* v_size_748_; lean_object* v_size_749_; lean_object* v_k_750_; lean_object* v_v_751_; lean_object* v_l_752_; lean_object* v_r_753_; lean_object* v___x_754_; lean_object* v___x_755_; uint8_t v___x_756_; 
v_size_748_ = lean_ctor_get(v_l_600_, 0);
v_size_749_ = lean_ctor_get(v_impl_746_, 0);
v_k_750_ = lean_ctor_get(v_impl_746_, 1);
v_v_751_ = lean_ctor_get(v_impl_746_, 2);
v_l_752_ = lean_ctor_get(v_impl_746_, 3);
lean_inc(v_l_752_);
v_r_753_ = lean_ctor_get(v_impl_746_, 4);
v___x_754_ = lean_unsigned_to_nat(3u);
v___x_755_ = lean_nat_mul(v___x_754_, v_size_748_);
v___x_756_ = lean_nat_dec_lt(v___x_755_, v_size_749_);
lean_dec(v___x_755_);
if (v___x_756_ == 0)
{
lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_760_; 
lean_dec(v_l_752_);
v___x_757_ = lean_nat_add(v___x_747_, v_size_748_);
v___x_758_ = lean_nat_add(v___x_757_, v_size_749_);
lean_dec(v___x_757_);
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 4, v_impl_746_);
lean_ctor_set(v___x_603_, 0, v___x_758_);
v___x_760_ = v___x_603_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v___x_758_);
lean_ctor_set(v_reuseFailAlloc_761_, 1, v_k_598_);
lean_ctor_set(v_reuseFailAlloc_761_, 2, v_v_599_);
lean_ctor_set(v_reuseFailAlloc_761_, 3, v_l_600_);
lean_ctor_set(v_reuseFailAlloc_761_, 4, v_impl_746_);
v___x_760_ = v_reuseFailAlloc_761_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
return v___x_760_;
}
}
else
{
lean_object* v___x_763_; uint8_t v_isShared_764_; uint8_t v_isSharedCheck_825_; 
lean_inc(v_r_753_);
lean_inc(v_v_751_);
lean_inc(v_k_750_);
lean_inc(v_size_749_);
v_isSharedCheck_825_ = !lean_is_exclusive(v_impl_746_);
if (v_isSharedCheck_825_ == 0)
{
lean_object* v_unused_826_; lean_object* v_unused_827_; lean_object* v_unused_828_; lean_object* v_unused_829_; lean_object* v_unused_830_; 
v_unused_826_ = lean_ctor_get(v_impl_746_, 4);
lean_dec(v_unused_826_);
v_unused_827_ = lean_ctor_get(v_impl_746_, 3);
lean_dec(v_unused_827_);
v_unused_828_ = lean_ctor_get(v_impl_746_, 2);
lean_dec(v_unused_828_);
v_unused_829_ = lean_ctor_get(v_impl_746_, 1);
lean_dec(v_unused_829_);
v_unused_830_ = lean_ctor_get(v_impl_746_, 0);
lean_dec(v_unused_830_);
v___x_763_ = v_impl_746_;
v_isShared_764_ = v_isSharedCheck_825_;
goto v_resetjp_762_;
}
else
{
lean_dec(v_impl_746_);
v___x_763_ = lean_box(0);
v_isShared_764_ = v_isSharedCheck_825_;
goto v_resetjp_762_;
}
v_resetjp_762_:
{
lean_object* v_size_765_; lean_object* v_k_766_; lean_object* v_v_767_; lean_object* v_l_768_; lean_object* v_r_769_; lean_object* v_size_770_; lean_object* v___x_771_; lean_object* v___x_772_; uint8_t v___x_773_; 
v_size_765_ = lean_ctor_get(v_l_752_, 0);
v_k_766_ = lean_ctor_get(v_l_752_, 1);
v_v_767_ = lean_ctor_get(v_l_752_, 2);
v_l_768_ = lean_ctor_get(v_l_752_, 3);
v_r_769_ = lean_ctor_get(v_l_752_, 4);
v_size_770_ = lean_ctor_get(v_r_753_, 0);
v___x_771_ = lean_unsigned_to_nat(2u);
v___x_772_ = lean_nat_mul(v___x_771_, v_size_770_);
v___x_773_ = lean_nat_dec_lt(v_size_765_, v___x_772_);
lean_dec(v___x_772_);
if (v___x_773_ == 0)
{
lean_object* v___x_775_; uint8_t v_isShared_776_; uint8_t v_isSharedCheck_801_; 
lean_inc(v_r_769_);
lean_inc(v_l_768_);
lean_inc(v_v_767_);
lean_inc(v_k_766_);
v_isSharedCheck_801_ = !lean_is_exclusive(v_l_752_);
if (v_isSharedCheck_801_ == 0)
{
lean_object* v_unused_802_; lean_object* v_unused_803_; lean_object* v_unused_804_; lean_object* v_unused_805_; lean_object* v_unused_806_; 
v_unused_802_ = lean_ctor_get(v_l_752_, 4);
lean_dec(v_unused_802_);
v_unused_803_ = lean_ctor_get(v_l_752_, 3);
lean_dec(v_unused_803_);
v_unused_804_ = lean_ctor_get(v_l_752_, 2);
lean_dec(v_unused_804_);
v_unused_805_ = lean_ctor_get(v_l_752_, 1);
lean_dec(v_unused_805_);
v_unused_806_ = lean_ctor_get(v_l_752_, 0);
lean_dec(v_unused_806_);
v___x_775_ = v_l_752_;
v_isShared_776_ = v_isSharedCheck_801_;
goto v_resetjp_774_;
}
else
{
lean_dec(v_l_752_);
v___x_775_ = lean_box(0);
v_isShared_776_ = v_isSharedCheck_801_;
goto v_resetjp_774_;
}
v_resetjp_774_:
{
lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___y_780_; lean_object* v___y_781_; lean_object* v___y_782_; lean_object* v___y_791_; 
v___x_777_ = lean_nat_add(v___x_747_, v_size_748_);
v___x_778_ = lean_nat_add(v___x_777_, v_size_749_);
lean_dec(v_size_749_);
if (lean_obj_tag(v_l_768_) == 0)
{
lean_object* v_size_799_; 
v_size_799_ = lean_ctor_get(v_l_768_, 0);
lean_inc(v_size_799_);
v___y_791_ = v_size_799_;
goto v___jp_790_;
}
else
{
lean_object* v___x_800_; 
v___x_800_ = lean_unsigned_to_nat(0u);
v___y_791_ = v___x_800_;
goto v___jp_790_;
}
v___jp_779_:
{
lean_object* v___x_783_; lean_object* v___x_785_; 
v___x_783_ = lean_nat_add(v___y_781_, v___y_782_);
lean_dec(v___y_782_);
lean_dec(v___y_781_);
if (v_isShared_776_ == 0)
{
lean_ctor_set(v___x_775_, 4, v_r_753_);
lean_ctor_set(v___x_775_, 3, v_r_769_);
lean_ctor_set(v___x_775_, 2, v_v_751_);
lean_ctor_set(v___x_775_, 1, v_k_750_);
lean_ctor_set(v___x_775_, 0, v___x_783_);
v___x_785_ = v___x_775_;
goto v_reusejp_784_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v___x_783_);
lean_ctor_set(v_reuseFailAlloc_789_, 1, v_k_750_);
lean_ctor_set(v_reuseFailAlloc_789_, 2, v_v_751_);
lean_ctor_set(v_reuseFailAlloc_789_, 3, v_r_769_);
lean_ctor_set(v_reuseFailAlloc_789_, 4, v_r_753_);
v___x_785_ = v_reuseFailAlloc_789_;
goto v_reusejp_784_;
}
v_reusejp_784_:
{
lean_object* v___x_787_; 
if (v_isShared_764_ == 0)
{
lean_ctor_set(v___x_763_, 4, v___x_785_);
lean_ctor_set(v___x_763_, 3, v___y_780_);
lean_ctor_set(v___x_763_, 2, v_v_767_);
lean_ctor_set(v___x_763_, 1, v_k_766_);
lean_ctor_set(v___x_763_, 0, v___x_778_);
v___x_787_ = v___x_763_;
goto v_reusejp_786_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v___x_778_);
lean_ctor_set(v_reuseFailAlloc_788_, 1, v_k_766_);
lean_ctor_set(v_reuseFailAlloc_788_, 2, v_v_767_);
lean_ctor_set(v_reuseFailAlloc_788_, 3, v___y_780_);
lean_ctor_set(v_reuseFailAlloc_788_, 4, v___x_785_);
v___x_787_ = v_reuseFailAlloc_788_;
goto v_reusejp_786_;
}
v_reusejp_786_:
{
return v___x_787_;
}
}
}
v___jp_790_:
{
lean_object* v___x_792_; lean_object* v___x_794_; 
v___x_792_ = lean_nat_add(v___x_777_, v___y_791_);
lean_dec(v___y_791_);
lean_dec(v___x_777_);
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 4, v_l_768_);
lean_ctor_set(v___x_603_, 0, v___x_792_);
v___x_794_ = v___x_603_;
goto v_reusejp_793_;
}
else
{
lean_object* v_reuseFailAlloc_798_; 
v_reuseFailAlloc_798_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_798_, 0, v___x_792_);
lean_ctor_set(v_reuseFailAlloc_798_, 1, v_k_598_);
lean_ctor_set(v_reuseFailAlloc_798_, 2, v_v_599_);
lean_ctor_set(v_reuseFailAlloc_798_, 3, v_l_600_);
lean_ctor_set(v_reuseFailAlloc_798_, 4, v_l_768_);
v___x_794_ = v_reuseFailAlloc_798_;
goto v_reusejp_793_;
}
v_reusejp_793_:
{
lean_object* v___x_795_; 
v___x_795_ = lean_nat_add(v___x_747_, v_size_770_);
if (lean_obj_tag(v_r_769_) == 0)
{
lean_object* v_size_796_; 
v_size_796_ = lean_ctor_get(v_r_769_, 0);
lean_inc(v_size_796_);
v___y_780_ = v___x_794_;
v___y_781_ = v___x_795_;
v___y_782_ = v_size_796_;
goto v___jp_779_;
}
else
{
lean_object* v___x_797_; 
v___x_797_ = lean_unsigned_to_nat(0u);
v___y_780_ = v___x_794_;
v___y_781_ = v___x_795_;
v___y_782_ = v___x_797_;
goto v___jp_779_;
}
}
}
}
}
else
{
lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_811_; 
lean_del_object(v___x_603_);
v___x_807_ = lean_nat_add(v___x_747_, v_size_748_);
v___x_808_ = lean_nat_add(v___x_807_, v_size_749_);
lean_dec(v_size_749_);
v___x_809_ = lean_nat_add(v___x_807_, v_size_765_);
lean_dec(v___x_807_);
lean_inc_ref(v_l_600_);
if (v_isShared_764_ == 0)
{
lean_ctor_set(v___x_763_, 4, v_l_752_);
lean_ctor_set(v___x_763_, 3, v_l_600_);
lean_ctor_set(v___x_763_, 2, v_v_599_);
lean_ctor_set(v___x_763_, 1, v_k_598_);
lean_ctor_set(v___x_763_, 0, v___x_809_);
v___x_811_ = v___x_763_;
goto v_reusejp_810_;
}
else
{
lean_object* v_reuseFailAlloc_824_; 
v_reuseFailAlloc_824_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_824_, 0, v___x_809_);
lean_ctor_set(v_reuseFailAlloc_824_, 1, v_k_598_);
lean_ctor_set(v_reuseFailAlloc_824_, 2, v_v_599_);
lean_ctor_set(v_reuseFailAlloc_824_, 3, v_l_600_);
lean_ctor_set(v_reuseFailAlloc_824_, 4, v_l_752_);
v___x_811_ = v_reuseFailAlloc_824_;
goto v_reusejp_810_;
}
v_reusejp_810_:
{
lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_818_; 
v_isSharedCheck_818_ = !lean_is_exclusive(v_l_600_);
if (v_isSharedCheck_818_ == 0)
{
lean_object* v_unused_819_; lean_object* v_unused_820_; lean_object* v_unused_821_; lean_object* v_unused_822_; lean_object* v_unused_823_; 
v_unused_819_ = lean_ctor_get(v_l_600_, 4);
lean_dec(v_unused_819_);
v_unused_820_ = lean_ctor_get(v_l_600_, 3);
lean_dec(v_unused_820_);
v_unused_821_ = lean_ctor_get(v_l_600_, 2);
lean_dec(v_unused_821_);
v_unused_822_ = lean_ctor_get(v_l_600_, 1);
lean_dec(v_unused_822_);
v_unused_823_ = lean_ctor_get(v_l_600_, 0);
lean_dec(v_unused_823_);
v___x_813_ = v_l_600_;
v_isShared_814_ = v_isSharedCheck_818_;
goto v_resetjp_812_;
}
else
{
lean_dec(v_l_600_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_818_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v___x_816_; 
if (v_isShared_814_ == 0)
{
lean_ctor_set(v___x_813_, 4, v_r_753_);
lean_ctor_set(v___x_813_, 3, v___x_811_);
lean_ctor_set(v___x_813_, 2, v_v_751_);
lean_ctor_set(v___x_813_, 1, v_k_750_);
lean_ctor_set(v___x_813_, 0, v___x_808_);
v___x_816_ = v___x_813_;
goto v_reusejp_815_;
}
else
{
lean_object* v_reuseFailAlloc_817_; 
v_reuseFailAlloc_817_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_817_, 0, v___x_808_);
lean_ctor_set(v_reuseFailAlloc_817_, 1, v_k_750_);
lean_ctor_set(v_reuseFailAlloc_817_, 2, v_v_751_);
lean_ctor_set(v_reuseFailAlloc_817_, 3, v___x_811_);
lean_ctor_set(v_reuseFailAlloc_817_, 4, v_r_753_);
v___x_816_ = v_reuseFailAlloc_817_;
goto v_reusejp_815_;
}
v_reusejp_815_:
{
return v___x_816_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_831_; 
v_l_831_ = lean_ctor_get(v_impl_746_, 3);
lean_inc(v_l_831_);
if (lean_obj_tag(v_l_831_) == 0)
{
lean_object* v_r_832_; lean_object* v_k_833_; lean_object* v_v_834_; lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_857_; 
v_r_832_ = lean_ctor_get(v_impl_746_, 4);
v_k_833_ = lean_ctor_get(v_impl_746_, 1);
v_v_834_ = lean_ctor_get(v_impl_746_, 2);
v_isSharedCheck_857_ = !lean_is_exclusive(v_impl_746_);
if (v_isSharedCheck_857_ == 0)
{
lean_object* v_unused_858_; lean_object* v_unused_859_; 
v_unused_858_ = lean_ctor_get(v_impl_746_, 3);
lean_dec(v_unused_858_);
v_unused_859_ = lean_ctor_get(v_impl_746_, 0);
lean_dec(v_unused_859_);
v___x_836_ = v_impl_746_;
v_isShared_837_ = v_isSharedCheck_857_;
goto v_resetjp_835_;
}
else
{
lean_inc(v_r_832_);
lean_inc(v_v_834_);
lean_inc(v_k_833_);
lean_dec(v_impl_746_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_857_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
lean_object* v_k_838_; lean_object* v_v_839_; lean_object* v___x_841_; uint8_t v_isShared_842_; uint8_t v_isSharedCheck_853_; 
v_k_838_ = lean_ctor_get(v_l_831_, 1);
v_v_839_ = lean_ctor_get(v_l_831_, 2);
v_isSharedCheck_853_ = !lean_is_exclusive(v_l_831_);
if (v_isSharedCheck_853_ == 0)
{
lean_object* v_unused_854_; lean_object* v_unused_855_; lean_object* v_unused_856_; 
v_unused_854_ = lean_ctor_get(v_l_831_, 4);
lean_dec(v_unused_854_);
v_unused_855_ = lean_ctor_get(v_l_831_, 3);
lean_dec(v_unused_855_);
v_unused_856_ = lean_ctor_get(v_l_831_, 0);
lean_dec(v_unused_856_);
v___x_841_ = v_l_831_;
v_isShared_842_ = v_isSharedCheck_853_;
goto v_resetjp_840_;
}
else
{
lean_inc(v_v_839_);
lean_inc(v_k_838_);
lean_dec(v_l_831_);
v___x_841_ = lean_box(0);
v_isShared_842_ = v_isSharedCheck_853_;
goto v_resetjp_840_;
}
v_resetjp_840_:
{
lean_object* v___x_843_; lean_object* v___x_845_; 
v___x_843_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_832_, 2);
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 4, v_r_832_);
lean_ctor_set(v___x_841_, 3, v_r_832_);
lean_ctor_set(v___x_841_, 2, v_v_599_);
lean_ctor_set(v___x_841_, 1, v_k_598_);
lean_ctor_set(v___x_841_, 0, v___x_747_);
v___x_845_ = v___x_841_;
goto v_reusejp_844_;
}
else
{
lean_object* v_reuseFailAlloc_852_; 
v_reuseFailAlloc_852_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_852_, 0, v___x_747_);
lean_ctor_set(v_reuseFailAlloc_852_, 1, v_k_598_);
lean_ctor_set(v_reuseFailAlloc_852_, 2, v_v_599_);
lean_ctor_set(v_reuseFailAlloc_852_, 3, v_r_832_);
lean_ctor_set(v_reuseFailAlloc_852_, 4, v_r_832_);
v___x_845_ = v_reuseFailAlloc_852_;
goto v_reusejp_844_;
}
v_reusejp_844_:
{
lean_object* v___x_847_; 
lean_inc(v_r_832_);
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 3, v_r_832_);
lean_ctor_set(v___x_836_, 0, v___x_747_);
v___x_847_ = v___x_836_;
goto v_reusejp_846_;
}
else
{
lean_object* v_reuseFailAlloc_851_; 
v_reuseFailAlloc_851_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_851_, 0, v___x_747_);
lean_ctor_set(v_reuseFailAlloc_851_, 1, v_k_833_);
lean_ctor_set(v_reuseFailAlloc_851_, 2, v_v_834_);
lean_ctor_set(v_reuseFailAlloc_851_, 3, v_r_832_);
lean_ctor_set(v_reuseFailAlloc_851_, 4, v_r_832_);
v___x_847_ = v_reuseFailAlloc_851_;
goto v_reusejp_846_;
}
v_reusejp_846_:
{
lean_object* v___x_849_; 
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 4, v___x_847_);
lean_ctor_set(v___x_603_, 3, v___x_845_);
lean_ctor_set(v___x_603_, 2, v_v_839_);
lean_ctor_set(v___x_603_, 1, v_k_838_);
lean_ctor_set(v___x_603_, 0, v___x_843_);
v___x_849_ = v___x_603_;
goto v_reusejp_848_;
}
else
{
lean_object* v_reuseFailAlloc_850_; 
v_reuseFailAlloc_850_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_850_, 0, v___x_843_);
lean_ctor_set(v_reuseFailAlloc_850_, 1, v_k_838_);
lean_ctor_set(v_reuseFailAlloc_850_, 2, v_v_839_);
lean_ctor_set(v_reuseFailAlloc_850_, 3, v___x_845_);
lean_ctor_set(v_reuseFailAlloc_850_, 4, v___x_847_);
v___x_849_ = v_reuseFailAlloc_850_;
goto v_reusejp_848_;
}
v_reusejp_848_:
{
return v___x_849_;
}
}
}
}
}
}
else
{
lean_object* v_r_860_; 
v_r_860_ = lean_ctor_get(v_impl_746_, 4);
lean_inc(v_r_860_);
if (lean_obj_tag(v_r_860_) == 0)
{
lean_object* v_k_861_; lean_object* v_v_862_; lean_object* v___x_864_; uint8_t v_isShared_865_; uint8_t v_isSharedCheck_873_; 
v_k_861_ = lean_ctor_get(v_impl_746_, 1);
v_v_862_ = lean_ctor_get(v_impl_746_, 2);
v_isSharedCheck_873_ = !lean_is_exclusive(v_impl_746_);
if (v_isSharedCheck_873_ == 0)
{
lean_object* v_unused_874_; lean_object* v_unused_875_; lean_object* v_unused_876_; 
v_unused_874_ = lean_ctor_get(v_impl_746_, 4);
lean_dec(v_unused_874_);
v_unused_875_ = lean_ctor_get(v_impl_746_, 3);
lean_dec(v_unused_875_);
v_unused_876_ = lean_ctor_get(v_impl_746_, 0);
lean_dec(v_unused_876_);
v___x_864_ = v_impl_746_;
v_isShared_865_ = v_isSharedCheck_873_;
goto v_resetjp_863_;
}
else
{
lean_inc(v_v_862_);
lean_inc(v_k_861_);
lean_dec(v_impl_746_);
v___x_864_ = lean_box(0);
v_isShared_865_ = v_isSharedCheck_873_;
goto v_resetjp_863_;
}
v_resetjp_863_:
{
lean_object* v___x_866_; lean_object* v___x_868_; 
v___x_866_ = lean_unsigned_to_nat(3u);
if (v_isShared_865_ == 0)
{
lean_ctor_set(v___x_864_, 4, v_l_831_);
lean_ctor_set(v___x_864_, 2, v_v_599_);
lean_ctor_set(v___x_864_, 1, v_k_598_);
lean_ctor_set(v___x_864_, 0, v___x_747_);
v___x_868_ = v___x_864_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_872_; 
v_reuseFailAlloc_872_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_872_, 0, v___x_747_);
lean_ctor_set(v_reuseFailAlloc_872_, 1, v_k_598_);
lean_ctor_set(v_reuseFailAlloc_872_, 2, v_v_599_);
lean_ctor_set(v_reuseFailAlloc_872_, 3, v_l_831_);
lean_ctor_set(v_reuseFailAlloc_872_, 4, v_l_831_);
v___x_868_ = v_reuseFailAlloc_872_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
lean_object* v___x_870_; 
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 4, v_r_860_);
lean_ctor_set(v___x_603_, 3, v___x_868_);
lean_ctor_set(v___x_603_, 2, v_v_862_);
lean_ctor_set(v___x_603_, 1, v_k_861_);
lean_ctor_set(v___x_603_, 0, v___x_866_);
v___x_870_ = v___x_603_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_871_; 
v_reuseFailAlloc_871_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_871_, 0, v___x_866_);
lean_ctor_set(v_reuseFailAlloc_871_, 1, v_k_861_);
lean_ctor_set(v_reuseFailAlloc_871_, 2, v_v_862_);
lean_ctor_set(v_reuseFailAlloc_871_, 3, v___x_868_);
lean_ctor_set(v_reuseFailAlloc_871_, 4, v_r_860_);
v___x_870_ = v_reuseFailAlloc_871_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
return v___x_870_;
}
}
}
}
else
{
lean_object* v___x_877_; lean_object* v___x_879_; 
v___x_877_ = lean_unsigned_to_nat(2u);
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 4, v_impl_746_);
lean_ctor_set(v___x_603_, 3, v_r_860_);
lean_ctor_set(v___x_603_, 0, v___x_877_);
v___x_879_ = v___x_603_;
goto v_reusejp_878_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v___x_877_);
lean_ctor_set(v_reuseFailAlloc_880_, 1, v_k_598_);
lean_ctor_set(v_reuseFailAlloc_880_, 2, v_v_599_);
lean_ctor_set(v_reuseFailAlloc_880_, 3, v_r_860_);
lean_ctor_set(v_reuseFailAlloc_880_, 4, v_impl_746_);
v___x_879_ = v_reuseFailAlloc_880_;
goto v_reusejp_878_;
}
v_reusejp_878_:
{
return v___x_879_;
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
lean_object* v___x_882_; lean_object* v___x_883_; 
v___x_882_ = lean_unsigned_to_nat(1u);
v___x_883_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_883_, 0, v___x_882_);
lean_ctor_set(v___x_883_, 1, v_k_594_);
lean_ctor_set(v___x_883_, 2, v_v_595_);
lean_ctor_set(v___x_883_, 3, v_t_596_);
lean_ctor_set(v___x_883_, 4, v_t_596_);
return v___x_883_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(lean_object* v_m_884_, lean_object* v_a_885_){
_start:
{
lean_object* v_buckets_886_; lean_object* v___x_887_; uint64_t v___x_888_; uint64_t v___x_889_; uint64_t v___x_890_; uint64_t v_fold_891_; uint64_t v___x_892_; uint64_t v___x_893_; uint64_t v___x_894_; size_t v___x_895_; size_t v___x_896_; size_t v___x_897_; size_t v___x_898_; size_t v___x_899_; lean_object* v___x_900_; uint8_t v___x_901_; 
v_buckets_886_ = lean_ctor_get(v_m_884_, 1);
v___x_887_ = lean_array_get_size(v_buckets_886_);
v___x_888_ = l_Lean_instHashableFVarId_hash(v_a_885_);
v___x_889_ = 32ULL;
v___x_890_ = lean_uint64_shift_right(v___x_888_, v___x_889_);
v_fold_891_ = lean_uint64_xor(v___x_888_, v___x_890_);
v___x_892_ = 16ULL;
v___x_893_ = lean_uint64_shift_right(v_fold_891_, v___x_892_);
v___x_894_ = lean_uint64_xor(v_fold_891_, v___x_893_);
v___x_895_ = lean_uint64_to_usize(v___x_894_);
v___x_896_ = lean_usize_of_nat(v___x_887_);
v___x_897_ = ((size_t)1ULL);
v___x_898_ = lean_usize_sub(v___x_896_, v___x_897_);
v___x_899_ = lean_usize_land(v___x_895_, v___x_898_);
v___x_900_ = lean_array_uget_borrowed(v_buckets_886_, v___x_899_);
v___x_901_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_885_, v___x_900_);
return v___x_901_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg___boxed(lean_object* v_m_902_, lean_object* v_a_903_){
_start:
{
uint8_t v_res_904_; lean_object* v_r_905_; 
v_res_904_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_m_902_, v_a_903_);
lean_dec(v_a_903_);
lean_dec_ref(v_m_902_);
v_r_905_ = lean_box(v_res_904_);
return v_r_905_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(lean_object* v_ctx_906_, lean_object* v_parents_907_, lean_object* v_child_908_){
_start:
{
lean_object* v_resetTargets_909_; lean_object* v_unconditionalBorrows_910_; lean_object* v_derivedValMap_911_; lean_object* v_varMap_912_; lean_object* v_jpLiveVarMap_913_; lean_object* v_idx_914_; lean_object* v___x_916_; uint8_t v_isShared_917_; uint8_t v_isSharedCheck_937_; 
v_resetTargets_909_ = lean_ctor_get(v_ctx_906_, 0);
v_unconditionalBorrows_910_ = lean_ctor_get(v_ctx_906_, 1);
v_derivedValMap_911_ = lean_ctor_get(v_ctx_906_, 2);
v_varMap_912_ = lean_ctor_get(v_ctx_906_, 3);
v_jpLiveVarMap_913_ = lean_ctor_get(v_ctx_906_, 4);
v_idx_914_ = lean_ctor_get(v_ctx_906_, 5);
v_isSharedCheck_937_ = !lean_is_exclusive(v_ctx_906_);
if (v_isSharedCheck_937_ == 0)
{
v___x_916_ = v_ctx_906_;
v_isShared_917_ = v_isSharedCheck_937_;
goto v_resetjp_915_;
}
else
{
lean_inc(v_idx_914_);
lean_inc(v_jpLiveVarMap_913_);
lean_inc(v_varMap_912_);
lean_inc(v_derivedValMap_911_);
lean_inc(v_unconditionalBorrows_910_);
lean_inc(v_resetTargets_909_);
lean_dec(v_ctx_906_);
v___x_916_ = lean_box(0);
v_isShared_917_ = v_isSharedCheck_937_;
goto v_resetjp_915_;
}
v_resetjp_915_:
{
lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v_derivedValMap_920_; uint8_t v___x_921_; 
v___x_918_ = lean_box(0);
lean_inc_ref(v_parents_907_);
v___x_919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_919_, 0, v_parents_907_);
lean_ctor_set(v___x_919_, 1, v___x_918_);
lean_inc(v_child_908_);
v_derivedValMap_920_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_child_908_, v___x_919_, v_derivedValMap_911_);
v___x_921_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_resetTargets_909_, v_child_908_);
if (v___x_921_ == 0)
{
lean_object* v___x_922_; lean_object* v___x_923_; uint8_t v___x_924_; 
v___x_922_ = lean_unsigned_to_nat(0u);
v___x_923_ = lean_array_get_size(v_parents_907_);
v___x_924_ = lean_nat_dec_lt(v___x_922_, v___x_923_);
if (v___x_924_ == 0)
{
lean_object* v___x_926_; 
lean_dec(v_child_908_);
lean_dec_ref(v_parents_907_);
if (v_isShared_917_ == 0)
{
lean_ctor_set(v___x_916_, 2, v_derivedValMap_920_);
v___x_926_ = v___x_916_;
goto v_reusejp_925_;
}
else
{
lean_object* v_reuseFailAlloc_927_; 
v_reuseFailAlloc_927_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_927_, 0, v_resetTargets_909_);
lean_ctor_set(v_reuseFailAlloc_927_, 1, v_unconditionalBorrows_910_);
lean_ctor_set(v_reuseFailAlloc_927_, 2, v_derivedValMap_920_);
lean_ctor_set(v_reuseFailAlloc_927_, 3, v_varMap_912_);
lean_ctor_set(v_reuseFailAlloc_927_, 4, v_jpLiveVarMap_913_);
lean_ctor_set(v_reuseFailAlloc_927_, 5, v_idx_914_);
v___x_926_ = v_reuseFailAlloc_927_;
goto v_reusejp_925_;
}
v_reusejp_925_:
{
return v___x_926_;
}
}
else
{
size_t v___x_928_; size_t v___x_929_; lean_object* v___x_930_; lean_object* v___x_932_; 
v___x_928_ = ((size_t)0ULL);
v___x_929_ = lean_usize_of_nat(v___x_923_);
v___x_930_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3(v_child_908_, v_parents_907_, v___x_928_, v___x_929_, v_derivedValMap_920_);
lean_dec_ref(v_parents_907_);
if (v_isShared_917_ == 0)
{
lean_ctor_set(v___x_916_, 2, v___x_930_);
v___x_932_ = v___x_916_;
goto v_reusejp_931_;
}
else
{
lean_object* v_reuseFailAlloc_933_; 
v_reuseFailAlloc_933_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_933_, 0, v_resetTargets_909_);
lean_ctor_set(v_reuseFailAlloc_933_, 1, v_unconditionalBorrows_910_);
lean_ctor_set(v_reuseFailAlloc_933_, 2, v___x_930_);
lean_ctor_set(v_reuseFailAlloc_933_, 3, v_varMap_912_);
lean_ctor_set(v_reuseFailAlloc_933_, 4, v_jpLiveVarMap_913_);
lean_ctor_set(v_reuseFailAlloc_933_, 5, v_idx_914_);
v___x_932_ = v_reuseFailAlloc_933_;
goto v_reusejp_931_;
}
v_reusejp_931_:
{
return v___x_932_;
}
}
}
else
{
lean_object* v___x_935_; 
lean_dec(v_child_908_);
lean_dec_ref(v_parents_907_);
if (v_isShared_917_ == 0)
{
lean_ctor_set(v___x_916_, 2, v_derivedValMap_920_);
v___x_935_ = v___x_916_;
goto v_reusejp_934_;
}
else
{
lean_object* v_reuseFailAlloc_936_; 
v_reuseFailAlloc_936_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_936_, 0, v_resetTargets_909_);
lean_ctor_set(v_reuseFailAlloc_936_, 1, v_unconditionalBorrows_910_);
lean_ctor_set(v_reuseFailAlloc_936_, 2, v_derivedValMap_920_);
lean_ctor_set(v_reuseFailAlloc_936_, 3, v_varMap_912_);
lean_ctor_set(v_reuseFailAlloc_936_, 4, v_jpLiveVarMap_913_);
lean_ctor_set(v_reuseFailAlloc_936_, 5, v_idx_914_);
v___x_935_ = v_reuseFailAlloc_936_;
goto v_reusejp_934_;
}
v_reusejp_934_:
{
return v___x_935_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1(lean_object* v_00_u03b2_938_, lean_object* v_k_939_, lean_object* v_v_940_, lean_object* v_t_941_, lean_object* v_hl_942_){
_start:
{
lean_object* v___x_943_; 
v___x_943_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_k_939_, v_v_940_, v_t_941_);
return v___x_943_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2(lean_object* v_00_u03b2_944_, lean_object* v_m_945_, lean_object* v_a_946_){
_start:
{
uint8_t v___x_947_; 
v___x_947_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_m_945_, v_a_946_);
return v___x_947_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___boxed(lean_object* v_00_u03b2_948_, lean_object* v_m_949_, lean_object* v_a_950_){
_start:
{
uint8_t v_res_951_; lean_object* v_r_952_; 
v_res_951_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2(v_00_u03b2_948_, v_m_949_, v_a_950_);
lean_dec(v_a_950_);
lean_dec_ref(v_m_949_);
v_r_952_ = lean_box(v_res_951_);
return v_r_952_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(lean_object* v_ctx_953_, lean_object* v_fvarId_954_){
_start:
{
lean_object* v_resetTargets_955_; lean_object* v_unconditionalBorrows_956_; lean_object* v_derivedValMap_957_; lean_object* v_varMap_958_; lean_object* v_jpLiveVarMap_959_; lean_object* v_idx_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_968_; 
v_resetTargets_955_ = lean_ctor_get(v_ctx_953_, 0);
v_unconditionalBorrows_956_ = lean_ctor_get(v_ctx_953_, 1);
v_derivedValMap_957_ = lean_ctor_get(v_ctx_953_, 2);
v_varMap_958_ = lean_ctor_get(v_ctx_953_, 3);
v_jpLiveVarMap_959_ = lean_ctor_get(v_ctx_953_, 4);
v_idx_960_ = lean_ctor_get(v_ctx_953_, 5);
v_isSharedCheck_968_ = !lean_is_exclusive(v_ctx_953_);
if (v_isSharedCheck_968_ == 0)
{
v___x_962_ = v_ctx_953_;
v_isShared_963_ = v_isSharedCheck_968_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_idx_960_);
lean_inc(v_jpLiveVarMap_959_);
lean_inc(v_varMap_958_);
lean_inc(v_derivedValMap_957_);
lean_inc(v_unconditionalBorrows_956_);
lean_inc(v_resetTargets_955_);
lean_dec(v_ctx_953_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_968_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v___x_964_; lean_object* v___x_966_; 
v___x_964_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_964_, 0, v_fvarId_954_);
lean_ctor_set(v___x_964_, 1, v_unconditionalBorrows_956_);
if (v_isShared_963_ == 0)
{
lean_ctor_set(v___x_962_, 1, v___x_964_);
v___x_966_ = v___x_962_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v_resetTargets_955_);
lean_ctor_set(v_reuseFailAlloc_967_, 1, v___x_964_);
lean_ctor_set(v_reuseFailAlloc_967_, 2, v_derivedValMap_957_);
lean_ctor_set(v_reuseFailAlloc_967_, 3, v_varMap_958_);
lean_ctor_set(v_reuseFailAlloc_967_, 4, v_jpLiveVarMap_959_);
lean_ctor_set(v_reuseFailAlloc_967_, 5, v_idx_960_);
v___x_966_ = v_reuseFailAlloc_967_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
return v___x_966_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(lean_object* v_t_969_, lean_object* v_k_970_){
_start:
{
if (lean_obj_tag(v_t_969_) == 0)
{
lean_object* v_k_971_; lean_object* v_v_972_; lean_object* v_l_973_; lean_object* v_r_974_; uint8_t v___x_975_; 
v_k_971_ = lean_ctor_get(v_t_969_, 1);
v_v_972_ = lean_ctor_get(v_t_969_, 2);
v_l_973_ = lean_ctor_get(v_t_969_, 3);
v_r_974_ = lean_ctor_get(v_t_969_, 4);
v___x_975_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_970_, v_k_971_);
switch(v___x_975_)
{
case 0:
{
v_t_969_ = v_l_973_;
goto _start;
}
case 1:
{
lean_object* v___x_977_; 
lean_inc(v_v_972_);
v___x_977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_977_, 0, v_v_972_);
return v___x_977_;
}
default: 
{
v_t_969_ = v_r_974_;
goto _start;
}
}
}
else
{
lean_object* v___x_979_; 
v___x_979_ = lean_box(0);
return v___x_979_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg___boxed(lean_object* v_t_980_, lean_object* v_k_981_){
_start:
{
lean_object* v_res_982_; 
v_res_982_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_t_980_, v_k_981_);
lean_dec(v_k_981_);
lean_dec(v_t_980_);
return v_res_982_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1(lean_object* v_ctx_983_, lean_object* v_as_984_, size_t v_i_985_, size_t v_stop_986_, lean_object* v_b_987_){
_start:
{
lean_object* v___y_989_; uint8_t v___x_993_; 
v___x_993_ = lean_usize_dec_eq(v_i_985_, v_stop_986_);
if (v___x_993_ == 0)
{
lean_object* v_varMap_994_; lean_object* v___x_995_; lean_object* v___x_996_; 
v_varMap_994_ = lean_ctor_get(v_ctx_983_, 3);
v___x_995_ = lean_array_uget_borrowed(v_as_984_, v_i_985_);
v___x_996_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_varMap_994_, v___x_995_);
if (lean_obj_tag(v___x_996_) == 0)
{
v___y_989_ = v_b_987_;
goto v___jp_988_;
}
else
{
lean_object* v_val_997_; uint8_t v_isPossibleRef_998_; 
v_val_997_ = lean_ctor_get(v___x_996_, 0);
lean_inc(v_val_997_);
lean_dec_ref_known(v___x_996_, 1);
v_isPossibleRef_998_ = lean_ctor_get_uint8(v_val_997_, sizeof(void*)*2);
lean_dec(v_val_997_);
if (v_isPossibleRef_998_ == 0)
{
v___y_989_ = v_b_987_;
goto v___jp_988_;
}
else
{
lean_object* v___x_999_; 
lean_inc(v___x_995_);
v___x_999_ = lean_array_push(v_b_987_, v___x_995_);
v___y_989_ = v___x_999_;
goto v___jp_988_;
}
}
}
else
{
return v_b_987_;
}
v___jp_988_:
{
size_t v___x_990_; size_t v___x_991_; 
v___x_990_ = ((size_t)1ULL);
v___x_991_ = lean_usize_add(v_i_985_, v___x_990_);
v_i_985_ = v___x_991_;
v_b_987_ = v___y_989_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1___boxed(lean_object* v_ctx_1000_, lean_object* v_as_1001_, lean_object* v_i_1002_, lean_object* v_stop_1003_, lean_object* v_b_1004_){
_start:
{
size_t v_i_boxed_1005_; size_t v_stop_boxed_1006_; lean_object* v_res_1007_; 
v_i_boxed_1005_ = lean_unbox_usize(v_i_1002_);
lean_dec(v_i_1002_);
v_stop_boxed_1006_ = lean_unbox_usize(v_stop_1003_);
lean_dec(v_stop_1003_);
v_res_1007_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1(v_ctx_1000_, v_as_1001_, v_i_boxed_1005_, v_stop_boxed_1006_, v_b_1004_);
lean_dec_ref(v_as_1001_);
lean_dec_ref(v_ctx_1000_);
return v_res_1007_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(lean_object* v_ctx_1010_, lean_object* v_parents_1011_, lean_object* v_decl_1012_){
_start:
{
lean_object* v_fvarId_1013_; lean_object* v_type_1014_; uint8_t v___x_1015_; 
v_fvarId_1013_ = lean_ctor_get(v_decl_1012_, 0);
lean_inc(v_fvarId_1013_);
v_type_1014_ = lean_ctor_get(v_decl_1012_, 2);
lean_inc_ref(v_type_1014_);
lean_dec_ref(v_decl_1012_);
v___x_1015_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1014_);
lean_dec_ref(v_type_1014_);
if (v___x_1015_ == 0)
{
lean_dec(v_fvarId_1013_);
return v_ctx_1010_;
}
else
{
lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; uint8_t v___x_1019_; 
v___x_1016_ = lean_unsigned_to_nat(0u);
v___x_1017_ = lean_array_get_size(v_parents_1011_);
v___x_1018_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1019_ = lean_nat_dec_lt(v___x_1016_, v___x_1017_);
if (v___x_1019_ == 0)
{
lean_object* v___x_1020_; 
v___x_1020_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_1010_, v___x_1018_, v_fvarId_1013_);
return v___x_1020_;
}
else
{
size_t v___x_1021_; size_t v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; 
v___x_1021_ = ((size_t)0ULL);
v___x_1022_ = lean_usize_of_nat(v___x_1017_);
v___x_1023_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1(v_ctx_1010_, v_parents_1011_, v___x_1021_, v___x_1022_, v___x_1018_);
v___x_1024_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_1010_, v___x_1023_, v_fvarId_1013_);
return v___x_1024_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___boxed(lean_object* v_ctx_1025_, lean_object* v_parents_1026_, lean_object* v_decl_1027_){
_start:
{
lean_object* v_res_1028_; 
v_res_1028_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1025_, v_parents_1026_, v_decl_1027_);
lean_dec_ref(v_parents_1026_);
return v_res_1028_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0(lean_object* v_00_u03b4_1029_, lean_object* v_t_1030_, lean_object* v_k_1031_){
_start:
{
lean_object* v___x_1032_; 
v___x_1032_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_t_1030_, v_k_1031_);
return v___x_1032_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___boxed(lean_object* v_00_u03b4_1033_, lean_object* v_t_1034_, lean_object* v_k_1035_){
_start:
{
lean_object* v_res_1036_; 
v_res_1036_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0(v_00_u03b4_1033_, v_t_1034_, v_k_1035_);
lean_dec(v_k_1035_);
lean_dec(v_t_1034_);
return v_res_1036_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(lean_object* v_as_1037_, size_t v_i_1038_, size_t v_stop_1039_, lean_object* v_b_1040_){
_start:
{
lean_object* v___y_1042_; uint8_t v___x_1046_; 
v___x_1046_ = lean_usize_dec_eq(v_i_1038_, v_stop_1039_);
if (v___x_1046_ == 0)
{
lean_object* v___x_1047_; 
v___x_1047_ = lean_array_uget_borrowed(v_as_1037_, v_i_1038_);
if (lean_obj_tag(v___x_1047_) == 0)
{
v___y_1042_ = v_b_1040_;
goto v___jp_1041_;
}
else
{
lean_object* v_fvarId_1048_; lean_object* v___x_1049_; 
v_fvarId_1048_ = lean_ctor_get(v___x_1047_, 0);
lean_inc(v_fvarId_1048_);
v___x_1049_ = lean_array_push(v_b_1040_, v_fvarId_1048_);
v___y_1042_ = v___x_1049_;
goto v___jp_1041_;
}
}
else
{
return v_b_1040_;
}
v___jp_1041_:
{
size_t v___x_1043_; size_t v___x_1044_; 
v___x_1043_ = ((size_t)1ULL);
v___x_1044_ = lean_usize_add(v_i_1038_, v___x_1043_);
v_i_1038_ = v___x_1044_;
v_b_1040_ = v___y_1042_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0___boxed(lean_object* v_as_1050_, lean_object* v_i_1051_, lean_object* v_stop_1052_, lean_object* v_b_1053_){
_start:
{
size_t v_i_boxed_1054_; size_t v_stop_boxed_1055_; lean_object* v_res_1056_; 
v_i_boxed_1054_ = lean_unbox_usize(v_i_1051_);
lean_dec(v_i_1051_);
v_stop_boxed_1055_ = lean_unbox_usize(v_stop_1052_);
lean_dec(v_stop_1052_);
v_res_1056_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(v_as_1050_, v_i_boxed_1054_, v_stop_boxed_1055_, v_b_1053_);
lean_dec_ref(v_as_1050_);
return v_res_1056_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0(lean_object* v_as_1057_, lean_object* v_start_1058_, lean_object* v_stop_1059_){
_start:
{
lean_object* v___x_1060_; uint8_t v___x_1061_; 
v___x_1060_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1061_ = lean_nat_dec_lt(v_start_1058_, v_stop_1059_);
if (v___x_1061_ == 0)
{
return v___x_1060_;
}
else
{
lean_object* v___x_1062_; uint8_t v___x_1063_; 
v___x_1062_ = lean_array_get_size(v_as_1057_);
v___x_1063_ = lean_nat_dec_le(v_stop_1059_, v___x_1062_);
if (v___x_1063_ == 0)
{
uint8_t v___x_1064_; 
v___x_1064_ = lean_nat_dec_lt(v_start_1058_, v___x_1062_);
if (v___x_1064_ == 0)
{
return v___x_1060_;
}
else
{
size_t v___x_1065_; size_t v___x_1066_; lean_object* v___x_1067_; 
v___x_1065_ = lean_usize_of_nat(v_start_1058_);
v___x_1066_ = lean_usize_of_nat(v___x_1062_);
v___x_1067_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(v_as_1057_, v___x_1065_, v___x_1066_, v___x_1060_);
return v___x_1067_;
}
}
else
{
size_t v___x_1068_; size_t v___x_1069_; lean_object* v___x_1070_; 
v___x_1068_ = lean_usize_of_nat(v_start_1058_);
v___x_1069_ = lean_usize_of_nat(v_stop_1059_);
v___x_1070_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(v_as_1057_, v___x_1068_, v___x_1069_, v___x_1060_);
return v___x_1070_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0___boxed(lean_object* v_as_1071_, lean_object* v_start_1072_, lean_object* v_stop_1073_){
_start:
{
lean_object* v_res_1074_; 
v_res_1074_ = l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0(v_as_1071_, v_start_1072_, v_stop_1073_);
lean_dec(v_stop_1073_);
lean_dec(v_start_1072_);
lean_dec_ref(v_as_1071_);
return v_res_1074_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(lean_object* v_ctx_1079_, lean_object* v_decl_1080_){
_start:
{
lean_object* v_args_1082_; lean_object* v_fvarId_1093_; lean_object* v_value_1094_; 
v_fvarId_1093_ = lean_ctor_get(v_decl_1080_, 0);
v_value_1094_ = lean_ctor_get(v_decl_1080_, 3);
switch(lean_obj_tag(v_value_1094_))
{
case 6:
{
lean_object* v_var_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; 
v_var_1099_ = lean_ctor_get(v_value_1094_, 1);
v___x_1100_ = lean_unsigned_to_nat(1u);
v___x_1101_ = lean_mk_empty_array_with_capacity(v___x_1100_);
lean_inc(v_var_1099_);
v___x_1102_ = lean_array_push(v___x_1101_, v_var_1099_);
v___x_1103_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1079_, v___x_1102_, v_decl_1080_);
lean_dec_ref(v___x_1102_);
return v___x_1103_;
}
case 9:
{
lean_object* v_fn_1104_; 
v_fn_1104_ = lean_ctor_get(v_value_1094_, 0);
if (lean_obj_tag(v_fn_1104_) == 1)
{
lean_object* v_pre_1105_; 
v_pre_1105_ = lean_ctor_get(v_fn_1104_, 0);
if (lean_obj_tag(v_pre_1105_) == 1)
{
lean_object* v_pre_1106_; 
v_pre_1106_ = lean_ctor_get(v_pre_1105_, 0);
if (lean_obj_tag(v_pre_1106_) == 0)
{
lean_object* v_args_1107_; lean_object* v_str_1108_; lean_object* v_str_1109_; lean_object* v___x_1110_; uint8_t v___x_1111_; 
v_args_1107_ = lean_ctor_get(v_value_1094_, 1);
v_str_1108_ = lean_ctor_get(v_fn_1104_, 1);
v_str_1109_ = lean_ctor_get(v_pre_1105_, 1);
v___x_1110_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__0));
v___x_1111_ = lean_string_dec_eq(v_str_1109_, v___x_1110_);
if (v___x_1111_ == 0)
{
lean_object* v___x_1112_; lean_object* v___x_1113_; uint8_t v___x_1114_; 
v___x_1112_ = lean_array_get_size(v_args_1107_);
v___x_1113_ = lean_unsigned_to_nat(0u);
v___x_1114_ = lean_nat_dec_eq(v___x_1112_, v___x_1113_);
if (v___x_1114_ == 0)
{
goto v___jp_1090_;
}
else
{
lean_inc(v_fvarId_1093_);
goto v___jp_1095_;
}
}
else
{
lean_object* v___x_1115_; uint8_t v___x_1116_; 
v___x_1115_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__1));
v___x_1116_ = lean_string_dec_eq(v_str_1108_, v___x_1115_);
if (v___x_1116_ == 0)
{
lean_object* v___x_1117_; uint8_t v___x_1118_; 
v___x_1117_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__2));
v___x_1118_ = lean_string_dec_eq(v_str_1108_, v___x_1117_);
if (v___x_1118_ == 0)
{
lean_object* v___x_1119_; uint8_t v___x_1120_; 
v___x_1119_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__3));
v___x_1120_ = lean_string_dec_eq(v_str_1108_, v___x_1119_);
if (v___x_1120_ == 0)
{
lean_object* v___x_1121_; lean_object* v___x_1122_; uint8_t v___x_1123_; 
v___x_1121_ = lean_array_get_size(v_args_1107_);
v___x_1122_ = lean_unsigned_to_nat(0u);
v___x_1123_ = lean_nat_dec_eq(v___x_1121_, v___x_1122_);
if (v___x_1123_ == 0)
{
goto v___jp_1090_;
}
else
{
lean_inc(v_fvarId_1093_);
goto v___jp_1095_;
}
}
else
{
lean_inc_ref(v_args_1107_);
v_args_1082_ = v_args_1107_;
goto v___jp_1081_;
}
}
else
{
lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v_parents_1134_; lean_object* v___x_1135_; 
v___x_1124_ = lean_box(0);
v___x_1125_ = lean_unsigned_to_nat(1u);
v___x_1126_ = lean_array_get_borrowed(v___x_1124_, v_args_1107_, v___x_1125_);
v___x_1127_ = lean_unsigned_to_nat(2u);
v___x_1128_ = lean_array_get_borrowed(v___x_1124_, v_args_1107_, v___x_1127_);
v___x_1129_ = lean_mk_empty_array_with_capacity(v___x_1127_);
lean_inc(v___x_1126_);
v___x_1130_ = lean_array_push(v___x_1129_, v___x_1126_);
lean_inc(v___x_1128_);
v___x_1131_ = lean_array_push(v___x_1130_, v___x_1128_);
v___x_1132_ = lean_unsigned_to_nat(0u);
v___x_1133_ = lean_array_get_size(v___x_1131_);
v_parents_1134_ = l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0(v___x_1131_, v___x_1132_, v___x_1133_);
lean_dec_ref(v___x_1131_);
v___x_1135_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1079_, v_parents_1134_, v_decl_1080_);
lean_dec_ref(v_parents_1134_);
return v___x_1135_;
}
}
else
{
lean_inc_ref(v_args_1107_);
v_args_1082_ = v_args_1107_;
goto v___jp_1081_;
}
}
}
else
{
lean_object* v_args_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; uint8_t v___x_1139_; 
v_args_1136_ = lean_ctor_get(v_value_1094_, 1);
v___x_1137_ = lean_array_get_size(v_args_1136_);
v___x_1138_ = lean_unsigned_to_nat(0u);
v___x_1139_ = lean_nat_dec_eq(v___x_1137_, v___x_1138_);
if (v___x_1139_ == 0)
{
goto v___jp_1090_;
}
else
{
lean_inc(v_fvarId_1093_);
goto v___jp_1095_;
}
}
}
else
{
lean_object* v_args_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; uint8_t v___x_1143_; 
v_args_1140_ = lean_ctor_get(v_value_1094_, 1);
v___x_1141_ = lean_array_get_size(v_args_1140_);
v___x_1142_ = lean_unsigned_to_nat(0u);
v___x_1143_ = lean_nat_dec_eq(v___x_1141_, v___x_1142_);
if (v___x_1143_ == 0)
{
goto v___jp_1090_;
}
else
{
lean_inc(v_fvarId_1093_);
goto v___jp_1095_;
}
}
}
else
{
lean_object* v_args_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; uint8_t v___x_1147_; 
v_args_1144_ = lean_ctor_get(v_value_1094_, 1);
v___x_1145_ = lean_array_get_size(v_args_1144_);
v___x_1146_ = lean_unsigned_to_nat(0u);
v___x_1147_ = lean_nat_dec_eq(v___x_1145_, v___x_1146_);
if (v___x_1147_ == 0)
{
goto v___jp_1090_;
}
else
{
lean_inc(v_fvarId_1093_);
goto v___jp_1095_;
}
}
}
case 5:
{
lean_object* v___x_1148_; lean_object* v___x_1149_; 
v___x_1148_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1149_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1079_, v___x_1148_, v_decl_1080_);
return v___x_1149_;
}
case 12:
{
lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1150_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1151_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1079_, v___x_1150_, v_decl_1080_);
return v___x_1151_;
}
default: 
{
lean_dec_ref(v_decl_1080_);
return v_ctx_1079_;
}
}
v___jp_1081_:
{
lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1083_ = lean_box(0);
v___x_1084_ = lean_unsigned_to_nat(1u);
v___x_1085_ = lean_array_get(v___x_1083_, v_args_1082_, v___x_1084_);
lean_dec_ref(v_args_1082_);
if (lean_obj_tag(v___x_1085_) == 1)
{
lean_object* v_fvarId_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; 
v_fvarId_1086_ = lean_ctor_get(v___x_1085_, 0);
lean_inc(v_fvarId_1086_);
lean_dec_ref_known(v___x_1085_, 1);
v___x_1087_ = lean_mk_empty_array_with_capacity(v___x_1084_);
v___x_1088_ = lean_array_push(v___x_1087_, v_fvarId_1086_);
v___x_1089_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1079_, v___x_1088_, v_decl_1080_);
lean_dec_ref(v___x_1088_);
return v___x_1089_;
}
else
{
lean_dec(v___x_1085_);
lean_dec_ref(v_decl_1080_);
return v_ctx_1079_;
}
}
v___jp_1090_:
{
lean_object* v___x_1091_; lean_object* v___x_1092_; 
v___x_1091_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1092_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1079_, v___x_1091_, v_decl_1080_);
return v___x_1092_;
}
v___jp_1095_:
{
lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; 
v___x_1096_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1097_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1079_, v___x_1096_, v_decl_1080_);
v___x_1098_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(v___x_1097_, v_fvarId_1093_);
return v___x_1098_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___lam__0(lean_object* v_x1_1152_, lean_object* v_x2_1153_){
_start:
{
lean_object* v_resetTargets_1154_; lean_object* v_unconditionalBorrows_1155_; lean_object* v_derivedValMap_1156_; lean_object* v_varMap_1157_; lean_object* v_jpLiveVarMap_1158_; lean_object* v_idx_1159_; lean_object* v___x_1161_; uint8_t v_isShared_1162_; uint8_t v_isSharedCheck_1180_; 
v_resetTargets_1154_ = lean_ctor_get(v_x1_1152_, 0);
v_unconditionalBorrows_1155_ = lean_ctor_get(v_x1_1152_, 1);
v_derivedValMap_1156_ = lean_ctor_get(v_x1_1152_, 2);
v_varMap_1157_ = lean_ctor_get(v_x1_1152_, 3);
v_jpLiveVarMap_1158_ = lean_ctor_get(v_x1_1152_, 4);
v_idx_1159_ = lean_ctor_get(v_x1_1152_, 5);
v_isSharedCheck_1180_ = !lean_is_exclusive(v_x1_1152_);
if (v_isSharedCheck_1180_ == 0)
{
v___x_1161_ = v_x1_1152_;
v_isShared_1162_ = v_isSharedCheck_1180_;
goto v_resetjp_1160_;
}
else
{
lean_inc(v_idx_1159_);
lean_inc(v_jpLiveVarMap_1158_);
lean_inc(v_varMap_1157_);
lean_inc(v_derivedValMap_1156_);
lean_inc(v_unconditionalBorrows_1155_);
lean_inc(v_resetTargets_1154_);
lean_dec(v_x1_1152_);
v___x_1161_ = lean_box(0);
v_isShared_1162_ = v_isSharedCheck_1180_;
goto v_resetjp_1160_;
}
v_resetjp_1160_:
{
lean_object* v_fvarId_1163_; lean_object* v_type_1164_; uint8_t v_borrow_1165_; uint8_t v___x_1166_; uint8_t v___x_1167_; uint8_t v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v_varMap_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v_ctx_1175_; 
v_fvarId_1163_ = lean_ctor_get(v_x2_1153_, 0);
lean_inc_n(v_fvarId_1163_, 2);
v_type_1164_ = lean_ctor_get(v_x2_1153_, 2);
lean_inc_ref(v_type_1164_);
v_borrow_1165_ = lean_ctor_get_uint8(v_x2_1153_, sizeof(void*)*3);
lean_dec_ref(v_x2_1153_);
v___x_1166_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1164_);
v___x_1167_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_1164_);
lean_dec_ref(v_type_1164_);
v___x_1168_ = 0;
v___x_1169_ = lean_box(0);
lean_inc(v_idx_1159_);
v___x_1170_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_1170_, 0, v_idx_1159_);
lean_ctor_set(v___x_1170_, 1, v___x_1169_);
lean_ctor_set_uint8(v___x_1170_, sizeof(void*)*2, v___x_1166_);
lean_ctor_set_uint8(v___x_1170_, sizeof(void*)*2 + 1, v___x_1167_);
lean_ctor_set_uint8(v___x_1170_, sizeof(void*)*2 + 2, v___x_1168_);
v_varMap_1171_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1163_, v___x_1170_, v_varMap_1157_);
v___x_1172_ = lean_unsigned_to_nat(1u);
v___x_1173_ = lean_nat_add(v_idx_1159_, v___x_1172_);
lean_dec(v_idx_1159_);
if (v_isShared_1162_ == 0)
{
lean_ctor_set(v___x_1161_, 5, v___x_1173_);
lean_ctor_set(v___x_1161_, 3, v_varMap_1171_);
v_ctx_1175_ = v___x_1161_;
goto v_reusejp_1174_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v_resetTargets_1154_);
lean_ctor_set(v_reuseFailAlloc_1179_, 1, v_unconditionalBorrows_1155_);
lean_ctor_set(v_reuseFailAlloc_1179_, 2, v_derivedValMap_1156_);
lean_ctor_set(v_reuseFailAlloc_1179_, 3, v_varMap_1171_);
lean_ctor_set(v_reuseFailAlloc_1179_, 4, v_jpLiveVarMap_1158_);
lean_ctor_set(v_reuseFailAlloc_1179_, 5, v___x_1173_);
v_ctx_1175_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1174_;
}
v_reusejp_1174_:
{
lean_object* v___x_1176_; lean_object* v_ctx_1177_; 
v___x_1176_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
lean_inc(v_fvarId_1163_);
v_ctx_1177_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_1175_, v___x_1176_, v_fvarId_1163_);
if (v_borrow_1165_ == 0)
{
lean_dec(v_fvarId_1163_);
return v_ctx_1177_;
}
else
{
if (v___x_1166_ == 0)
{
lean_dec(v_fvarId_1163_);
return v_ctx_1177_;
}
else
{
lean_object* v___x_1178_; 
v___x_1178_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(v_ctx_1177_, v_fvarId_1163_);
return v___x_1178_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg(lean_object* v_ps_1182_, lean_object* v_x_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_){
_start:
{
lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; uint8_t v___x_1194_; 
v___x_1191_ = lean_unsigned_to_nat(0u);
v___x_1192_ = lean_array_get_size(v_ps_1182_);
v___x_1193_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v___x_1194_ = lean_nat_dec_lt(v___x_1191_, v___x_1192_);
if (v___x_1194_ == 0)
{
lean_object* v___x_1195_; 
lean_dec_ref(v_ps_1182_);
lean_inc(v_a_1189_);
lean_inc_ref(v_a_1188_);
lean_inc(v_a_1187_);
lean_inc_ref(v_a_1186_);
lean_inc(v_a_1185_);
lean_inc_ref(v_a_1184_);
v___x_1195_ = lean_apply_7(v_x_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, lean_box(0));
return v___x_1195_;
}
else
{
lean_object* v___f_1196_; size_t v___x_1197_; size_t v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; 
v___f_1196_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___closed__0));
v___x_1197_ = ((size_t)0ULL);
v___x_1198_ = lean_usize_of_nat(v___x_1192_);
lean_inc_ref(v_a_1184_);
v___x_1199_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1193_, v___f_1196_, v_ps_1182_, v___x_1197_, v___x_1198_, v_a_1184_);
lean_inc(v_a_1189_);
lean_inc_ref(v_a_1188_);
lean_inc(v_a_1187_);
lean_inc_ref(v_a_1186_);
lean_inc(v_a_1185_);
v___x_1200_ = lean_apply_7(v_x_1183_, v___x_1199_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, lean_box(0));
return v___x_1200_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___boxed(lean_object* v_ps_1201_, lean_object* v_x_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_, lean_object* v_a_1206_, lean_object* v_a_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_){
_start:
{
lean_object* v_res_1210_; 
v_res_1210_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg(v_ps_1201_, v_x_1202_, v_a_1203_, v_a_1204_, v_a_1205_, v_a_1206_, v_a_1207_, v_a_1208_);
lean_dec(v_a_1208_);
lean_dec_ref(v_a_1207_);
lean_dec(v_a_1206_);
lean_dec_ref(v_a_1205_);
lean_dec(v_a_1204_);
lean_dec_ref(v_a_1203_);
return v_res_1210_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams(lean_object* v_00_u03b1_1211_, lean_object* v_ps_1212_, lean_object* v_x_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_, lean_object* v_a_1219_){
_start:
{
lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; uint8_t v___x_1224_; 
v___x_1221_ = lean_unsigned_to_nat(0u);
v___x_1222_ = lean_array_get_size(v_ps_1212_);
v___x_1223_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v___x_1224_ = lean_nat_dec_lt(v___x_1221_, v___x_1222_);
if (v___x_1224_ == 0)
{
lean_object* v___x_1225_; 
lean_dec_ref(v_ps_1212_);
lean_inc(v_a_1219_);
lean_inc_ref(v_a_1218_);
lean_inc(v_a_1217_);
lean_inc_ref(v_a_1216_);
lean_inc(v_a_1215_);
lean_inc_ref(v_a_1214_);
v___x_1225_ = lean_apply_7(v_x_1213_, v_a_1214_, v_a_1215_, v_a_1216_, v_a_1217_, v_a_1218_, v_a_1219_, lean_box(0));
return v___x_1225_;
}
else
{
lean_object* v___f_1226_; size_t v___x_1227_; size_t v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; 
v___f_1226_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___closed__0));
v___x_1227_ = ((size_t)0ULL);
v___x_1228_ = lean_usize_of_nat(v___x_1222_);
lean_inc_ref(v_a_1214_);
v___x_1229_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1223_, v___f_1226_, v_ps_1212_, v___x_1227_, v___x_1228_, v_a_1214_);
lean_inc(v_a_1219_);
lean_inc_ref(v_a_1218_);
lean_inc(v_a_1217_);
lean_inc_ref(v_a_1216_);
lean_inc(v_a_1215_);
v___x_1230_ = lean_apply_7(v_x_1213_, v___x_1229_, v_a_1215_, v_a_1216_, v_a_1217_, v_a_1218_, v_a_1219_, lean_box(0));
return v___x_1230_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___boxed(lean_object* v_00_u03b1_1231_, lean_object* v_ps_1232_, lean_object* v_x_1233_, lean_object* v_a_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_){
_start:
{
lean_object* v_res_1241_; 
v_res_1241_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams(v_00_u03b1_1231_, v_ps_1232_, v_x_1233_, v_a_1234_, v_a_1235_, v_a_1236_, v_a_1237_, v_a_1238_, v_a_1239_);
lean_dec(v_a_1239_);
lean_dec_ref(v_a_1238_);
lean_dec(v_a_1237_);
lean_dec_ref(v_a_1236_);
lean_dec(v_a_1235_);
lean_dec_ref(v_a_1234_);
return v_res_1241_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg(lean_object* v_decl_1242_, lean_object* v_x_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_){
_start:
{
lean_object* v_fvarId_1251_; lean_object* v_type_1252_; lean_object* v_value_1253_; lean_object* v___y_1255_; 
v_fvarId_1251_ = lean_ctor_get(v_decl_1242_, 0);
v_type_1252_ = lean_ctor_get(v_decl_1242_, 2);
v_value_1253_ = lean_ctor_get(v_decl_1242_, 3);
if (lean_obj_tag(v_value_1253_) == 5)
{
lean_object* v_i_1272_; lean_object* v___x_1273_; 
v_i_1272_ = lean_ctor_get(v_value_1253_, 0);
lean_inc_ref(v_i_1272_);
v___x_1273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1273_, 0, v_i_1272_);
v___y_1255_ = v___x_1273_;
goto v___jp_1254_;
}
else
{
lean_object* v___x_1274_; 
v___x_1274_ = lean_box(0);
v___y_1255_ = v___x_1274_;
goto v___jp_1254_;
}
v___jp_1254_:
{
lean_object* v_resetTargets_1256_; lean_object* v_unconditionalBorrows_1257_; lean_object* v_derivedValMap_1258_; lean_object* v_varMap_1259_; lean_object* v_jpLiveVarMap_1260_; lean_object* v_idx_1261_; uint8_t v___x_1262_; uint8_t v___x_1263_; uint8_t v___x_1264_; lean_object* v_varInfo_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v_ctx_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; 
v_resetTargets_1256_ = lean_ctor_get(v_a_1244_, 0);
v_unconditionalBorrows_1257_ = lean_ctor_get(v_a_1244_, 1);
v_derivedValMap_1258_ = lean_ctor_get(v_a_1244_, 2);
v_varMap_1259_ = lean_ctor_get(v_a_1244_, 3);
v_jpLiveVarMap_1260_ = lean_ctor_get(v_a_1244_, 4);
v_idx_1261_ = lean_ctor_get(v_a_1244_, 5);
v___x_1262_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1252_);
v___x_1263_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_1252_);
v___x_1264_ = l_Lean_Compiler_LCNF_LetValue_isPersistent(v_value_1253_);
lean_inc(v_idx_1261_);
v_varInfo_1265_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_varInfo_1265_, 0, v_idx_1261_);
lean_ctor_set(v_varInfo_1265_, 1, v___y_1255_);
lean_ctor_set_uint8(v_varInfo_1265_, sizeof(void*)*2, v___x_1262_);
lean_ctor_set_uint8(v_varInfo_1265_, sizeof(void*)*2 + 1, v___x_1263_);
lean_ctor_set_uint8(v_varInfo_1265_, sizeof(void*)*2 + 2, v___x_1264_);
lean_inc(v_varMap_1259_);
lean_inc(v_fvarId_1251_);
v___x_1266_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1251_, v_varInfo_1265_, v_varMap_1259_);
v___x_1267_ = lean_unsigned_to_nat(1u);
v___x_1268_ = lean_nat_add(v_idx_1261_, v___x_1267_);
lean_inc(v_jpLiveVarMap_1260_);
lean_inc(v_derivedValMap_1258_);
lean_inc(v_unconditionalBorrows_1257_);
lean_inc_ref(v_resetTargets_1256_);
v_ctx_1269_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_ctx_1269_, 0, v_resetTargets_1256_);
lean_ctor_set(v_ctx_1269_, 1, v_unconditionalBorrows_1257_);
lean_ctor_set(v_ctx_1269_, 2, v_derivedValMap_1258_);
lean_ctor_set(v_ctx_1269_, 3, v___x_1266_);
lean_ctor_set(v_ctx_1269_, 4, v_jpLiveVarMap_1260_);
lean_ctor_set(v_ctx_1269_, 5, v___x_1268_);
v___x_1270_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(v_ctx_1269_, v_decl_1242_);
lean_inc(v_a_1249_);
lean_inc_ref(v_a_1248_);
lean_inc(v_a_1247_);
lean_inc_ref(v_a_1246_);
lean_inc(v_a_1245_);
v___x_1271_ = lean_apply_7(v_x_1243_, v___x_1270_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_, lean_box(0));
return v___x_1271_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg___boxed(lean_object* v_decl_1275_, lean_object* v_x_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_){
_start:
{
lean_object* v_res_1284_; 
v_res_1284_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg(v_decl_1275_, v_x_1276_, v_a_1277_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_);
lean_dec(v_a_1282_);
lean_dec_ref(v_a_1281_);
lean_dec(v_a_1280_);
lean_dec_ref(v_a_1279_);
lean_dec(v_a_1278_);
lean_dec_ref(v_a_1277_);
return v_res_1284_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl(lean_object* v_00_u03b1_1285_, lean_object* v_decl_1286_, lean_object* v_x_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_){
_start:
{
lean_object* v_fvarId_1295_; lean_object* v_type_1296_; lean_object* v_value_1297_; lean_object* v___y_1299_; 
v_fvarId_1295_ = lean_ctor_get(v_decl_1286_, 0);
v_type_1296_ = lean_ctor_get(v_decl_1286_, 2);
v_value_1297_ = lean_ctor_get(v_decl_1286_, 3);
if (lean_obj_tag(v_value_1297_) == 5)
{
lean_object* v_i_1316_; lean_object* v___x_1317_; 
v_i_1316_ = lean_ctor_get(v_value_1297_, 0);
lean_inc_ref(v_i_1316_);
v___x_1317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1317_, 0, v_i_1316_);
v___y_1299_ = v___x_1317_;
goto v___jp_1298_;
}
else
{
lean_object* v___x_1318_; 
v___x_1318_ = lean_box(0);
v___y_1299_ = v___x_1318_;
goto v___jp_1298_;
}
v___jp_1298_:
{
lean_object* v_resetTargets_1300_; lean_object* v_unconditionalBorrows_1301_; lean_object* v_derivedValMap_1302_; lean_object* v_varMap_1303_; lean_object* v_jpLiveVarMap_1304_; lean_object* v_idx_1305_; uint8_t v___x_1306_; uint8_t v___x_1307_; uint8_t v___x_1308_; lean_object* v_varInfo_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v_ctx_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; 
v_resetTargets_1300_ = lean_ctor_get(v_a_1288_, 0);
v_unconditionalBorrows_1301_ = lean_ctor_get(v_a_1288_, 1);
v_derivedValMap_1302_ = lean_ctor_get(v_a_1288_, 2);
v_varMap_1303_ = lean_ctor_get(v_a_1288_, 3);
v_jpLiveVarMap_1304_ = lean_ctor_get(v_a_1288_, 4);
v_idx_1305_ = lean_ctor_get(v_a_1288_, 5);
v___x_1306_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1296_);
v___x_1307_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_1296_);
v___x_1308_ = l_Lean_Compiler_LCNF_LetValue_isPersistent(v_value_1297_);
lean_inc(v_idx_1305_);
v_varInfo_1309_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_varInfo_1309_, 0, v_idx_1305_);
lean_ctor_set(v_varInfo_1309_, 1, v___y_1299_);
lean_ctor_set_uint8(v_varInfo_1309_, sizeof(void*)*2, v___x_1306_);
lean_ctor_set_uint8(v_varInfo_1309_, sizeof(void*)*2 + 1, v___x_1307_);
lean_ctor_set_uint8(v_varInfo_1309_, sizeof(void*)*2 + 2, v___x_1308_);
lean_inc(v_varMap_1303_);
lean_inc(v_fvarId_1295_);
v___x_1310_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1295_, v_varInfo_1309_, v_varMap_1303_);
v___x_1311_ = lean_unsigned_to_nat(1u);
v___x_1312_ = lean_nat_add(v_idx_1305_, v___x_1311_);
lean_inc(v_jpLiveVarMap_1304_);
lean_inc(v_derivedValMap_1302_);
lean_inc(v_unconditionalBorrows_1301_);
lean_inc_ref(v_resetTargets_1300_);
v_ctx_1313_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_ctx_1313_, 0, v_resetTargets_1300_);
lean_ctor_set(v_ctx_1313_, 1, v_unconditionalBorrows_1301_);
lean_ctor_set(v_ctx_1313_, 2, v_derivedValMap_1302_);
lean_ctor_set(v_ctx_1313_, 3, v___x_1310_);
lean_ctor_set(v_ctx_1313_, 4, v_jpLiveVarMap_1304_);
lean_ctor_set(v_ctx_1313_, 5, v___x_1312_);
v___x_1314_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(v_ctx_1313_, v_decl_1286_);
lean_inc(v_a_1293_);
lean_inc_ref(v_a_1292_);
lean_inc(v_a_1291_);
lean_inc_ref(v_a_1290_);
lean_inc(v_a_1289_);
v___x_1315_ = lean_apply_7(v_x_1287_, v___x_1314_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, lean_box(0));
return v___x_1315_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___boxed(lean_object* v_00_u03b1_1319_, lean_object* v_decl_1320_, lean_object* v_x_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_){
_start:
{
lean_object* v_res_1329_; 
v_res_1329_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl(v_00_u03b1_1319_, v_decl_1320_, v_x_1321_, v_a_1322_, v_a_1323_, v_a_1324_, v_a_1325_, v_a_1326_, v_a_1327_);
lean_dec(v_a_1327_);
lean_dec_ref(v_a_1326_);
lean_dec(v_a_1325_);
lean_dec_ref(v_a_1324_);
lean_dec(v_a_1323_);
lean_dec_ref(v_a_1322_);
return v_res_1329_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg(lean_object* v_discr_1330_, lean_object* v_c_1331_, lean_object* v_x_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_){
_start:
{
lean_object* v_resetTargets_1340_; lean_object* v_unconditionalBorrows_1341_; lean_object* v_derivedValMap_1342_; lean_object* v_varMap_1343_; lean_object* v_jpLiveVarMap_1344_; lean_object* v_idx_1345_; lean_object* v___y_1347_; lean_object* v___f_1352_; lean_object* v___x_1353_; 
v_resetTargets_1340_ = lean_ctor_get(v_a_1333_, 0);
v_unconditionalBorrows_1341_ = lean_ctor_get(v_a_1333_, 1);
v_derivedValMap_1342_ = lean_ctor_get(v_a_1333_, 2);
v_varMap_1343_ = lean_ctor_get(v_a_1333_, 3);
v_jpLiveVarMap_1344_ = lean_ctor_get(v_a_1333_, 4);
v_idx_1345_ = lean_ctor_get(v_a_1333_, 5);
v___f_1352_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
lean_inc(v_discr_1330_);
lean_inc(v_varMap_1343_);
v___x_1353_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_1352_, v_varMap_1343_, v_discr_1330_);
if (lean_obj_tag(v___x_1353_) == 0)
{
lean_dec_ref(v_c_1331_);
lean_dec(v_discr_1330_);
lean_inc(v_varMap_1343_);
v___y_1347_ = v_varMap_1343_;
goto v___jp_1346_;
}
else
{
lean_object* v_val_1354_; lean_object* v___x_1356_; uint8_t v_isShared_1357_; uint8_t v_isSharedCheck_1375_; 
v_val_1354_ = lean_ctor_get(v___x_1353_, 0);
v_isSharedCheck_1375_ = !lean_is_exclusive(v___x_1353_);
if (v_isSharedCheck_1375_ == 0)
{
v___x_1356_ = v___x_1353_;
v_isShared_1357_ = v_isSharedCheck_1375_;
goto v_resetjp_1355_;
}
else
{
lean_inc(v_val_1354_);
lean_dec(v___x_1353_);
v___x_1356_ = lean_box(0);
v_isShared_1357_ = v_isSharedCheck_1375_;
goto v_resetjp_1355_;
}
v_resetjp_1355_:
{
uint8_t v_persistent_1358_; lean_object* v___x_1360_; uint8_t v_isShared_1361_; uint8_t v_isSharedCheck_1372_; 
v_persistent_1358_ = lean_ctor_get_uint8(v_val_1354_, sizeof(void*)*2 + 2);
v_isSharedCheck_1372_ = !lean_is_exclusive(v_val_1354_);
if (v_isSharedCheck_1372_ == 0)
{
lean_object* v_unused_1373_; lean_object* v_unused_1374_; 
v_unused_1373_ = lean_ctor_get(v_val_1354_, 1);
lean_dec(v_unused_1373_);
v_unused_1374_ = lean_ctor_get(v_val_1354_, 0);
lean_dec(v_unused_1374_);
v___x_1360_ = v_val_1354_;
v_isShared_1361_ = v_isSharedCheck_1372_;
goto v_resetjp_1359_;
}
else
{
lean_dec(v_val_1354_);
v___x_1360_ = lean_box(0);
v_isShared_1361_ = v_isSharedCheck_1372_;
goto v_resetjp_1359_;
}
v_resetjp_1359_:
{
uint8_t v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1366_; 
v___x_1362_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_c_1331_);
v___x_1363_ = lean_unsigned_to_nat(1u);
v___x_1364_ = lean_nat_add(v_idx_1345_, v___x_1363_);
if (v_isShared_1357_ == 0)
{
lean_ctor_set(v___x_1356_, 0, v_c_1331_);
v___x_1366_ = v___x_1356_;
goto v_reusejp_1365_;
}
else
{
lean_object* v_reuseFailAlloc_1371_; 
v_reuseFailAlloc_1371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1371_, 0, v_c_1331_);
v___x_1366_ = v_reuseFailAlloc_1371_;
goto v_reusejp_1365_;
}
v_reusejp_1365_:
{
lean_object* v___x_1368_; 
if (v_isShared_1361_ == 0)
{
lean_ctor_set(v___x_1360_, 1, v___x_1366_);
lean_ctor_set(v___x_1360_, 0, v___x_1364_);
v___x_1368_ = v___x_1360_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1370_; 
v_reuseFailAlloc_1370_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_1370_, 0, v___x_1364_);
lean_ctor_set(v_reuseFailAlloc_1370_, 1, v___x_1366_);
lean_ctor_set_uint8(v_reuseFailAlloc_1370_, sizeof(void*)*2 + 2, v_persistent_1358_);
v___x_1368_ = v_reuseFailAlloc_1370_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
lean_object* v___x_1369_; 
lean_ctor_set_uint8(v___x_1368_, sizeof(void*)*2, v___x_1362_);
lean_ctor_set_uint8(v___x_1368_, sizeof(void*)*2 + 1, v___x_1362_);
lean_inc(v_varMap_1343_);
v___x_1369_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_1330_, v___x_1368_, v_varMap_1343_);
v___y_1347_ = v___x_1369_;
goto v___jp_1346_;
}
}
}
}
}
v___jp_1346_:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; 
v___x_1348_ = lean_unsigned_to_nat(1u);
v___x_1349_ = lean_nat_add(v_idx_1345_, v___x_1348_);
lean_inc(v_jpLiveVarMap_1344_);
lean_inc(v_derivedValMap_1342_);
lean_inc(v_unconditionalBorrows_1341_);
lean_inc_ref(v_resetTargets_1340_);
v___x_1350_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1350_, 0, v_resetTargets_1340_);
lean_ctor_set(v___x_1350_, 1, v_unconditionalBorrows_1341_);
lean_ctor_set(v___x_1350_, 2, v_derivedValMap_1342_);
lean_ctor_set(v___x_1350_, 3, v___y_1347_);
lean_ctor_set(v___x_1350_, 4, v_jpLiveVarMap_1344_);
lean_ctor_set(v___x_1350_, 5, v___x_1349_);
lean_inc(v_a_1338_);
lean_inc_ref(v_a_1337_);
lean_inc(v_a_1336_);
lean_inc_ref(v_a_1335_);
lean_inc(v_a_1334_);
v___x_1351_ = lean_apply_7(v_x_1332_, v___x_1350_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, lean_box(0));
return v___x_1351_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg___boxed(lean_object* v_discr_1376_, lean_object* v_c_1377_, lean_object* v_x_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_, lean_object* v_a_1385_){
_start:
{
lean_object* v_res_1386_; 
v_res_1386_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg(v_discr_1376_, v_c_1377_, v_x_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v_a_1383_, v_a_1384_);
lean_dec(v_a_1384_);
lean_dec_ref(v_a_1383_);
lean_dec(v_a_1382_);
lean_dec_ref(v_a_1381_);
lean_dec(v_a_1380_);
lean_dec_ref(v_a_1379_);
return v_res_1386_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt(lean_object* v_00_u03b1_1387_, lean_object* v_discr_1388_, lean_object* v_c_1389_, lean_object* v_x_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_){
_start:
{
lean_object* v_resetTargets_1398_; lean_object* v_unconditionalBorrows_1399_; lean_object* v_derivedValMap_1400_; lean_object* v_varMap_1401_; lean_object* v_jpLiveVarMap_1402_; lean_object* v_idx_1403_; lean_object* v___y_1405_; lean_object* v___f_1410_; lean_object* v___x_1411_; 
v_resetTargets_1398_ = lean_ctor_get(v_a_1391_, 0);
v_unconditionalBorrows_1399_ = lean_ctor_get(v_a_1391_, 1);
v_derivedValMap_1400_ = lean_ctor_get(v_a_1391_, 2);
v_varMap_1401_ = lean_ctor_get(v_a_1391_, 3);
v_jpLiveVarMap_1402_ = lean_ctor_get(v_a_1391_, 4);
v_idx_1403_ = lean_ctor_get(v_a_1391_, 5);
v___f_1410_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
lean_inc(v_discr_1388_);
lean_inc(v_varMap_1401_);
v___x_1411_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_1410_, v_varMap_1401_, v_discr_1388_);
if (lean_obj_tag(v___x_1411_) == 0)
{
lean_dec_ref(v_c_1389_);
lean_dec(v_discr_1388_);
lean_inc(v_varMap_1401_);
v___y_1405_ = v_varMap_1401_;
goto v___jp_1404_;
}
else
{
lean_object* v_val_1412_; lean_object* v___x_1414_; uint8_t v_isShared_1415_; uint8_t v_isSharedCheck_1433_; 
v_val_1412_ = lean_ctor_get(v___x_1411_, 0);
v_isSharedCheck_1433_ = !lean_is_exclusive(v___x_1411_);
if (v_isSharedCheck_1433_ == 0)
{
v___x_1414_ = v___x_1411_;
v_isShared_1415_ = v_isSharedCheck_1433_;
goto v_resetjp_1413_;
}
else
{
lean_inc(v_val_1412_);
lean_dec(v___x_1411_);
v___x_1414_ = lean_box(0);
v_isShared_1415_ = v_isSharedCheck_1433_;
goto v_resetjp_1413_;
}
v_resetjp_1413_:
{
uint8_t v_persistent_1416_; lean_object* v___x_1418_; uint8_t v_isShared_1419_; uint8_t v_isSharedCheck_1430_; 
v_persistent_1416_ = lean_ctor_get_uint8(v_val_1412_, sizeof(void*)*2 + 2);
v_isSharedCheck_1430_ = !lean_is_exclusive(v_val_1412_);
if (v_isSharedCheck_1430_ == 0)
{
lean_object* v_unused_1431_; lean_object* v_unused_1432_; 
v_unused_1431_ = lean_ctor_get(v_val_1412_, 1);
lean_dec(v_unused_1431_);
v_unused_1432_ = lean_ctor_get(v_val_1412_, 0);
lean_dec(v_unused_1432_);
v___x_1418_ = v_val_1412_;
v_isShared_1419_ = v_isSharedCheck_1430_;
goto v_resetjp_1417_;
}
else
{
lean_dec(v_val_1412_);
v___x_1418_ = lean_box(0);
v_isShared_1419_ = v_isSharedCheck_1430_;
goto v_resetjp_1417_;
}
v_resetjp_1417_:
{
uint8_t v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1424_; 
v___x_1420_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_c_1389_);
v___x_1421_ = lean_unsigned_to_nat(1u);
v___x_1422_ = lean_nat_add(v_idx_1403_, v___x_1421_);
if (v_isShared_1415_ == 0)
{
lean_ctor_set(v___x_1414_, 0, v_c_1389_);
v___x_1424_ = v___x_1414_;
goto v_reusejp_1423_;
}
else
{
lean_object* v_reuseFailAlloc_1429_; 
v_reuseFailAlloc_1429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1429_, 0, v_c_1389_);
v___x_1424_ = v_reuseFailAlloc_1429_;
goto v_reusejp_1423_;
}
v_reusejp_1423_:
{
lean_object* v___x_1426_; 
if (v_isShared_1419_ == 0)
{
lean_ctor_set(v___x_1418_, 1, v___x_1424_);
lean_ctor_set(v___x_1418_, 0, v___x_1422_);
v___x_1426_ = v___x_1418_;
goto v_reusejp_1425_;
}
else
{
lean_object* v_reuseFailAlloc_1428_; 
v_reuseFailAlloc_1428_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_1428_, 0, v___x_1422_);
lean_ctor_set(v_reuseFailAlloc_1428_, 1, v___x_1424_);
lean_ctor_set_uint8(v_reuseFailAlloc_1428_, sizeof(void*)*2 + 2, v_persistent_1416_);
v___x_1426_ = v_reuseFailAlloc_1428_;
goto v_reusejp_1425_;
}
v_reusejp_1425_:
{
lean_object* v___x_1427_; 
lean_ctor_set_uint8(v___x_1426_, sizeof(void*)*2, v___x_1420_);
lean_ctor_set_uint8(v___x_1426_, sizeof(void*)*2 + 1, v___x_1420_);
lean_inc(v_varMap_1401_);
v___x_1427_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_1388_, v___x_1426_, v_varMap_1401_);
v___y_1405_ = v___x_1427_;
goto v___jp_1404_;
}
}
}
}
}
v___jp_1404_:
{
lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; 
v___x_1406_ = lean_unsigned_to_nat(1u);
v___x_1407_ = lean_nat_add(v_idx_1403_, v___x_1406_);
lean_inc(v_jpLiveVarMap_1402_);
lean_inc(v_derivedValMap_1400_);
lean_inc(v_unconditionalBorrows_1399_);
lean_inc_ref(v_resetTargets_1398_);
v___x_1408_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1408_, 0, v_resetTargets_1398_);
lean_ctor_set(v___x_1408_, 1, v_unconditionalBorrows_1399_);
lean_ctor_set(v___x_1408_, 2, v_derivedValMap_1400_);
lean_ctor_set(v___x_1408_, 3, v___y_1405_);
lean_ctor_set(v___x_1408_, 4, v_jpLiveVarMap_1402_);
lean_ctor_set(v___x_1408_, 5, v___x_1407_);
lean_inc(v_a_1396_);
lean_inc_ref(v_a_1395_);
lean_inc(v_a_1394_);
lean_inc_ref(v_a_1393_);
lean_inc(v_a_1392_);
v___x_1409_ = lean_apply_7(v_x_1390_, v___x_1408_, v_a_1392_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_, lean_box(0));
return v___x_1409_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___boxed(lean_object* v_00_u03b1_1434_, lean_object* v_discr_1435_, lean_object* v_c_1436_, lean_object* v_x_1437_, lean_object* v_a_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_, lean_object* v_a_1443_, lean_object* v_a_1444_){
_start:
{
lean_object* v_res_1445_; 
v_res_1445_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt(v_00_u03b1_1434_, v_discr_1435_, v_c_1436_, v_x_1437_, v_a_1438_, v_a_1439_, v_a_1440_, v_a_1441_, v_a_1442_, v_a_1443_);
lean_dec(v_a_1443_);
lean_dec_ref(v_a_1442_);
lean_dec(v_a_1441_);
lean_dec_ref(v_a_1440_);
lean_dec(v_a_1439_);
lean_dec_ref(v_a_1438_);
return v_res_1445_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg(lean_object* v_x_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_){
_start:
{
lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; 
v___x_1454_ = lean_st_ref_get(v_a_1448_);
v___x_1455_ = lean_st_ref_take(v_a_1448_);
lean_dec(v___x_1455_);
v___x_1456_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_1457_ = lean_st_ref_put(v_a_1448_, v___x_1456_);
lean_inc(v_a_1452_);
lean_inc_ref(v_a_1451_);
lean_inc(v_a_1450_);
lean_inc_ref(v_a_1449_);
lean_inc(v_a_1448_);
lean_inc_ref(v_a_1447_);
v___x_1458_ = lean_apply_7(v_x_1446_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_, v_a_1451_, v_a_1452_, lean_box(0));
if (lean_obj_tag(v___x_1458_) == 0)
{
lean_object* v_a_1459_; lean_object* v___x_1461_; uint8_t v_isShared_1462_; uint8_t v_isSharedCheck_1470_; 
v_a_1459_ = lean_ctor_get(v___x_1458_, 0);
v_isSharedCheck_1470_ = !lean_is_exclusive(v___x_1458_);
if (v_isSharedCheck_1470_ == 0)
{
v___x_1461_ = v___x_1458_;
v_isShared_1462_ = v_isSharedCheck_1470_;
goto v_resetjp_1460_;
}
else
{
lean_inc(v_a_1459_);
lean_dec(v___x_1458_);
v___x_1461_ = lean_box(0);
v_isShared_1462_ = v_isSharedCheck_1470_;
goto v_resetjp_1460_;
}
v_resetjp_1460_:
{
lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1468_; 
v___x_1463_ = lean_st_ref_get(v_a_1448_);
v___x_1464_ = lean_st_ref_take(v_a_1448_);
lean_dec(v___x_1464_);
v___x_1465_ = lean_st_ref_put(v_a_1448_, v___x_1454_);
v___x_1466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1466_, 0, v_a_1459_);
lean_ctor_set(v___x_1466_, 1, v___x_1463_);
if (v_isShared_1462_ == 0)
{
lean_ctor_set(v___x_1461_, 0, v___x_1466_);
v___x_1468_ = v___x_1461_;
goto v_reusejp_1467_;
}
else
{
lean_object* v_reuseFailAlloc_1469_; 
v_reuseFailAlloc_1469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1469_, 0, v___x_1466_);
v___x_1468_ = v_reuseFailAlloc_1469_;
goto v_reusejp_1467_;
}
v_reusejp_1467_:
{
return v___x_1468_;
}
}
}
else
{
lean_object* v_a_1471_; lean_object* v___x_1473_; uint8_t v_isShared_1474_; uint8_t v_isSharedCheck_1478_; 
lean_dec(v___x_1454_);
v_a_1471_ = lean_ctor_get(v___x_1458_, 0);
v_isSharedCheck_1478_ = !lean_is_exclusive(v___x_1458_);
if (v_isSharedCheck_1478_ == 0)
{
v___x_1473_ = v___x_1458_;
v_isShared_1474_ = v_isSharedCheck_1478_;
goto v_resetjp_1472_;
}
else
{
lean_inc(v_a_1471_);
lean_dec(v___x_1458_);
v___x_1473_ = lean_box(0);
v_isShared_1474_ = v_isSharedCheck_1478_;
goto v_resetjp_1472_;
}
v_resetjp_1472_:
{
lean_object* v___x_1476_; 
if (v_isShared_1474_ == 0)
{
v___x_1476_ = v___x_1473_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v_a_1471_);
v___x_1476_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1475_;
}
v_reusejp_1475_:
{
return v___x_1476_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg___boxed(lean_object* v_x_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_){
_start:
{
lean_object* v_res_1487_; 
v_res_1487_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg(v_x_1479_, v_a_1480_, v_a_1481_, v_a_1482_, v_a_1483_, v_a_1484_, v_a_1485_);
lean_dec(v_a_1485_);
lean_dec_ref(v_a_1484_);
lean_dec(v_a_1483_);
lean_dec_ref(v_a_1482_);
lean_dec(v_a_1481_);
lean_dec_ref(v_a_1480_);
return v_res_1487_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars(lean_object* v_00_u03b1_1488_, lean_object* v_x_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_){
_start:
{
lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; 
v___x_1497_ = lean_st_ref_get(v_a_1491_);
v___x_1498_ = lean_st_ref_take(v_a_1491_);
lean_dec(v___x_1498_);
v___x_1499_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_1500_ = lean_st_ref_put(v_a_1491_, v___x_1499_);
lean_inc(v_a_1495_);
lean_inc_ref(v_a_1494_);
lean_inc(v_a_1493_);
lean_inc_ref(v_a_1492_);
lean_inc(v_a_1491_);
lean_inc_ref(v_a_1490_);
v___x_1501_ = lean_apply_7(v_x_1489_, v_a_1490_, v_a_1491_, v_a_1492_, v_a_1493_, v_a_1494_, v_a_1495_, lean_box(0));
if (lean_obj_tag(v___x_1501_) == 0)
{
lean_object* v_a_1502_; lean_object* v___x_1504_; uint8_t v_isShared_1505_; uint8_t v_isSharedCheck_1513_; 
v_a_1502_ = lean_ctor_get(v___x_1501_, 0);
v_isSharedCheck_1513_ = !lean_is_exclusive(v___x_1501_);
if (v_isSharedCheck_1513_ == 0)
{
v___x_1504_ = v___x_1501_;
v_isShared_1505_ = v_isSharedCheck_1513_;
goto v_resetjp_1503_;
}
else
{
lean_inc(v_a_1502_);
lean_dec(v___x_1501_);
v___x_1504_ = lean_box(0);
v_isShared_1505_ = v_isSharedCheck_1513_;
goto v_resetjp_1503_;
}
v_resetjp_1503_:
{
lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1511_; 
v___x_1506_ = lean_st_ref_get(v_a_1491_);
v___x_1507_ = lean_st_ref_take(v_a_1491_);
lean_dec(v___x_1507_);
v___x_1508_ = lean_st_ref_put(v_a_1491_, v___x_1497_);
v___x_1509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1509_, 0, v_a_1502_);
lean_ctor_set(v___x_1509_, 1, v___x_1506_);
if (v_isShared_1505_ == 0)
{
lean_ctor_set(v___x_1504_, 0, v___x_1509_);
v___x_1511_ = v___x_1504_;
goto v_reusejp_1510_;
}
else
{
lean_object* v_reuseFailAlloc_1512_; 
v_reuseFailAlloc_1512_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1512_, 0, v___x_1509_);
v___x_1511_ = v_reuseFailAlloc_1512_;
goto v_reusejp_1510_;
}
v_reusejp_1510_:
{
return v___x_1511_;
}
}
}
else
{
lean_object* v_a_1514_; lean_object* v___x_1516_; uint8_t v_isShared_1517_; uint8_t v_isSharedCheck_1521_; 
lean_dec(v___x_1497_);
v_a_1514_ = lean_ctor_get(v___x_1501_, 0);
v_isSharedCheck_1521_ = !lean_is_exclusive(v___x_1501_);
if (v_isSharedCheck_1521_ == 0)
{
v___x_1516_ = v___x_1501_;
v_isShared_1517_ = v_isSharedCheck_1521_;
goto v_resetjp_1515_;
}
else
{
lean_inc(v_a_1514_);
lean_dec(v___x_1501_);
v___x_1516_ = lean_box(0);
v_isShared_1517_ = v_isSharedCheck_1521_;
goto v_resetjp_1515_;
}
v_resetjp_1515_:
{
lean_object* v___x_1519_; 
if (v_isShared_1517_ == 0)
{
v___x_1519_ = v___x_1516_;
goto v_reusejp_1518_;
}
else
{
lean_object* v_reuseFailAlloc_1520_; 
v_reuseFailAlloc_1520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1520_, 0, v_a_1514_);
v___x_1519_ = v_reuseFailAlloc_1520_;
goto v_reusejp_1518_;
}
v_reusejp_1518_:
{
return v___x_1519_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___boxed(lean_object* v_00_u03b1_1522_, lean_object* v_x_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_){
_start:
{
lean_object* v_res_1531_; 
v_res_1531_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars(v_00_u03b1_1522_, v_x_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_);
lean_dec(v_a_1529_);
lean_dec_ref(v_a_1528_);
lean_dec(v_a_1527_);
lean_dec_ref(v_a_1526_);
lean_dec(v_a_1525_);
lean_dec_ref(v_a_1524_);
return v_res_1531_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0(lean_object* v_liveVars_1532_, lean_object* v___x_1533_, lean_object* v___x_1534_, uint8_t v___x_1535_, lean_object* v_v_1536_){
_start:
{
lean_object* v_vars_1537_; lean_object* v_borrows_1538_; uint8_t v___x_1539_; 
v_vars_1537_ = lean_ctor_get(v_liveVars_1532_, 0);
v_borrows_1538_ = lean_ctor_get(v_liveVars_1532_, 1);
lean_inc(v_v_1536_);
lean_inc_ref(v___x_1534_);
lean_inc_ref(v___x_1533_);
v___x_1539_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1533_, v___x_1534_, v_vars_1537_, v_v_1536_);
if (v___x_1539_ == 0)
{
uint8_t v___x_1540_; 
v___x_1540_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1533_, v___x_1534_, v_borrows_1538_, v_v_1536_);
if (v___x_1540_ == 0)
{
return v___x_1535_;
}
else
{
return v___x_1539_;
}
}
else
{
uint8_t v___x_1541_; 
lean_dec(v_v_1536_);
lean_dec_ref(v___x_1534_);
lean_dec_ref(v___x_1533_);
v___x_1541_ = 0;
return v___x_1541_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0___boxed(lean_object* v_liveVars_1542_, lean_object* v___x_1543_, lean_object* v___x_1544_, lean_object* v___x_1545_, lean_object* v_v_1546_){
_start:
{
uint8_t v___x_367__boxed_1547_; uint8_t v_res_1548_; lean_object* v_r_1549_; 
v___x_367__boxed_1547_ = lean_unbox(v___x_1545_);
v_res_1548_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0(v_liveVars_1542_, v___x_1543_, v___x_1544_, v___x_367__boxed_1547_, v_v_1546_);
lean_dec_ref(v_liveVars_1542_);
v_r_1549_ = lean_box(v_res_1548_);
return v_r_1549_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1(lean_object* v___f_1550_, lean_object* v___x_1551_, lean_object* v_derivedValMap_1552_, lean_object* v_shouldAdd_1553_, lean_object* v___x_1554_, lean_object* v___x_1555_, lean_object* v_liveVars_1556_, lean_object* v_child_1557_){
_start:
{
lean_object* v_cinfo_1574_; lean_object* v_parents_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; uint8_t v___x_1579_; 
lean_inc(v_child_1557_);
lean_inc(v_derivedValMap_1552_);
v_cinfo_1574_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_1550_, v___x_1551_, v_derivedValMap_1552_, v_child_1557_);
v_parents_1575_ = lean_ctor_get(v_cinfo_1574_, 0);
lean_inc_ref(v_parents_1575_);
lean_dec(v_cinfo_1574_);
v___x_1576_ = lean_unsigned_to_nat(0u);
v___x_1577_ = lean_array_get_size(v_parents_1575_);
v___x_1578_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v___x_1579_ = lean_nat_dec_lt(v___x_1576_, v___x_1577_);
if (v___x_1579_ == 0)
{
lean_dec_ref(v_parents_1575_);
goto v___jp_1558_;
}
else
{
if (v___x_1579_ == 0)
{
lean_dec_ref(v_parents_1575_);
goto v___jp_1558_;
}
else
{
lean_object* v___x_1580_; lean_object* v___f_1581_; size_t v___x_1582_; size_t v___x_1583_; lean_object* v___x_1584_; uint8_t v___x_1585_; 
v___x_1580_ = lean_box(v___x_1579_);
lean_inc_ref(v___x_1555_);
lean_inc_ref(v___x_1554_);
lean_inc_ref(v_liveVars_1556_);
v___f_1581_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1581_, 0, v_liveVars_1556_);
lean_closure_set(v___f_1581_, 1, v___x_1554_);
lean_closure_set(v___f_1581_, 2, v___x_1555_);
lean_closure_set(v___f_1581_, 3, v___x_1580_);
v___x_1582_ = ((size_t)0ULL);
v___x_1583_ = lean_usize_of_nat(v___x_1577_);
v___x_1584_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_1578_, v___f_1581_, v_parents_1575_, v___x_1582_, v___x_1583_);
v___x_1585_ = lean_unbox(v___x_1584_);
lean_dec(v___x_1584_);
if (v___x_1585_ == 0)
{
goto v___jp_1558_;
}
else
{
lean_object* v___x_1586_; 
lean_dec_ref(v___x_1555_);
lean_dec_ref(v___x_1554_);
v___x_1586_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_child_1557_, v_derivedValMap_1552_, v_liveVars_1556_, v_shouldAdd_1553_);
return v___x_1586_;
}
}
}
v___jp_1558_:
{
lean_object* v___x_1559_; uint8_t v___x_1560_; 
lean_inc_ref(v_shouldAdd_1553_);
lean_inc(v_child_1557_);
v___x_1559_ = lean_apply_1(v_shouldAdd_1553_, v_child_1557_);
v___x_1560_ = lean_unbox(v___x_1559_);
if (v___x_1560_ == 0)
{
lean_object* v___x_1561_; 
lean_dec_ref(v___x_1555_);
lean_dec_ref(v___x_1554_);
v___x_1561_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_child_1557_, v_derivedValMap_1552_, v_liveVars_1556_, v_shouldAdd_1553_);
return v___x_1561_;
}
else
{
lean_object* v_vars_1562_; lean_object* v_borrows_1563_; lean_object* v___x_1565_; uint8_t v_isShared_1566_; uint8_t v_isSharedCheck_1573_; 
v_vars_1562_ = lean_ctor_get(v_liveVars_1556_, 0);
v_borrows_1563_ = lean_ctor_get(v_liveVars_1556_, 1);
v_isSharedCheck_1573_ = !lean_is_exclusive(v_liveVars_1556_);
if (v_isSharedCheck_1573_ == 0)
{
v___x_1565_ = v_liveVars_1556_;
v_isShared_1566_ = v_isSharedCheck_1573_;
goto v_resetjp_1564_;
}
else
{
lean_inc(v_borrows_1563_);
lean_inc(v_vars_1562_);
lean_dec(v_liveVars_1556_);
v___x_1565_ = lean_box(0);
v_isShared_1566_ = v_isSharedCheck_1573_;
goto v_resetjp_1564_;
}
v_resetjp_1564_:
{
lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1570_; 
v___x_1567_ = lean_box(0);
lean_inc(v_child_1557_);
v___x_1568_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_1554_, v___x_1555_, v_borrows_1563_, v_child_1557_, v___x_1567_);
if (v_isShared_1566_ == 0)
{
lean_ctor_set(v___x_1565_, 1, v___x_1568_);
v___x_1570_ = v___x_1565_;
goto v_reusejp_1569_;
}
else
{
lean_object* v_reuseFailAlloc_1572_; 
v_reuseFailAlloc_1572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1572_, 0, v_vars_1562_);
lean_ctor_set(v_reuseFailAlloc_1572_, 1, v___x_1568_);
v___x_1570_ = v_reuseFailAlloc_1572_;
goto v_reusejp_1569_;
}
v_reusejp_1569_:
{
lean_object* v___x_1571_; 
v___x_1571_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_child_1557_, v_derivedValMap_1552_, v___x_1570_, v_shouldAdd_1553_);
return v___x_1571_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1___boxed(lean_object* v___f_1587_, lean_object* v___x_1588_, lean_object* v_derivedValMap_1589_, lean_object* v_shouldAdd_1590_, lean_object* v___x_1591_, lean_object* v___x_1592_, lean_object* v_liveVars_1593_, lean_object* v_child_1594_){
_start:
{
lean_object* v_res_1595_; 
v_res_1595_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1(v___f_1587_, v___x_1588_, v_derivedValMap_1589_, v_shouldAdd_1590_, v___x_1591_, v___x_1592_, v_liveVars_1593_, v_child_1594_);
lean_dec_ref(v___x_1588_);
return v_res_1595_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(lean_object* v_fvarId_1596_, lean_object* v_derivedValMap_1597_, lean_object* v_liveVars_1598_, lean_object* v_shouldAdd_1599_){
_start:
{
lean_object* v___f_1600_; lean_object* v___x_1601_; 
v___f_1600_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
lean_inc(v_derivedValMap_1597_);
v___x_1601_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_1600_, v_derivedValMap_1597_, v_fvarId_1596_);
if (lean_obj_tag(v___x_1601_) == 1)
{
lean_object* v_val_1602_; lean_object* v_children_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___f_1607_; lean_object* v___x_1608_; 
v_val_1602_ = lean_ctor_get(v___x_1601_, 0);
lean_inc(v_val_1602_);
lean_dec_ref_known(v___x_1601_, 1);
v_children_1603_ = lean_ctor_get(v_val_1602_, 1);
lean_inc(v_children_1603_);
lean_dec(v_val_1602_);
v___x_1604_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default));
v___x_1605_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_1606_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___f_1607_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1___boxed), 8, 6);
lean_closure_set(v___f_1607_, 0, v___f_1600_);
lean_closure_set(v___f_1607_, 1, v___x_1604_);
lean_closure_set(v___f_1607_, 2, v_derivedValMap_1597_);
lean_closure_set(v___f_1607_, 3, v_shouldAdd_1599_);
lean_closure_set(v___f_1607_, 4, v___x_1605_);
lean_closure_set(v___f_1607_, 5, v___x_1606_);
v___x_1608_ = l_List_foldl___redArg(v___f_1607_, v_liveVars_1598_, v_children_1603_);
return v___x_1608_;
}
else
{
lean_dec(v___x_1601_);
lean_dec_ref(v_shouldAdd_1599_);
lean_dec(v_derivedValMap_1597_);
return v_liveVars_1598_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0(lean_object* v_val_1609_, lean_object* v___x_1610_, lean_object* v___x_1611_, lean_object* v_shouldBorrow_1612_, uint8_t v___x_1613_, lean_object* v_y_1614_){
_start:
{
lean_object* v_vars_1615_; uint8_t v___x_1616_; 
v_vars_1615_ = lean_ctor_get(v_val_1609_, 0);
lean_inc(v_y_1614_);
v___x_1616_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1610_, v___x_1611_, v_vars_1615_, v_y_1614_);
if (v___x_1616_ == 0)
{
lean_object* v___x_1617_; uint8_t v___x_1618_; 
v___x_1617_ = lean_apply_1(v_shouldBorrow_1612_, v_y_1614_);
v___x_1618_ = lean_unbox(v___x_1617_);
return v___x_1618_;
}
else
{
lean_dec(v_y_1614_);
lean_dec_ref(v_shouldBorrow_1612_);
return v___x_1613_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0___boxed(lean_object* v_val_1619_, lean_object* v___x_1620_, lean_object* v___x_1621_, lean_object* v_shouldBorrow_1622_, lean_object* v___x_1623_, lean_object* v_y_1624_){
_start:
{
uint8_t v___x_1972__boxed_1625_; uint8_t v_res_1626_; lean_object* v_r_1627_; 
v___x_1972__boxed_1625_ = lean_unbox(v___x_1623_);
v_res_1626_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0(v_val_1619_, v___x_1620_, v___x_1621_, v_shouldBorrow_1622_, v___x_1972__boxed_1625_, v_y_1624_);
lean_dec_ref(v_val_1619_);
v_r_1627_ = lean_box(v_res_1626_);
return v_r_1627_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg(lean_object* v_fvarId_1628_, lean_object* v_shouldBorrow_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_){
_start:
{
lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v_vars_1636_; uint8_t v___x_1637_; 
v___x_1633_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_1634_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_1635_ = lean_st_ref_get(v_a_1631_);
v_vars_1636_ = lean_ctor_get(v___x_1635_, 0);
lean_inc_ref(v_vars_1636_);
lean_dec(v___x_1635_);
lean_inc(v_fvarId_1628_);
v___x_1637_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1633_, v___x_1634_, v_vars_1636_, v_fvarId_1628_);
lean_dec_ref(v_vars_1636_);
if (v___x_1637_ == 0)
{
lean_object* v_derivedValMap_1638_; lean_object* v___x_1639_; lean_object* v_vars_1640_; lean_object* v_borrows_1641_; lean_object* v___x_1643_; uint8_t v_isShared_1644_; uint8_t v_isSharedCheck_1657_; 
v_derivedValMap_1638_ = lean_ctor_get(v_a_1630_, 2);
v___x_1639_ = lean_st_ref_take(v_a_1631_);
v_vars_1640_ = lean_ctor_get(v___x_1639_, 0);
v_borrows_1641_ = lean_ctor_get(v___x_1639_, 1);
v_isSharedCheck_1657_ = !lean_is_exclusive(v___x_1639_);
if (v_isSharedCheck_1657_ == 0)
{
v___x_1643_ = v___x_1639_;
v_isShared_1644_ = v_isSharedCheck_1657_;
goto v_resetjp_1642_;
}
else
{
lean_inc(v_borrows_1641_);
lean_inc(v_vars_1640_);
lean_dec(v___x_1639_);
v___x_1643_ = lean_box(0);
v_isShared_1644_ = v_isSharedCheck_1657_;
goto v_resetjp_1642_;
}
v_resetjp_1642_:
{
lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1648_; 
v___x_1645_ = lean_box(0);
lean_inc(v_fvarId_1628_);
v___x_1646_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_1633_, v___x_1634_, v_vars_1640_, v_fvarId_1628_, v___x_1645_);
if (v_isShared_1644_ == 0)
{
lean_ctor_set(v___x_1643_, 0, v___x_1646_);
v___x_1648_ = v___x_1643_;
goto v_reusejp_1647_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v___x_1646_);
lean_ctor_set(v_reuseFailAlloc_1656_, 1, v_borrows_1641_);
v___x_1648_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1647_;
}
v_reusejp_1647_:
{
lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___f_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; 
v___x_1649_ = lean_st_ref_put(v_a_1631_, v___x_1648_);
v___x_1650_ = lean_st_ref_take(v_a_1631_);
v___x_1651_ = lean_box(v___x_1637_);
lean_inc(v___x_1650_);
v___f_1652_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1652_, 0, v___x_1650_);
lean_closure_set(v___f_1652_, 1, v___x_1633_);
lean_closure_set(v___f_1652_, 2, v___x_1634_);
lean_closure_set(v___f_1652_, 3, v_shouldBorrow_1629_);
lean_closure_set(v___f_1652_, 4, v___x_1651_);
lean_inc(v_derivedValMap_1638_);
v___x_1653_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_fvarId_1628_, v_derivedValMap_1638_, v___x_1650_, v___f_1652_);
v___x_1654_ = lean_st_ref_put(v_a_1631_, v___x_1653_);
v___x_1655_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1655_, 0, v___x_1645_);
return v___x_1655_;
}
}
}
else
{
lean_object* v___x_1658_; lean_object* v___x_1659_; 
lean_dec_ref(v_shouldBorrow_1629_);
lean_dec(v_fvarId_1628_);
v___x_1658_ = lean_box(0);
v___x_1659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1659_, 0, v___x_1658_);
return v___x_1659_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___boxed(lean_object* v_fvarId_1660_, lean_object* v_shouldBorrow_1661_, lean_object* v_a_1662_, lean_object* v_a_1663_, lean_object* v_a_1664_){
_start:
{
lean_object* v_res_1665_; 
v_res_1665_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg(v_fvarId_1660_, v_shouldBorrow_1661_, v_a_1662_, v_a_1663_);
lean_dec(v_a_1663_);
lean_dec_ref(v_a_1662_);
return v_res_1665_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar(lean_object* v_fvarId_1666_, lean_object* v_shouldBorrow_1667_, lean_object* v_a_1668_, lean_object* v_a_1669_, lean_object* v_a_1670_, lean_object* v_a_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_){
_start:
{
lean_object* v___x_1675_; 
v___x_1675_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg(v_fvarId_1666_, v_shouldBorrow_1667_, v_a_1668_, v_a_1669_);
return v___x_1675_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___boxed(lean_object* v_fvarId_1676_, lean_object* v_shouldBorrow_1677_, lean_object* v_a_1678_, lean_object* v_a_1679_, lean_object* v_a_1680_, lean_object* v_a_1681_, lean_object* v_a_1682_, lean_object* v_a_1683_, lean_object* v_a_1684_){
_start:
{
lean_object* v_res_1685_; 
v_res_1685_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar(v_fvarId_1676_, v_shouldBorrow_1677_, v_a_1678_, v_a_1679_, v_a_1680_, v_a_1681_, v_a_1682_, v_a_1683_);
lean_dec(v_a_1683_);
lean_dec_ref(v_a_1682_);
lean_dec(v_a_1681_);
lean_dec_ref(v_a_1680_);
lean_dec(v_a_1679_);
lean_dec_ref(v_a_1678_);
return v_res_1685_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(lean_object* v_liveVars_1686_, lean_object* v_as_1687_, size_t v_i_1688_, size_t v_stop_1689_){
_start:
{
uint8_t v___x_1694_; 
v___x_1694_ = lean_usize_dec_eq(v_i_1688_, v_stop_1689_);
if (v___x_1694_ == 0)
{
lean_object* v_vars_1695_; lean_object* v_borrows_1696_; lean_object* v___x_1697_; uint8_t v___x_1698_; 
v_vars_1695_ = lean_ctor_get(v_liveVars_1686_, 0);
v_borrows_1696_ = lean_ctor_get(v_liveVars_1686_, 1);
v___x_1697_ = lean_array_uget_borrowed(v_as_1687_, v_i_1688_);
v___x_1698_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1695_, v___x_1697_);
if (v___x_1698_ == 0)
{
uint8_t v___x_1699_; 
v___x_1699_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_1696_, v___x_1697_);
if (v___x_1699_ == 0)
{
uint8_t v___x_1700_; 
v___x_1700_ = 1;
return v___x_1700_;
}
else
{
goto v___jp_1690_;
}
}
else
{
goto v___jp_1690_;
}
}
else
{
uint8_t v___x_1701_; 
v___x_1701_ = 0;
return v___x_1701_;
}
v___jp_1690_:
{
size_t v___x_1691_; size_t v___x_1692_; 
v___x_1691_ = ((size_t)1ULL);
v___x_1692_ = lean_usize_add(v_i_1688_, v___x_1691_);
v_i_1688_ = v___x_1692_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3___boxed(lean_object* v_liveVars_1702_, lean_object* v_as_1703_, lean_object* v_i_1704_, lean_object* v_stop_1705_){
_start:
{
size_t v_i_boxed_1706_; size_t v_stop_boxed_1707_; uint8_t v_res_1708_; lean_object* v_r_1709_; 
v_i_boxed_1706_ = lean_unbox_usize(v_i_1704_);
lean_dec(v_i_1704_);
v_stop_boxed_1707_ = lean_unbox_usize(v_stop_1705_);
lean_dec(v_stop_1705_);
v_res_1708_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_liveVars_1702_, v_as_1703_, v_i_boxed_1706_, v_stop_boxed_1707_);
lean_dec_ref(v_as_1703_);
lean_dec_ref(v_liveVars_1702_);
v_r_1709_ = lean_box(v_res_1708_);
return v_r_1709_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(lean_object* v_y_1710_, lean_object* v_as_1711_, size_t v_i_1712_, size_t v_stop_1713_){
_start:
{
uint8_t v___x_1718_; 
v___x_1718_ = lean_usize_dec_eq(v_i_1712_, v_stop_1713_);
if (v___x_1718_ == 0)
{
lean_object* v___x_1719_; 
v___x_1719_ = lean_array_uget_borrowed(v_as_1711_, v_i_1712_);
if (lean_obj_tag(v___x_1719_) == 0)
{
goto v___jp_1714_;
}
else
{
lean_object* v_fvarId_1720_; uint8_t v___x_1721_; 
v_fvarId_1720_ = lean_ctor_get(v___x_1719_, 0);
v___x_1721_ = l_Lean_instBEqFVarId_beq(v_y_1710_, v_fvarId_1720_);
if (v___x_1721_ == 0)
{
goto v___jp_1714_;
}
else
{
return v___x_1721_;
}
}
}
else
{
uint8_t v___x_1722_; 
v___x_1722_ = 0;
return v___x_1722_;
}
v___jp_1714_:
{
size_t v___x_1715_; size_t v___x_1716_; 
v___x_1715_ = ((size_t)1ULL);
v___x_1716_ = lean_usize_add(v_i_1712_, v___x_1715_);
v_i_1712_ = v___x_1716_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0___boxed(lean_object* v_y_1723_, lean_object* v_as_1724_, lean_object* v_i_1725_, lean_object* v_stop_1726_){
_start:
{
size_t v_i_boxed_1727_; size_t v_stop_boxed_1728_; uint8_t v_res_1729_; lean_object* v_r_1730_; 
v_i_boxed_1727_ = lean_unbox_usize(v_i_1725_);
lean_dec(v_i_1725_);
v_stop_boxed_1728_ = lean_unbox_usize(v_stop_1726_);
lean_dec(v_stop_1726_);
v_res_1729_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(v_y_1723_, v_as_1724_, v_i_boxed_1727_, v_stop_boxed_1728_);
lean_dec_ref(v_as_1724_);
lean_dec(v_y_1723_);
v_r_1730_ = lean_box(v_res_1729_);
return v_r_1730_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2_spec__4(lean_object* v_msg_1731_){
_start:
{
lean_object* v___x_1732_; lean_object* v___x_1733_; 
v___x_1732_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default));
v___x_1733_ = lean_panic_fn_borrowed(v___x_1732_, v_msg_1731_);
return v___x_1733_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; 
v___x_1737_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__2));
v___x_1738_ = lean_unsigned_to_nat(13u);
v___x_1739_ = lean_unsigned_to_nat(227u);
v___x_1740_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__1));
v___x_1741_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__0));
v___x_1742_ = l_mkPanicMessageWithDecl(v___x_1741_, v___x_1740_, v___x_1739_, v___x_1738_, v___x_1737_);
return v___x_1742_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(lean_object* v_t_1743_, lean_object* v_k_1744_){
_start:
{
if (lean_obj_tag(v_t_1743_) == 0)
{
lean_object* v_k_1745_; lean_object* v_v_1746_; lean_object* v_l_1747_; lean_object* v_r_1748_; uint8_t v___x_1749_; 
v_k_1745_ = lean_ctor_get(v_t_1743_, 1);
v_v_1746_ = lean_ctor_get(v_t_1743_, 2);
v_l_1747_ = lean_ctor_get(v_t_1743_, 3);
v_r_1748_ = lean_ctor_get(v_t_1743_, 4);
v___x_1749_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1744_, v_k_1745_);
switch(v___x_1749_)
{
case 0:
{
v_t_1743_ = v_l_1747_;
goto _start;
}
case 1:
{
lean_inc(v_v_1746_);
return v_v_1746_;
}
default: 
{
v_t_1743_ = v_r_1748_;
goto _start;
}
}
}
else
{
lean_object* v___x_1752_; lean_object* v___x_1753_; 
v___x_1752_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3);
v___x_1753_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2_spec__4(v___x_1752_);
return v___x_1753_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___boxed(lean_object* v_t_1754_, lean_object* v_k_1755_){
_start:
{
lean_object* v_res_1756_; 
v_res_1756_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_t_1754_, v_k_1755_);
lean_dec(v_k_1755_);
lean_dec(v_t_1754_);
return v_res_1756_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(lean_object* v___x_1757_, lean_object* v_args_1758_, uint8_t v___x_1759_, lean_object* v_derivedValMap_1760_, lean_object* v_x_1761_, lean_object* v_x_1762_){
_start:
{
if (lean_obj_tag(v_x_1762_) == 0)
{
return v_x_1761_;
}
else
{
lean_object* v_head_1763_; lean_object* v_tail_1764_; lean_object* v_cinfo_1792_; lean_object* v_parents_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; uint8_t v___x_1796_; 
v_head_1763_ = lean_ctor_get(v_x_1762_, 0);
lean_inc(v_head_1763_);
v_tail_1764_ = lean_ctor_get(v_x_1762_, 1);
lean_inc(v_tail_1764_);
lean_dec_ref_known(v_x_1762_, 2);
v_cinfo_1792_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_1760_, v_head_1763_);
v_parents_1793_ = lean_ctor_get(v_cinfo_1792_, 0);
lean_inc_ref(v_parents_1793_);
lean_dec_ref(v_cinfo_1792_);
v___x_1794_ = lean_unsigned_to_nat(0u);
v___x_1795_ = lean_array_get_size(v_parents_1793_);
v___x_1796_ = lean_nat_dec_lt(v___x_1794_, v___x_1795_);
if (v___x_1796_ == 0)
{
lean_dec_ref(v_parents_1793_);
goto v___jp_1779_;
}
else
{
size_t v___x_1797_; size_t v___x_1798_; uint8_t v___x_1799_; 
v___x_1797_ = ((size_t)0ULL);
v___x_1798_ = lean_usize_of_nat(v___x_1795_);
v___x_1799_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_1761_, v_parents_1793_, v___x_1797_, v___x_1798_);
lean_dec_ref(v_parents_1793_);
if (v___x_1799_ == 0)
{
goto v___jp_1779_;
}
else
{
lean_object* v___x_1800_; 
v___x_1800_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1757_, v_args_1758_, v___x_1759_, v_head_1763_, v_derivedValMap_1760_, v_x_1761_);
lean_dec(v_head_1763_);
v_x_1761_ = v___x_1800_;
v_x_1762_ = v_tail_1764_;
goto _start;
}
}
v___jp_1765_:
{
lean_object* v_vars_1766_; lean_object* v_borrows_1767_; lean_object* v___x_1769_; uint8_t v_isShared_1770_; uint8_t v_isSharedCheck_1778_; 
v_vars_1766_ = lean_ctor_get(v_x_1761_, 0);
v_borrows_1767_ = lean_ctor_get(v_x_1761_, 1);
v_isSharedCheck_1778_ = !lean_is_exclusive(v_x_1761_);
if (v_isSharedCheck_1778_ == 0)
{
v___x_1769_ = v_x_1761_;
v_isShared_1770_ = v_isSharedCheck_1778_;
goto v_resetjp_1768_;
}
else
{
lean_inc(v_borrows_1767_);
lean_inc(v_vars_1766_);
lean_dec(v_x_1761_);
v___x_1769_ = lean_box(0);
v_isShared_1770_ = v_isSharedCheck_1778_;
goto v_resetjp_1768_;
}
v_resetjp_1768_:
{
lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1774_; 
v___x_1771_ = lean_box(0);
lean_inc(v_head_1763_);
v___x_1772_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_1767_, v_head_1763_, v___x_1771_);
if (v_isShared_1770_ == 0)
{
lean_ctor_set(v___x_1769_, 1, v___x_1772_);
v___x_1774_ = v___x_1769_;
goto v_reusejp_1773_;
}
else
{
lean_object* v_reuseFailAlloc_1777_; 
v_reuseFailAlloc_1777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1777_, 0, v_vars_1766_);
lean_ctor_set(v_reuseFailAlloc_1777_, 1, v___x_1772_);
v___x_1774_ = v_reuseFailAlloc_1777_;
goto v_reusejp_1773_;
}
v_reusejp_1773_:
{
lean_object* v___x_1775_; 
v___x_1775_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1757_, v_args_1758_, v___x_1759_, v_head_1763_, v_derivedValMap_1760_, v___x_1774_);
lean_dec(v_head_1763_);
v_x_1761_ = v___x_1775_;
v_x_1762_ = v_tail_1764_;
goto _start;
}
}
}
v___jp_1779_:
{
lean_object* v_vars_1780_; uint8_t v___x_1781_; 
v_vars_1780_ = lean_ctor_get(v___x_1757_, 0);
v___x_1781_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1780_, v_head_1763_);
if (v___x_1781_ == 0)
{
lean_object* v___x_1782_; lean_object* v___x_1783_; uint8_t v___x_1784_; 
v___x_1782_ = lean_unsigned_to_nat(0u);
v___x_1783_ = lean_array_get_size(v_args_1758_);
v___x_1784_ = lean_nat_dec_lt(v___x_1782_, v___x_1783_);
if (v___x_1784_ == 0)
{
goto v___jp_1765_;
}
else
{
if (v___x_1784_ == 0)
{
goto v___jp_1765_;
}
else
{
size_t v___x_1785_; size_t v___x_1786_; uint8_t v___x_1787_; 
v___x_1785_ = ((size_t)0ULL);
v___x_1786_ = lean_usize_of_nat(v___x_1783_);
v___x_1787_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(v_head_1763_, v_args_1758_, v___x_1785_, v___x_1786_);
if (v___x_1787_ == 0)
{
goto v___jp_1765_;
}
else
{
lean_object* v___x_1788_; 
v___x_1788_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1757_, v_args_1758_, v___x_1759_, v_head_1763_, v_derivedValMap_1760_, v_x_1761_);
lean_dec(v_head_1763_);
v_x_1761_ = v___x_1788_;
v_x_1762_ = v_tail_1764_;
goto _start;
}
}
}
}
else
{
if (v___x_1759_ == 0)
{
lean_object* v___x_1790_; 
v___x_1790_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1757_, v_args_1758_, v___x_1759_, v_head_1763_, v_derivedValMap_1760_, v_x_1761_);
lean_dec(v_head_1763_);
v_x_1761_ = v___x_1790_;
v_x_1762_ = v_tail_1764_;
goto _start;
}
else
{
goto v___jp_1765_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4(lean_object* v___x_1802_, lean_object* v_args_1803_, uint8_t v___x_1804_, lean_object* v_derivedValMap_1805_, lean_object* v_x_1806_, lean_object* v_x_1807_){
_start:
{
if (lean_obj_tag(v_x_1807_) == 0)
{
return v_x_1806_;
}
else
{
lean_object* v_head_1808_; lean_object* v_tail_1809_; lean_object* v_cinfo_1837_; lean_object* v_parents_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; uint8_t v___x_1841_; 
v_head_1808_ = lean_ctor_get(v_x_1807_, 0);
lean_inc(v_head_1808_);
v_tail_1809_ = lean_ctor_get(v_x_1807_, 1);
lean_inc(v_tail_1809_);
lean_dec_ref_known(v_x_1807_, 2);
v_cinfo_1837_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_1805_, v_head_1808_);
v_parents_1838_ = lean_ctor_get(v_cinfo_1837_, 0);
lean_inc_ref(v_parents_1838_);
lean_dec_ref(v_cinfo_1837_);
v___x_1839_ = lean_unsigned_to_nat(0u);
v___x_1840_ = lean_array_get_size(v_parents_1838_);
v___x_1841_ = lean_nat_dec_lt(v___x_1839_, v___x_1840_);
if (v___x_1841_ == 0)
{
lean_dec_ref(v_parents_1838_);
goto v___jp_1824_;
}
else
{
size_t v___x_1842_; size_t v___x_1843_; uint8_t v___x_1844_; 
v___x_1842_ = ((size_t)0ULL);
v___x_1843_ = lean_usize_of_nat(v___x_1840_);
v___x_1844_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_1806_, v_parents_1838_, v___x_1842_, v___x_1843_);
lean_dec_ref(v_parents_1838_);
if (v___x_1844_ == 0)
{
goto v___jp_1824_;
}
else
{
lean_object* v___x_1845_; lean_object* v___x_1846_; 
v___x_1845_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1802_, v_args_1803_, v___x_1804_, v_head_1808_, v_derivedValMap_1805_, v_x_1806_);
lean_dec(v_head_1808_);
v___x_1846_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1802_, v_args_1803_, v___x_1804_, v_derivedValMap_1805_, v___x_1845_, v_tail_1809_);
return v___x_1846_;
}
}
v___jp_1810_:
{
lean_object* v_vars_1811_; lean_object* v_borrows_1812_; lean_object* v___x_1814_; uint8_t v_isShared_1815_; uint8_t v_isSharedCheck_1823_; 
v_vars_1811_ = lean_ctor_get(v_x_1806_, 0);
v_borrows_1812_ = lean_ctor_get(v_x_1806_, 1);
v_isSharedCheck_1823_ = !lean_is_exclusive(v_x_1806_);
if (v_isSharedCheck_1823_ == 0)
{
v___x_1814_ = v_x_1806_;
v_isShared_1815_ = v_isSharedCheck_1823_;
goto v_resetjp_1813_;
}
else
{
lean_inc(v_borrows_1812_);
lean_inc(v_vars_1811_);
lean_dec(v_x_1806_);
v___x_1814_ = lean_box(0);
v_isShared_1815_ = v_isSharedCheck_1823_;
goto v_resetjp_1813_;
}
v_resetjp_1813_:
{
lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1819_; 
v___x_1816_ = lean_box(0);
lean_inc(v_head_1808_);
v___x_1817_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_1812_, v_head_1808_, v___x_1816_);
if (v_isShared_1815_ == 0)
{
lean_ctor_set(v___x_1814_, 1, v___x_1817_);
v___x_1819_ = v___x_1814_;
goto v_reusejp_1818_;
}
else
{
lean_object* v_reuseFailAlloc_1822_; 
v_reuseFailAlloc_1822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1822_, 0, v_vars_1811_);
lean_ctor_set(v_reuseFailAlloc_1822_, 1, v___x_1817_);
v___x_1819_ = v_reuseFailAlloc_1822_;
goto v_reusejp_1818_;
}
v_reusejp_1818_:
{
lean_object* v___x_1820_; lean_object* v___x_1821_; 
v___x_1820_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1802_, v_args_1803_, v___x_1804_, v_head_1808_, v_derivedValMap_1805_, v___x_1819_);
lean_dec(v_head_1808_);
v___x_1821_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1802_, v_args_1803_, v___x_1804_, v_derivedValMap_1805_, v___x_1820_, v_tail_1809_);
return v___x_1821_;
}
}
}
v___jp_1824_:
{
lean_object* v_vars_1825_; uint8_t v___x_1826_; 
v_vars_1825_ = lean_ctor_get(v___x_1802_, 0);
v___x_1826_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1825_, v_head_1808_);
if (v___x_1826_ == 0)
{
lean_object* v___x_1827_; lean_object* v___x_1828_; uint8_t v___x_1829_; 
v___x_1827_ = lean_unsigned_to_nat(0u);
v___x_1828_ = lean_array_get_size(v_args_1803_);
v___x_1829_ = lean_nat_dec_lt(v___x_1827_, v___x_1828_);
if (v___x_1829_ == 0)
{
goto v___jp_1810_;
}
else
{
if (v___x_1829_ == 0)
{
goto v___jp_1810_;
}
else
{
size_t v___x_1830_; size_t v___x_1831_; uint8_t v___x_1832_; 
v___x_1830_ = ((size_t)0ULL);
v___x_1831_ = lean_usize_of_nat(v___x_1828_);
v___x_1832_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(v_head_1808_, v_args_1803_, v___x_1830_, v___x_1831_);
if (v___x_1832_ == 0)
{
goto v___jp_1810_;
}
else
{
lean_object* v___x_1833_; lean_object* v___x_1834_; 
v___x_1833_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1802_, v_args_1803_, v___x_1804_, v_head_1808_, v_derivedValMap_1805_, v_x_1806_);
lean_dec(v_head_1808_);
v___x_1834_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1802_, v_args_1803_, v___x_1804_, v_derivedValMap_1805_, v___x_1833_, v_tail_1809_);
return v___x_1834_;
}
}
}
}
else
{
if (v___x_1804_ == 0)
{
lean_object* v___x_1835_; lean_object* v___x_1836_; 
v___x_1835_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1802_, v_args_1803_, v___x_1804_, v_head_1808_, v_derivedValMap_1805_, v_x_1806_);
lean_dec(v_head_1808_);
v___x_1836_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1802_, v_args_1803_, v___x_1804_, v_derivedValMap_1805_, v___x_1835_, v_tail_1809_);
return v___x_1836_;
}
else
{
goto v___jp_1810_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(lean_object* v___x_1847_, lean_object* v_args_1848_, uint8_t v___x_1849_, lean_object* v_fvarId_1850_, lean_object* v_derivedValMap_1851_, lean_object* v_liveVars_1852_){
_start:
{
lean_object* v___x_1853_; 
v___x_1853_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_derivedValMap_1851_, v_fvarId_1850_);
if (lean_obj_tag(v___x_1853_) == 1)
{
lean_object* v_val_1854_; lean_object* v_children_1855_; lean_object* v___x_1856_; 
v_val_1854_ = lean_ctor_get(v___x_1853_, 0);
lean_inc(v_val_1854_);
lean_dec_ref_known(v___x_1853_, 1);
v_children_1855_ = lean_ctor_get(v_val_1854_, 1);
lean_inc(v_children_1855_);
lean_dec(v_val_1854_);
v___x_1856_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4(v___x_1847_, v_args_1848_, v___x_1849_, v_derivedValMap_1851_, v_liveVars_1852_, v_children_1855_);
return v___x_1856_;
}
else
{
lean_dec(v___x_1853_);
return v_liveVars_1852_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1___boxed(lean_object* v___x_1857_, lean_object* v_args_1858_, lean_object* v___x_1859_, lean_object* v_fvarId_1860_, lean_object* v_derivedValMap_1861_, lean_object* v_liveVars_1862_){
_start:
{
uint8_t v___x_2261__boxed_1863_; lean_object* v_res_1864_; 
v___x_2261__boxed_1863_ = lean_unbox(v___x_1859_);
v_res_1864_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1857_, v_args_1858_, v___x_2261__boxed_1863_, v_fvarId_1860_, v_derivedValMap_1861_, v_liveVars_1862_);
lean_dec(v_derivedValMap_1861_);
lean_dec(v_fvarId_1860_);
lean_dec_ref(v_args_1858_);
lean_dec_ref(v___x_1857_);
return v_res_1864_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7___boxed(lean_object* v___x_1865_, lean_object* v_args_1866_, lean_object* v___x_1867_, lean_object* v_derivedValMap_1868_, lean_object* v_x_1869_, lean_object* v_x_1870_){
_start:
{
uint8_t v___x_2266__boxed_1871_; lean_object* v_res_1872_; 
v___x_2266__boxed_1871_ = lean_unbox(v___x_1867_);
v_res_1872_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1865_, v_args_1866_, v___x_2266__boxed_1871_, v_derivedValMap_1868_, v_x_1869_, v_x_1870_);
lean_dec(v_derivedValMap_1868_);
lean_dec_ref(v_args_1866_);
lean_dec_ref(v___x_1865_);
return v_res_1872_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4___boxed(lean_object* v___x_1873_, lean_object* v_args_1874_, lean_object* v___x_1875_, lean_object* v_derivedValMap_1876_, lean_object* v_x_1877_, lean_object* v_x_1878_){
_start:
{
uint8_t v___x_2298__boxed_1879_; lean_object* v_res_1880_; 
v___x_2298__boxed_1879_ = lean_unbox(v___x_1875_);
v_res_1880_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4(v___x_1873_, v_args_1874_, v___x_2298__boxed_1879_, v_derivedValMap_1876_, v_x_1877_, v_x_1878_);
lean_dec(v_derivedValMap_1876_);
lean_dec_ref(v_args_1874_);
lean_dec_ref(v___x_1873_);
return v_res_1880_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(lean_object* v_args_1881_, lean_object* v_fvarId_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_){
_start:
{
lean_object* v___x_1886_; lean_object* v_vars_1887_; uint8_t v___x_1888_; 
v___x_1886_ = lean_st_ref_get(v_a_1884_);
v_vars_1887_ = lean_ctor_get(v___x_1886_, 0);
lean_inc_ref(v_vars_1887_);
lean_dec(v___x_1886_);
v___x_1888_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1887_, v_fvarId_1882_);
lean_dec_ref(v_vars_1887_);
if (v___x_1888_ == 0)
{
lean_object* v_derivedValMap_1889_; lean_object* v___x_1890_; lean_object* v_vars_1891_; lean_object* v_borrows_1892_; lean_object* v___x_1894_; uint8_t v_isShared_1895_; uint8_t v_isSharedCheck_1906_; 
v_derivedValMap_1889_ = lean_ctor_get(v_a_1883_, 2);
v___x_1890_ = lean_st_ref_take(v_a_1884_);
v_vars_1891_ = lean_ctor_get(v___x_1890_, 0);
v_borrows_1892_ = lean_ctor_get(v___x_1890_, 1);
v_isSharedCheck_1906_ = !lean_is_exclusive(v___x_1890_);
if (v_isSharedCheck_1906_ == 0)
{
v___x_1894_ = v___x_1890_;
v_isShared_1895_ = v_isSharedCheck_1906_;
goto v_resetjp_1893_;
}
else
{
lean_inc(v_borrows_1892_);
lean_inc(v_vars_1891_);
lean_dec(v___x_1890_);
v___x_1894_ = lean_box(0);
v_isShared_1895_ = v_isSharedCheck_1906_;
goto v_resetjp_1893_;
}
v_resetjp_1893_:
{
lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1899_; 
v___x_1896_ = lean_box(0);
lean_inc(v_fvarId_1882_);
v___x_1897_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_vars_1891_, v_fvarId_1882_, v___x_1896_);
if (v_isShared_1895_ == 0)
{
lean_ctor_set(v___x_1894_, 0, v___x_1897_);
v___x_1899_ = v___x_1894_;
goto v_reusejp_1898_;
}
else
{
lean_object* v_reuseFailAlloc_1905_; 
v_reuseFailAlloc_1905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1905_, 0, v___x_1897_);
lean_ctor_set(v_reuseFailAlloc_1905_, 1, v_borrows_1892_);
v___x_1899_ = v_reuseFailAlloc_1905_;
goto v_reusejp_1898_;
}
v_reusejp_1898_:
{
lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; 
v___x_1900_ = lean_st_ref_put(v_a_1884_, v___x_1899_);
v___x_1901_ = lean_st_ref_take(v_a_1884_);
lean_inc(v___x_1901_);
v___x_1902_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1901_, v_args_1881_, v___x_1888_, v_fvarId_1882_, v_derivedValMap_1889_, v___x_1901_);
lean_dec(v_fvarId_1882_);
lean_dec(v___x_1901_);
v___x_1903_ = lean_st_ref_put(v_a_1884_, v___x_1902_);
v___x_1904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1904_, 0, v___x_1896_);
return v___x_1904_;
}
}
}
else
{
lean_object* v___x_1907_; lean_object* v___x_1908_; 
lean_dec(v_fvarId_1882_);
v___x_1907_ = lean_box(0);
v___x_1908_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1908_, 0, v___x_1907_);
return v___x_1908_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg___boxed(lean_object* v_args_1909_, lean_object* v_fvarId_1910_, lean_object* v_a_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_){
_start:
{
lean_object* v_res_1914_; 
v_res_1914_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(v_args_1909_, v_fvarId_1910_, v_a_1911_, v_a_1912_);
lean_dec(v_a_1912_);
lean_dec_ref(v_a_1911_);
lean_dec_ref(v_args_1909_);
return v_res_1914_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2(lean_object* v_args_1915_, lean_object* v_as_1916_, size_t v_i_1917_, size_t v_stop_1918_, lean_object* v_b_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_){
_start:
{
lean_object* v_a_1928_; uint8_t v___x_1932_; 
v___x_1932_ = lean_usize_dec_eq(v_i_1917_, v_stop_1918_);
if (v___x_1932_ == 0)
{
lean_object* v___x_1933_; 
v___x_1933_ = lean_array_uget_borrowed(v_as_1916_, v_i_1917_);
if (lean_obj_tag(v___x_1933_) == 0)
{
lean_object* v___x_1934_; 
v___x_1934_ = lean_box(0);
v_a_1928_ = v___x_1934_;
goto v___jp_1927_;
}
else
{
lean_object* v_fvarId_1935_; lean_object* v___x_1936_; 
v_fvarId_1935_ = lean_ctor_get(v___x_1933_, 0);
lean_inc(v_fvarId_1935_);
v___x_1936_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(v_args_1915_, v_fvarId_1935_, v___y_1920_, v___y_1921_);
if (lean_obj_tag(v___x_1936_) == 0)
{
lean_object* v_a_1937_; 
v_a_1937_ = lean_ctor_get(v___x_1936_, 0);
lean_inc(v_a_1937_);
lean_dec_ref_known(v___x_1936_, 1);
v_a_1928_ = v_a_1937_;
goto v___jp_1927_;
}
else
{
return v___x_1936_;
}
}
}
else
{
lean_object* v___x_1938_; 
v___x_1938_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1938_, 0, v_b_1919_);
return v___x_1938_;
}
v___jp_1927_:
{
size_t v___x_1929_; size_t v___x_1930_; 
v___x_1929_ = ((size_t)1ULL);
v___x_1930_ = lean_usize_add(v_i_1917_, v___x_1929_);
v_i_1917_ = v___x_1930_;
v_b_1919_ = v_a_1928_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2___boxed(lean_object* v_args_1939_, lean_object* v_as_1940_, lean_object* v_i_1941_, lean_object* v_stop_1942_, lean_object* v_b_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_){
_start:
{
size_t v_i_boxed_1951_; size_t v_stop_boxed_1952_; lean_object* v_res_1953_; 
v_i_boxed_1951_ = lean_unbox_usize(v_i_1941_);
lean_dec(v_i_1941_);
v_stop_boxed_1952_ = lean_unbox_usize(v_stop_1942_);
lean_dec(v_stop_1942_);
v_res_1953_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2(v_args_1939_, v_as_1940_, v_i_boxed_1951_, v_stop_boxed_1952_, v_b_1943_, v___y_1944_, v___y_1945_, v___y_1946_, v___y_1947_, v___y_1948_, v___y_1949_);
lean_dec(v___y_1949_);
lean_dec_ref(v___y_1948_);
lean_dec(v___y_1947_);
lean_dec_ref(v___y_1946_);
lean_dec(v___y_1945_);
lean_dec_ref(v___y_1944_);
lean_dec_ref(v_as_1940_);
lean_dec_ref(v_args_1939_);
return v_res_1953_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(lean_object* v_args_1954_, lean_object* v_a_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_){
_start:
{
lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; uint8_t v___x_1965_; 
v___x_1962_ = lean_unsigned_to_nat(0u);
v___x_1963_ = lean_array_get_size(v_args_1954_);
v___x_1964_ = lean_box(0);
v___x_1965_ = lean_nat_dec_lt(v___x_1962_, v___x_1963_);
if (v___x_1965_ == 0)
{
lean_object* v___x_1966_; 
v___x_1966_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1966_, 0, v___x_1964_);
return v___x_1966_;
}
else
{
size_t v___x_1967_; size_t v___x_1968_; lean_object* v___x_1969_; 
v___x_1967_ = ((size_t)0ULL);
v___x_1968_ = lean_usize_of_nat(v___x_1963_);
v___x_1969_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2(v_args_1954_, v_args_1954_, v___x_1967_, v___x_1968_, v___x_1964_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_);
return v___x_1969_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs___boxed(lean_object* v_args_1970_, lean_object* v_a_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_){
_start:
{
lean_object* v_res_1978_; 
v_res_1978_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_1970_, v_a_1971_, v_a_1972_, v_a_1973_, v_a_1974_, v_a_1975_, v_a_1976_);
lean_dec(v_a_1976_);
lean_dec_ref(v_a_1975_);
lean_dec(v_a_1974_);
lean_dec_ref(v_a_1973_);
lean_dec(v_a_1972_);
lean_dec_ref(v_a_1971_);
lean_dec_ref(v_args_1970_);
return v_res_1978_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1(lean_object* v_args_1979_, lean_object* v_fvarId_1980_, lean_object* v_a_1981_, lean_object* v_a_1982_, lean_object* v_a_1983_, lean_object* v_a_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_){
_start:
{
lean_object* v___x_1988_; 
v___x_1988_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(v_args_1979_, v_fvarId_1980_, v_a_1981_, v_a_1982_);
return v___x_1988_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___boxed(lean_object* v_args_1989_, lean_object* v_fvarId_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_, lean_object* v_a_1997_){
_start:
{
lean_object* v_res_1998_; 
v_res_1998_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1(v_args_1989_, v_fvarId_1990_, v_a_1991_, v_a_1992_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_);
lean_dec(v_a_1996_);
lean_dec_ref(v_a_1995_);
lean_dec(v_a_1994_);
lean_dec_ref(v_a_1993_);
lean_dec(v_a_1992_);
lean_dec_ref(v_a_1991_);
lean_dec_ref(v_args_1989_);
return v_res_1998_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1999_; 
v___x_1999_ = l_instMonadEIO___redArg();
return v___x_1999_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1(lean_object* v_msg_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_){
_start:
{
lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v_toApplicative_2014_; lean_object* v___x_2016_; uint8_t v_isShared_2017_; uint8_t v_isSharedCheck_2077_; 
v___x_2012_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0);
v___x_2013_ = l_StateRefT_x27_instMonad___redArg(v___x_2012_);
v_toApplicative_2014_ = lean_ctor_get(v___x_2013_, 0);
v_isSharedCheck_2077_ = !lean_is_exclusive(v___x_2013_);
if (v_isSharedCheck_2077_ == 0)
{
lean_object* v_unused_2078_; 
v_unused_2078_ = lean_ctor_get(v___x_2013_, 1);
lean_dec(v_unused_2078_);
v___x_2016_ = v___x_2013_;
v_isShared_2017_ = v_isSharedCheck_2077_;
goto v_resetjp_2015_;
}
else
{
lean_inc(v_toApplicative_2014_);
lean_dec(v___x_2013_);
v___x_2016_ = lean_box(0);
v_isShared_2017_ = v_isSharedCheck_2077_;
goto v_resetjp_2015_;
}
v_resetjp_2015_:
{
lean_object* v_toFunctor_2018_; lean_object* v_toSeq_2019_; lean_object* v_toSeqLeft_2020_; lean_object* v_toSeqRight_2021_; lean_object* v___x_2023_; uint8_t v_isShared_2024_; uint8_t v_isSharedCheck_2075_; 
v_toFunctor_2018_ = lean_ctor_get(v_toApplicative_2014_, 0);
v_toSeq_2019_ = lean_ctor_get(v_toApplicative_2014_, 2);
v_toSeqLeft_2020_ = lean_ctor_get(v_toApplicative_2014_, 3);
v_toSeqRight_2021_ = lean_ctor_get(v_toApplicative_2014_, 4);
v_isSharedCheck_2075_ = !lean_is_exclusive(v_toApplicative_2014_);
if (v_isSharedCheck_2075_ == 0)
{
lean_object* v_unused_2076_; 
v_unused_2076_ = lean_ctor_get(v_toApplicative_2014_, 1);
lean_dec(v_unused_2076_);
v___x_2023_ = v_toApplicative_2014_;
v_isShared_2024_ = v_isSharedCheck_2075_;
goto v_resetjp_2022_;
}
else
{
lean_inc(v_toSeqRight_2021_);
lean_inc(v_toSeqLeft_2020_);
lean_inc(v_toSeq_2019_);
lean_inc(v_toFunctor_2018_);
lean_dec(v_toApplicative_2014_);
v___x_2023_ = lean_box(0);
v_isShared_2024_ = v_isSharedCheck_2075_;
goto v_resetjp_2022_;
}
v_resetjp_2022_:
{
lean_object* v___f_2025_; lean_object* v___f_2026_; lean_object* v___f_2027_; lean_object* v___f_2028_; lean_object* v___x_2029_; lean_object* v___f_2030_; lean_object* v___f_2031_; lean_object* v___f_2032_; lean_object* v___x_2034_; 
v___f_2025_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__1));
v___f_2026_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__2));
lean_inc_ref(v_toFunctor_2018_);
v___f_2027_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2027_, 0, v_toFunctor_2018_);
v___f_2028_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2028_, 0, v_toFunctor_2018_);
v___x_2029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2029_, 0, v___f_2027_);
lean_ctor_set(v___x_2029_, 1, v___f_2028_);
v___f_2030_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2030_, 0, v_toSeqRight_2021_);
v___f_2031_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2031_, 0, v_toSeqLeft_2020_);
v___f_2032_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2032_, 0, v_toSeq_2019_);
if (v_isShared_2024_ == 0)
{
lean_ctor_set(v___x_2023_, 4, v___f_2030_);
lean_ctor_set(v___x_2023_, 3, v___f_2031_);
lean_ctor_set(v___x_2023_, 2, v___f_2032_);
lean_ctor_set(v___x_2023_, 1, v___f_2025_);
lean_ctor_set(v___x_2023_, 0, v___x_2029_);
v___x_2034_ = v___x_2023_;
goto v_reusejp_2033_;
}
else
{
lean_object* v_reuseFailAlloc_2074_; 
v_reuseFailAlloc_2074_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2074_, 0, v___x_2029_);
lean_ctor_set(v_reuseFailAlloc_2074_, 1, v___f_2025_);
lean_ctor_set(v_reuseFailAlloc_2074_, 2, v___f_2032_);
lean_ctor_set(v_reuseFailAlloc_2074_, 3, v___f_2031_);
lean_ctor_set(v_reuseFailAlloc_2074_, 4, v___f_2030_);
v___x_2034_ = v_reuseFailAlloc_2074_;
goto v_reusejp_2033_;
}
v_reusejp_2033_:
{
lean_object* v___x_2036_; 
if (v_isShared_2017_ == 0)
{
lean_ctor_set(v___x_2016_, 1, v___f_2026_);
lean_ctor_set(v___x_2016_, 0, v___x_2034_);
v___x_2036_ = v___x_2016_;
goto v_reusejp_2035_;
}
else
{
lean_object* v_reuseFailAlloc_2073_; 
v_reuseFailAlloc_2073_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2073_, 0, v___x_2034_);
lean_ctor_set(v_reuseFailAlloc_2073_, 1, v___f_2026_);
v___x_2036_ = v_reuseFailAlloc_2073_;
goto v_reusejp_2035_;
}
v_reusejp_2035_:
{
lean_object* v___x_2037_; lean_object* v_toApplicative_2038_; lean_object* v___x_2040_; uint8_t v_isShared_2041_; uint8_t v_isSharedCheck_2071_; 
v___x_2037_ = l_StateRefT_x27_instMonad___redArg(v___x_2036_);
v_toApplicative_2038_ = lean_ctor_get(v___x_2037_, 0);
v_isSharedCheck_2071_ = !lean_is_exclusive(v___x_2037_);
if (v_isSharedCheck_2071_ == 0)
{
lean_object* v_unused_2072_; 
v_unused_2072_ = lean_ctor_get(v___x_2037_, 1);
lean_dec(v_unused_2072_);
v___x_2040_ = v___x_2037_;
v_isShared_2041_ = v_isSharedCheck_2071_;
goto v_resetjp_2039_;
}
else
{
lean_inc(v_toApplicative_2038_);
lean_dec(v___x_2037_);
v___x_2040_ = lean_box(0);
v_isShared_2041_ = v_isSharedCheck_2071_;
goto v_resetjp_2039_;
}
v_resetjp_2039_:
{
lean_object* v_toFunctor_2042_; lean_object* v_toSeq_2043_; lean_object* v_toSeqLeft_2044_; lean_object* v_toSeqRight_2045_; lean_object* v___x_2047_; uint8_t v_isShared_2048_; uint8_t v_isSharedCheck_2069_; 
v_toFunctor_2042_ = lean_ctor_get(v_toApplicative_2038_, 0);
v_toSeq_2043_ = lean_ctor_get(v_toApplicative_2038_, 2);
v_toSeqLeft_2044_ = lean_ctor_get(v_toApplicative_2038_, 3);
v_toSeqRight_2045_ = lean_ctor_get(v_toApplicative_2038_, 4);
v_isSharedCheck_2069_ = !lean_is_exclusive(v_toApplicative_2038_);
if (v_isSharedCheck_2069_ == 0)
{
lean_object* v_unused_2070_; 
v_unused_2070_ = lean_ctor_get(v_toApplicative_2038_, 1);
lean_dec(v_unused_2070_);
v___x_2047_ = v_toApplicative_2038_;
v_isShared_2048_ = v_isSharedCheck_2069_;
goto v_resetjp_2046_;
}
else
{
lean_inc(v_toSeqRight_2045_);
lean_inc(v_toSeqLeft_2044_);
lean_inc(v_toSeq_2043_);
lean_inc(v_toFunctor_2042_);
lean_dec(v_toApplicative_2038_);
v___x_2047_ = lean_box(0);
v_isShared_2048_ = v_isSharedCheck_2069_;
goto v_resetjp_2046_;
}
v_resetjp_2046_:
{
lean_object* v___f_2049_; lean_object* v___f_2050_; lean_object* v___f_2051_; lean_object* v___f_2052_; lean_object* v___x_2053_; lean_object* v___f_2054_; lean_object* v___f_2055_; lean_object* v___f_2056_; lean_object* v___x_2058_; 
v___f_2049_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__3));
v___f_2050_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__4));
lean_inc_ref(v_toFunctor_2042_);
v___f_2051_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2051_, 0, v_toFunctor_2042_);
v___f_2052_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2052_, 0, v_toFunctor_2042_);
v___x_2053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2053_, 0, v___f_2051_);
lean_ctor_set(v___x_2053_, 1, v___f_2052_);
v___f_2054_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2054_, 0, v_toSeqRight_2045_);
v___f_2055_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2055_, 0, v_toSeqLeft_2044_);
v___f_2056_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2056_, 0, v_toSeq_2043_);
if (v_isShared_2048_ == 0)
{
lean_ctor_set(v___x_2047_, 4, v___f_2054_);
lean_ctor_set(v___x_2047_, 3, v___f_2055_);
lean_ctor_set(v___x_2047_, 2, v___f_2056_);
lean_ctor_set(v___x_2047_, 1, v___f_2049_);
lean_ctor_set(v___x_2047_, 0, v___x_2053_);
v___x_2058_ = v___x_2047_;
goto v_reusejp_2057_;
}
else
{
lean_object* v_reuseFailAlloc_2068_; 
v_reuseFailAlloc_2068_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2068_, 0, v___x_2053_);
lean_ctor_set(v_reuseFailAlloc_2068_, 1, v___f_2049_);
lean_ctor_set(v_reuseFailAlloc_2068_, 2, v___f_2056_);
lean_ctor_set(v_reuseFailAlloc_2068_, 3, v___f_2055_);
lean_ctor_set(v_reuseFailAlloc_2068_, 4, v___f_2054_);
v___x_2058_ = v_reuseFailAlloc_2068_;
goto v_reusejp_2057_;
}
v_reusejp_2057_:
{
lean_object* v___x_2060_; 
if (v_isShared_2041_ == 0)
{
lean_ctor_set(v___x_2040_, 1, v___f_2050_);
lean_ctor_set(v___x_2040_, 0, v___x_2058_);
v___x_2060_ = v___x_2040_;
goto v_reusejp_2059_;
}
else
{
lean_object* v_reuseFailAlloc_2067_; 
v_reuseFailAlloc_2067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2067_, 0, v___x_2058_);
lean_ctor_set(v_reuseFailAlloc_2067_, 1, v___f_2050_);
v___x_2060_ = v_reuseFailAlloc_2067_;
goto v_reusejp_2059_;
}
v_reusejp_2059_:
{
lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___f_2064_; lean_object* v___x_1110__overap_2065_; lean_object* v___x_2066_; 
v___x_2061_ = l_StateRefT_x27_instMonad___redArg(v___x_2060_);
v___x_2062_ = lean_box(0);
v___x_2063_ = l_instInhabitedOfMonad___redArg(v___x_2061_, v___x_2062_);
v___f_2064_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2064_, 0, v___x_2063_);
v___x_1110__overap_2065_ = lean_panic_fn_borrowed(v___f_2064_, v_msg_2004_);
lean_dec_ref(v___f_2064_);
lean_inc(v___y_2010_);
lean_inc_ref(v___y_2009_);
lean_inc(v___y_2008_);
lean_inc_ref(v___y_2007_);
lean_inc(v___y_2006_);
lean_inc_ref(v___y_2005_);
v___x_2066_ = lean_apply_7(v___x_1110__overap_2065_, v___y_2005_, v___y_2006_, v___y_2007_, v___y_2008_, v___y_2009_, v___y_2010_, lean_box(0));
return v___x_2066_;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___boxed(lean_object* v_msg_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_){
_start:
{
lean_object* v_res_2087_; 
v_res_2087_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1(v_msg_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_);
lean_dec(v___y_2085_);
lean_dec_ref(v___y_2084_);
lean_dec(v___y_2083_);
lean_dec_ref(v___y_2082_);
lean_dec(v___y_2081_);
lean_dec_ref(v___y_2080_);
return v_res_2087_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(lean_object* v___x_2088_, uint8_t v___x_2089_, lean_object* v_derivedValMap_2090_, lean_object* v_x_2091_, lean_object* v_x_2092_){
_start:
{
if (lean_obj_tag(v_x_2092_) == 0)
{
return v_x_2091_;
}
else
{
lean_object* v_head_2093_; lean_object* v_tail_2094_; lean_object* v_cinfo_2114_; lean_object* v_parents_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; uint8_t v___x_2118_; 
v_head_2093_ = lean_ctor_get(v_x_2092_, 0);
lean_inc(v_head_2093_);
v_tail_2094_ = lean_ctor_get(v_x_2092_, 1);
lean_inc(v_tail_2094_);
lean_dec_ref_known(v_x_2092_, 2);
v_cinfo_2114_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2090_, v_head_2093_);
v_parents_2115_ = lean_ctor_get(v_cinfo_2114_, 0);
lean_inc_ref(v_parents_2115_);
lean_dec_ref(v_cinfo_2114_);
v___x_2116_ = lean_unsigned_to_nat(0u);
v___x_2117_ = lean_array_get_size(v_parents_2115_);
v___x_2118_ = lean_nat_dec_lt(v___x_2116_, v___x_2117_);
if (v___x_2118_ == 0)
{
lean_dec_ref(v_parents_2115_);
goto v___jp_2109_;
}
else
{
size_t v___x_2119_; size_t v___x_2120_; uint8_t v___x_2121_; 
v___x_2119_ = ((size_t)0ULL);
v___x_2120_ = lean_usize_of_nat(v___x_2117_);
v___x_2121_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2091_, v_parents_2115_, v___x_2119_, v___x_2120_);
lean_dec_ref(v_parents_2115_);
if (v___x_2121_ == 0)
{
goto v___jp_2109_;
}
else
{
lean_object* v___x_2122_; 
v___x_2122_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2088_, v___x_2089_, v_head_2093_, v_derivedValMap_2090_, v_x_2091_);
lean_dec(v_head_2093_);
v_x_2091_ = v___x_2122_;
v_x_2092_ = v_tail_2094_;
goto _start;
}
}
v___jp_2095_:
{
lean_object* v_vars_2096_; lean_object* v_borrows_2097_; lean_object* v___x_2099_; uint8_t v_isShared_2100_; uint8_t v_isSharedCheck_2108_; 
v_vars_2096_ = lean_ctor_get(v_x_2091_, 0);
v_borrows_2097_ = lean_ctor_get(v_x_2091_, 1);
v_isSharedCheck_2108_ = !lean_is_exclusive(v_x_2091_);
if (v_isSharedCheck_2108_ == 0)
{
v___x_2099_ = v_x_2091_;
v_isShared_2100_ = v_isSharedCheck_2108_;
goto v_resetjp_2098_;
}
else
{
lean_inc(v_borrows_2097_);
lean_inc(v_vars_2096_);
lean_dec(v_x_2091_);
v___x_2099_ = lean_box(0);
v_isShared_2100_ = v_isSharedCheck_2108_;
goto v_resetjp_2098_;
}
v_resetjp_2098_:
{
lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2104_; 
v___x_2101_ = lean_box(0);
lean_inc(v_head_2093_);
v___x_2102_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2097_, v_head_2093_, v___x_2101_);
if (v_isShared_2100_ == 0)
{
lean_ctor_set(v___x_2099_, 1, v___x_2102_);
v___x_2104_ = v___x_2099_;
goto v_reusejp_2103_;
}
else
{
lean_object* v_reuseFailAlloc_2107_; 
v_reuseFailAlloc_2107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2107_, 0, v_vars_2096_);
lean_ctor_set(v_reuseFailAlloc_2107_, 1, v___x_2102_);
v___x_2104_ = v_reuseFailAlloc_2107_;
goto v_reusejp_2103_;
}
v_reusejp_2103_:
{
lean_object* v___x_2105_; 
v___x_2105_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2088_, v___x_2089_, v_head_2093_, v_derivedValMap_2090_, v___x_2104_);
lean_dec(v_head_2093_);
v_x_2091_ = v___x_2105_;
v_x_2092_ = v_tail_2094_;
goto _start;
}
}
}
v___jp_2109_:
{
lean_object* v_vars_2110_; uint8_t v___x_2111_; 
v_vars_2110_ = lean_ctor_get(v___x_2088_, 0);
v___x_2111_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2110_, v_head_2093_);
if (v___x_2111_ == 0)
{
goto v___jp_2095_;
}
else
{
if (v___x_2089_ == 0)
{
lean_object* v___x_2112_; 
v___x_2112_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2088_, v___x_2089_, v_head_2093_, v_derivedValMap_2090_, v_x_2091_);
lean_dec(v_head_2093_);
v_x_2091_ = v___x_2112_;
v_x_2092_ = v_tail_2094_;
goto _start;
}
else
{
goto v___jp_2095_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2(lean_object* v___x_2124_, uint8_t v___x_2125_, lean_object* v_derivedValMap_2126_, lean_object* v_x_2127_, lean_object* v_x_2128_){
_start:
{
if (lean_obj_tag(v_x_2128_) == 0)
{
return v_x_2127_;
}
else
{
lean_object* v_head_2129_; lean_object* v_tail_2130_; lean_object* v_cinfo_2150_; lean_object* v_parents_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; uint8_t v___x_2154_; 
v_head_2129_ = lean_ctor_get(v_x_2128_, 0);
lean_inc(v_head_2129_);
v_tail_2130_ = lean_ctor_get(v_x_2128_, 1);
lean_inc(v_tail_2130_);
lean_dec_ref_known(v_x_2128_, 2);
v_cinfo_2150_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2126_, v_head_2129_);
v_parents_2151_ = lean_ctor_get(v_cinfo_2150_, 0);
lean_inc_ref(v_parents_2151_);
lean_dec_ref(v_cinfo_2150_);
v___x_2152_ = lean_unsigned_to_nat(0u);
v___x_2153_ = lean_array_get_size(v_parents_2151_);
v___x_2154_ = lean_nat_dec_lt(v___x_2152_, v___x_2153_);
if (v___x_2154_ == 0)
{
lean_dec_ref(v_parents_2151_);
goto v___jp_2145_;
}
else
{
size_t v___x_2155_; size_t v___x_2156_; uint8_t v___x_2157_; 
v___x_2155_ = ((size_t)0ULL);
v___x_2156_ = lean_usize_of_nat(v___x_2153_);
v___x_2157_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2127_, v_parents_2151_, v___x_2155_, v___x_2156_);
lean_dec_ref(v_parents_2151_);
if (v___x_2157_ == 0)
{
goto v___jp_2145_;
}
else
{
lean_object* v___x_2158_; lean_object* v___x_2159_; 
v___x_2158_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2124_, v___x_2125_, v_head_2129_, v_derivedValMap_2126_, v_x_2127_);
lean_dec(v_head_2129_);
v___x_2159_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2124_, v___x_2125_, v_derivedValMap_2126_, v___x_2158_, v_tail_2130_);
return v___x_2159_;
}
}
v___jp_2131_:
{
lean_object* v_vars_2132_; lean_object* v_borrows_2133_; lean_object* v___x_2135_; uint8_t v_isShared_2136_; uint8_t v_isSharedCheck_2144_; 
v_vars_2132_ = lean_ctor_get(v_x_2127_, 0);
v_borrows_2133_ = lean_ctor_get(v_x_2127_, 1);
v_isSharedCheck_2144_ = !lean_is_exclusive(v_x_2127_);
if (v_isSharedCheck_2144_ == 0)
{
v___x_2135_ = v_x_2127_;
v_isShared_2136_ = v_isSharedCheck_2144_;
goto v_resetjp_2134_;
}
else
{
lean_inc(v_borrows_2133_);
lean_inc(v_vars_2132_);
lean_dec(v_x_2127_);
v___x_2135_ = lean_box(0);
v_isShared_2136_ = v_isSharedCheck_2144_;
goto v_resetjp_2134_;
}
v_resetjp_2134_:
{
lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2140_; 
v___x_2137_ = lean_box(0);
lean_inc(v_head_2129_);
v___x_2138_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2133_, v_head_2129_, v___x_2137_);
if (v_isShared_2136_ == 0)
{
lean_ctor_set(v___x_2135_, 1, v___x_2138_);
v___x_2140_ = v___x_2135_;
goto v_reusejp_2139_;
}
else
{
lean_object* v_reuseFailAlloc_2143_; 
v_reuseFailAlloc_2143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2143_, 0, v_vars_2132_);
lean_ctor_set(v_reuseFailAlloc_2143_, 1, v___x_2138_);
v___x_2140_ = v_reuseFailAlloc_2143_;
goto v_reusejp_2139_;
}
v_reusejp_2139_:
{
lean_object* v___x_2141_; lean_object* v___x_2142_; 
v___x_2141_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2124_, v___x_2125_, v_head_2129_, v_derivedValMap_2126_, v___x_2140_);
lean_dec(v_head_2129_);
v___x_2142_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2124_, v___x_2125_, v_derivedValMap_2126_, v___x_2141_, v_tail_2130_);
return v___x_2142_;
}
}
}
v___jp_2145_:
{
lean_object* v_vars_2146_; uint8_t v___x_2147_; 
v_vars_2146_ = lean_ctor_get(v___x_2124_, 0);
v___x_2147_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2146_, v_head_2129_);
if (v___x_2147_ == 0)
{
goto v___jp_2131_;
}
else
{
if (v___x_2125_ == 0)
{
lean_object* v___x_2148_; lean_object* v___x_2149_; 
v___x_2148_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2124_, v___x_2125_, v_head_2129_, v_derivedValMap_2126_, v_x_2127_);
lean_dec(v_head_2129_);
v___x_2149_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2124_, v___x_2125_, v_derivedValMap_2126_, v___x_2148_, v_tail_2130_);
return v___x_2149_;
}
else
{
goto v___jp_2131_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(lean_object* v___x_2160_, uint8_t v___x_2161_, lean_object* v_fvarId_2162_, lean_object* v_derivedValMap_2163_, lean_object* v_liveVars_2164_){
_start:
{
lean_object* v___x_2165_; 
v___x_2165_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_derivedValMap_2163_, v_fvarId_2162_);
if (lean_obj_tag(v___x_2165_) == 1)
{
lean_object* v_val_2166_; lean_object* v_children_2167_; lean_object* v___x_2168_; 
v_val_2166_ = lean_ctor_get(v___x_2165_, 0);
lean_inc(v_val_2166_);
lean_dec_ref_known(v___x_2165_, 1);
v_children_2167_ = lean_ctor_get(v_val_2166_, 1);
lean_inc(v_children_2167_);
lean_dec(v_val_2166_);
v___x_2168_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2(v___x_2160_, v___x_2161_, v_derivedValMap_2163_, v_liveVars_2164_, v_children_2167_);
return v___x_2168_;
}
else
{
lean_dec(v___x_2165_);
return v_liveVars_2164_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0___boxed(lean_object* v___x_2169_, lean_object* v___x_2170_, lean_object* v_fvarId_2171_, lean_object* v_derivedValMap_2172_, lean_object* v_liveVars_2173_){
_start:
{
uint8_t v___x_1721__boxed_2174_; lean_object* v_res_2175_; 
v___x_1721__boxed_2174_ = lean_unbox(v___x_2170_);
v_res_2175_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2169_, v___x_1721__boxed_2174_, v_fvarId_2171_, v_derivedValMap_2172_, v_liveVars_2173_);
lean_dec(v_derivedValMap_2172_);
lean_dec(v_fvarId_2171_);
lean_dec_ref(v___x_2169_);
return v_res_2175_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v___x_2176_, lean_object* v___x_2177_, lean_object* v_derivedValMap_2178_, lean_object* v_x_2179_, lean_object* v_x_2180_){
_start:
{
uint8_t v___x_1726__boxed_2181_; lean_object* v_res_2182_; 
v___x_1726__boxed_2181_ = lean_unbox(v___x_2177_);
v_res_2182_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2176_, v___x_1726__boxed_2181_, v_derivedValMap_2178_, v_x_2179_, v_x_2180_);
lean_dec(v_derivedValMap_2178_);
lean_dec_ref(v___x_2176_);
return v_res_2182_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2___boxed(lean_object* v___x_2183_, lean_object* v___x_2184_, lean_object* v_derivedValMap_2185_, lean_object* v_x_2186_, lean_object* v_x_2187_){
_start:
{
uint8_t v___x_1750__boxed_2188_; lean_object* v_res_2189_; 
v___x_1750__boxed_2188_ = lean_unbox(v___x_2184_);
v_res_2189_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2(v___x_2183_, v___x_1750__boxed_2188_, v_derivedValMap_2185_, v_x_2186_, v_x_2187_);
lean_dec(v_derivedValMap_2185_);
lean_dec_ref(v___x_2183_);
return v_res_2189_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(lean_object* v_fvarId_2190_, lean_object* v_a_2191_, lean_object* v_a_2192_){
_start:
{
lean_object* v___x_2194_; lean_object* v_vars_2195_; uint8_t v___x_2196_; 
v___x_2194_ = lean_st_ref_get(v_a_2192_);
v_vars_2195_ = lean_ctor_get(v___x_2194_, 0);
lean_inc_ref(v_vars_2195_);
lean_dec(v___x_2194_);
v___x_2196_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2195_, v_fvarId_2190_);
lean_dec_ref(v_vars_2195_);
if (v___x_2196_ == 0)
{
lean_object* v_derivedValMap_2197_; lean_object* v___x_2198_; lean_object* v_vars_2199_; lean_object* v_borrows_2200_; lean_object* v___x_2202_; uint8_t v_isShared_2203_; uint8_t v_isSharedCheck_2214_; 
v_derivedValMap_2197_ = lean_ctor_get(v_a_2191_, 2);
v___x_2198_ = lean_st_ref_take(v_a_2192_);
v_vars_2199_ = lean_ctor_get(v___x_2198_, 0);
v_borrows_2200_ = lean_ctor_get(v___x_2198_, 1);
v_isSharedCheck_2214_ = !lean_is_exclusive(v___x_2198_);
if (v_isSharedCheck_2214_ == 0)
{
v___x_2202_ = v___x_2198_;
v_isShared_2203_ = v_isSharedCheck_2214_;
goto v_resetjp_2201_;
}
else
{
lean_inc(v_borrows_2200_);
lean_inc(v_vars_2199_);
lean_dec(v___x_2198_);
v___x_2202_ = lean_box(0);
v_isShared_2203_ = v_isSharedCheck_2214_;
goto v_resetjp_2201_;
}
v_resetjp_2201_:
{
lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2207_; 
v___x_2204_ = lean_box(0);
lean_inc(v_fvarId_2190_);
v___x_2205_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_vars_2199_, v_fvarId_2190_, v___x_2204_);
if (v_isShared_2203_ == 0)
{
lean_ctor_set(v___x_2202_, 0, v___x_2205_);
v___x_2207_ = v___x_2202_;
goto v_reusejp_2206_;
}
else
{
lean_object* v_reuseFailAlloc_2213_; 
v_reuseFailAlloc_2213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2213_, 0, v___x_2205_);
lean_ctor_set(v_reuseFailAlloc_2213_, 1, v_borrows_2200_);
v___x_2207_ = v_reuseFailAlloc_2213_;
goto v_reusejp_2206_;
}
v_reusejp_2206_:
{
lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; 
v___x_2208_ = lean_st_ref_put(v_a_2192_, v___x_2207_);
v___x_2209_ = lean_st_ref_take(v_a_2192_);
lean_inc(v___x_2209_);
v___x_2210_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2209_, v___x_2196_, v_fvarId_2190_, v_derivedValMap_2197_, v___x_2209_);
lean_dec(v_fvarId_2190_);
lean_dec(v___x_2209_);
v___x_2211_ = lean_st_ref_put(v_a_2192_, v___x_2210_);
v___x_2212_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2212_, 0, v___x_2204_);
return v___x_2212_;
}
}
}
else
{
lean_object* v___x_2215_; lean_object* v___x_2216_; 
lean_dec(v_fvarId_2190_);
v___x_2215_ = lean_box(0);
v___x_2216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2216_, 0, v___x_2215_);
return v___x_2216_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg___boxed(lean_object* v_fvarId_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_){
_start:
{
lean_object* v_res_2221_; 
v_res_2221_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2217_, v_a_2218_, v_a_2219_);
lean_dec(v_a_2219_);
lean_dec_ref(v_a_2218_);
return v_res_2221_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1(void){
_start:
{
lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; 
v___x_2223_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_2224_ = lean_unsigned_to_nat(20u);
v___x_2225_ = lean_unsigned_to_nat(343u);
v___x_2226_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__0));
v___x_2227_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_2228_ = l_mkPanicMessageWithDecl(v___x_2227_, v___x_2226_, v___x_2225_, v___x_2224_, v___x_2223_);
return v___x_2228_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue(lean_object* v_value_2229_, lean_object* v_a_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_, lean_object* v_a_2233_, lean_object* v_a_2234_, lean_object* v_a_2235_){
_start:
{
switch(lean_obj_tag(v_value_2229_))
{
case 4:
{
lean_object* v_fvarId_2237_; lean_object* v_args_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; 
v_fvarId_2237_ = lean_ctor_get(v_value_2229_, 0);
lean_inc(v_fvarId_2237_);
v_args_2238_ = lean_ctor_get(v_value_2229_, 1);
lean_inc_ref(v_args_2238_);
lean_dec_ref_known(v_value_2229_, 2);
v___x_2239_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2237_, v_a_2230_, v_a_2231_);
lean_dec_ref(v___x_2239_);
v___x_2240_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2238_, v_a_2230_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_, v_a_2235_);
lean_dec_ref(v_args_2238_);
return v___x_2240_;
}
case 5:
{
lean_object* v_args_2241_; lean_object* v___x_2242_; 
v_args_2241_ = lean_ctor_get(v_value_2229_, 1);
lean_inc_ref(v_args_2241_);
lean_dec_ref_known(v_value_2229_, 2);
v___x_2242_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2241_, v_a_2230_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_, v_a_2235_);
lean_dec_ref(v_args_2241_);
return v___x_2242_;
}
case 6:
{
lean_object* v_var_2243_; lean_object* v___x_2244_; 
v_var_2243_ = lean_ctor_get(v_value_2229_, 1);
lean_inc(v_var_2243_);
lean_dec_ref_known(v_value_2229_, 2);
v___x_2244_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2243_, v_a_2230_, v_a_2231_);
return v___x_2244_;
}
case 7:
{
lean_object* v_var_2245_; lean_object* v___x_2246_; 
v_var_2245_ = lean_ctor_get(v_value_2229_, 1);
lean_inc(v_var_2245_);
lean_dec_ref_known(v_value_2229_, 2);
v___x_2246_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2245_, v_a_2230_, v_a_2231_);
return v___x_2246_;
}
case 8:
{
lean_object* v_var_2247_; lean_object* v___x_2248_; 
v_var_2247_ = lean_ctor_get(v_value_2229_, 2);
lean_inc(v_var_2247_);
lean_dec_ref_known(v_value_2229_, 3);
v___x_2248_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2247_, v_a_2230_, v_a_2231_);
return v___x_2248_;
}
case 9:
{
lean_object* v_args_2249_; lean_object* v___x_2250_; 
v_args_2249_ = lean_ctor_get(v_value_2229_, 1);
lean_inc_ref(v_args_2249_);
lean_dec_ref_known(v_value_2229_, 2);
v___x_2250_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2249_, v_a_2230_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_, v_a_2235_);
lean_dec_ref(v_args_2249_);
return v___x_2250_;
}
case 10:
{
lean_object* v_args_2251_; lean_object* v___x_2252_; 
v_args_2251_ = lean_ctor_get(v_value_2229_, 1);
lean_inc_ref(v_args_2251_);
lean_dec_ref_known(v_value_2229_, 2);
v___x_2252_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2251_, v_a_2230_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_, v_a_2235_);
lean_dec_ref(v_args_2251_);
return v___x_2252_;
}
case 11:
{
lean_object* v_var_2253_; lean_object* v___x_2254_; 
v_var_2253_ = lean_ctor_get(v_value_2229_, 1);
lean_inc(v_var_2253_);
lean_dec_ref_known(v_value_2229_, 2);
v___x_2254_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2253_, v_a_2230_, v_a_2231_);
return v___x_2254_;
}
case 12:
{
lean_object* v_var_2255_; lean_object* v_args_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; 
v_var_2255_ = lean_ctor_get(v_value_2229_, 0);
lean_inc(v_var_2255_);
v_args_2256_ = lean_ctor_get(v_value_2229_, 2);
lean_inc_ref(v_args_2256_);
lean_dec_ref_known(v_value_2229_, 3);
v___x_2257_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2255_, v_a_2230_, v_a_2231_);
lean_dec_ref(v___x_2257_);
v___x_2258_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2256_, v_a_2230_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_, v_a_2235_);
lean_dec_ref(v_args_2256_);
return v___x_2258_;
}
case 13:
{
lean_object* v_fvarId_2259_; lean_object* v___x_2260_; 
v_fvarId_2259_ = lean_ctor_get(v_value_2229_, 1);
lean_inc(v_fvarId_2259_);
lean_dec_ref_known(v_value_2229_, 2);
v___x_2260_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2259_, v_a_2230_, v_a_2231_);
return v___x_2260_;
}
case 14:
{
lean_object* v_fvarId_2261_; lean_object* v___x_2262_; 
v_fvarId_2261_ = lean_ctor_get(v_value_2229_, 0);
lean_inc(v_fvarId_2261_);
lean_dec_ref_known(v_value_2229_, 1);
v___x_2262_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2261_, v_a_2230_, v_a_2231_);
return v___x_2262_;
}
case 15:
{
lean_object* v___x_2263_; lean_object* v___x_2264_; 
lean_dec_ref_known(v_value_2229_, 1);
v___x_2263_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1);
v___x_2264_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1(v___x_2263_, v_a_2230_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_, v_a_2235_);
return v___x_2264_;
}
default: 
{
lean_object* v___x_2265_; lean_object* v___x_2266_; 
lean_dec(v_value_2229_);
v___x_2265_ = lean_box(0);
v___x_2266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2266_, 0, v___x_2265_);
return v___x_2266_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___boxed(lean_object* v_value_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_){
_start:
{
lean_object* v_res_2275_; 
v_res_2275_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue(v_value_2267_, v_a_2268_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_, v_a_2273_);
lean_dec(v_a_2273_);
lean_dec_ref(v_a_2272_);
lean_dec(v_a_2271_);
lean_dec_ref(v_a_2270_);
lean_dec(v_a_2269_);
lean_dec_ref(v_a_2268_);
return v_res_2275_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0(lean_object* v_fvarId_2276_, lean_object* v_a_2277_, lean_object* v_a_2278_, lean_object* v_a_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_){
_start:
{
lean_object* v___x_2284_; 
v___x_2284_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2276_, v_a_2277_, v_a_2278_);
return v___x_2284_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___boxed(lean_object* v_fvarId_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_){
_start:
{
lean_object* v_res_2293_; 
v_res_2293_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0(v_fvarId_2285_, v_a_2286_, v_a_2287_, v_a_2288_, v_a_2289_, v_a_2290_, v_a_2291_);
lean_dec(v_a_2291_);
lean_dec_ref(v_a_2290_);
lean_dec(v_a_2289_);
lean_dec_ref(v_a_2288_);
lean_dec(v_a_2287_);
lean_dec_ref(v_a_2286_);
return v_res_2293_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg(lean_object* v_fvarId_2294_, lean_object* v_a_2295_){
_start:
{
lean_object* v___x_2297_; lean_object* v_vars_2298_; lean_object* v_borrows_2299_; lean_object* v___x_2301_; uint8_t v_isShared_2302_; uint8_t v_isSharedCheck_2313_; 
v___x_2297_ = lean_st_ref_take(v_a_2295_);
v_vars_2298_ = lean_ctor_get(v___x_2297_, 0);
v_borrows_2299_ = lean_ctor_get(v___x_2297_, 1);
v_isSharedCheck_2313_ = !lean_is_exclusive(v___x_2297_);
if (v_isSharedCheck_2313_ == 0)
{
v___x_2301_ = v___x_2297_;
v_isShared_2302_ = v_isSharedCheck_2313_;
goto v_resetjp_2300_;
}
else
{
lean_inc(v_borrows_2299_);
lean_inc(v_vars_2298_);
lean_dec(v___x_2297_);
v___x_2301_ = lean_box(0);
v_isShared_2302_ = v_isSharedCheck_2313_;
goto v_resetjp_2300_;
}
v_resetjp_2300_:
{
lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v_vars_2306_; lean_object* v_borrows_2307_; lean_object* v___x_2309_; 
v___x_2303_ = lean_box(0);
v___x_2304_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_2305_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
lean_inc(v_fvarId_2294_);
v_vars_2306_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2304_, v___x_2305_, v_vars_2298_, v_fvarId_2294_);
v_borrows_2307_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2304_, v___x_2305_, v_borrows_2299_, v_fvarId_2294_);
if (v_isShared_2302_ == 0)
{
lean_ctor_set(v___x_2301_, 1, v_borrows_2307_);
lean_ctor_set(v___x_2301_, 0, v_vars_2306_);
v___x_2309_ = v___x_2301_;
goto v_reusejp_2308_;
}
else
{
lean_object* v_reuseFailAlloc_2312_; 
v_reuseFailAlloc_2312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2312_, 0, v_vars_2306_);
lean_ctor_set(v_reuseFailAlloc_2312_, 1, v_borrows_2307_);
v___x_2309_ = v_reuseFailAlloc_2312_;
goto v_reusejp_2308_;
}
v_reusejp_2308_:
{
lean_object* v___x_2310_; lean_object* v___x_2311_; 
v___x_2310_ = lean_st_ref_put(v_a_2295_, v___x_2309_);
v___x_2311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2311_, 0, v___x_2303_);
return v___x_2311_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg___boxed(lean_object* v_fvarId_2314_, lean_object* v_a_2315_, lean_object* v_a_2316_){
_start:
{
lean_object* v_res_2317_; 
v_res_2317_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg(v_fvarId_2314_, v_a_2315_);
lean_dec(v_a_2315_);
return v_res_2317_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar(lean_object* v_fvarId_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_, lean_object* v_a_2321_, lean_object* v_a_2322_, lean_object* v_a_2323_, lean_object* v_a_2324_){
_start:
{
lean_object* v___x_2326_; lean_object* v_vars_2327_; lean_object* v_borrows_2328_; lean_object* v___x_2330_; uint8_t v_isShared_2331_; uint8_t v_isSharedCheck_2342_; 
v___x_2326_ = lean_st_ref_take(v_a_2320_);
v_vars_2327_ = lean_ctor_get(v___x_2326_, 0);
v_borrows_2328_ = lean_ctor_get(v___x_2326_, 1);
v_isSharedCheck_2342_ = !lean_is_exclusive(v___x_2326_);
if (v_isSharedCheck_2342_ == 0)
{
v___x_2330_ = v___x_2326_;
v_isShared_2331_ = v_isSharedCheck_2342_;
goto v_resetjp_2329_;
}
else
{
lean_inc(v_borrows_2328_);
lean_inc(v_vars_2327_);
lean_dec(v___x_2326_);
v___x_2330_ = lean_box(0);
v_isShared_2331_ = v_isSharedCheck_2342_;
goto v_resetjp_2329_;
}
v_resetjp_2329_:
{
lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v_vars_2335_; lean_object* v_borrows_2336_; lean_object* v___x_2338_; 
v___x_2332_ = lean_box(0);
v___x_2333_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_2334_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
lean_inc(v_fvarId_2318_);
v_vars_2335_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2333_, v___x_2334_, v_vars_2327_, v_fvarId_2318_);
v_borrows_2336_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2333_, v___x_2334_, v_borrows_2328_, v_fvarId_2318_);
if (v_isShared_2331_ == 0)
{
lean_ctor_set(v___x_2330_, 1, v_borrows_2336_);
lean_ctor_set(v___x_2330_, 0, v_vars_2335_);
v___x_2338_ = v___x_2330_;
goto v_reusejp_2337_;
}
else
{
lean_object* v_reuseFailAlloc_2341_; 
v_reuseFailAlloc_2341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2341_, 0, v_vars_2335_);
lean_ctor_set(v_reuseFailAlloc_2341_, 1, v_borrows_2336_);
v___x_2338_ = v_reuseFailAlloc_2341_;
goto v_reusejp_2337_;
}
v_reusejp_2337_:
{
lean_object* v___x_2339_; lean_object* v___x_2340_; 
v___x_2339_ = lean_st_ref_put(v_a_2320_, v___x_2338_);
v___x_2340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2340_, 0, v___x_2332_);
return v___x_2340_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___boxed(lean_object* v_fvarId_2343_, lean_object* v_a_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_){
_start:
{
lean_object* v_res_2351_; 
v_res_2351_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar(v_fvarId_2343_, v_a_2344_, v_a_2345_, v_a_2346_, v_a_2347_, v_a_2348_, v_a_2349_);
lean_dec(v_a_2349_);
lean_dec_ref(v_a_2348_);
lean_dec(v_a_2347_);
lean_dec_ref(v_a_2346_);
lean_dec(v_a_2345_);
lean_dec_ref(v_a_2344_);
return v_res_2351_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(lean_object* v_liveVars_2352_, lean_object* v_derivedValMap_2353_, lean_object* v_x_2354_, lean_object* v_x_2355_){
_start:
{
if (lean_obj_tag(v_x_2355_) == 0)
{
return v_x_2354_;
}
else
{
lean_object* v_head_2356_; lean_object* v_tail_2357_; lean_object* v_cinfo_2376_; lean_object* v_parents_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; uint8_t v___x_2380_; 
v_head_2356_ = lean_ctor_get(v_x_2355_, 0);
lean_inc(v_head_2356_);
v_tail_2357_ = lean_ctor_get(v_x_2355_, 1);
lean_inc(v_tail_2357_);
lean_dec_ref_known(v_x_2355_, 2);
v_cinfo_2376_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2353_, v_head_2356_);
v_parents_2377_ = lean_ctor_get(v_cinfo_2376_, 0);
lean_inc_ref(v_parents_2377_);
lean_dec_ref(v_cinfo_2376_);
v___x_2378_ = lean_unsigned_to_nat(0u);
v___x_2379_ = lean_array_get_size(v_parents_2377_);
v___x_2380_ = lean_nat_dec_lt(v___x_2378_, v___x_2379_);
if (v___x_2380_ == 0)
{
lean_dec_ref(v_parents_2377_);
goto v___jp_2358_;
}
else
{
size_t v___x_2381_; size_t v___x_2382_; uint8_t v___x_2383_; 
v___x_2381_ = ((size_t)0ULL);
v___x_2382_ = lean_usize_of_nat(v___x_2379_);
v___x_2383_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2354_, v_parents_2377_, v___x_2381_, v___x_2382_);
lean_dec_ref(v_parents_2377_);
if (v___x_2383_ == 0)
{
goto v___jp_2358_;
}
else
{
lean_object* v___x_2384_; 
v___x_2384_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2352_, v_head_2356_, v_derivedValMap_2353_, v_x_2354_);
lean_dec(v_head_2356_);
v_x_2354_ = v___x_2384_;
v_x_2355_ = v_tail_2357_;
goto _start;
}
}
v___jp_2358_:
{
lean_object* v_vars_2359_; uint8_t v___x_2360_; 
v_vars_2359_ = lean_ctor_get(v_liveVars_2352_, 0);
v___x_2360_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2359_, v_head_2356_);
if (v___x_2360_ == 0)
{
lean_object* v_vars_2361_; lean_object* v_borrows_2362_; lean_object* v___x_2364_; uint8_t v_isShared_2365_; uint8_t v_isSharedCheck_2373_; 
v_vars_2361_ = lean_ctor_get(v_x_2354_, 0);
v_borrows_2362_ = lean_ctor_get(v_x_2354_, 1);
v_isSharedCheck_2373_ = !lean_is_exclusive(v_x_2354_);
if (v_isSharedCheck_2373_ == 0)
{
v___x_2364_ = v_x_2354_;
v_isShared_2365_ = v_isSharedCheck_2373_;
goto v_resetjp_2363_;
}
else
{
lean_inc(v_borrows_2362_);
lean_inc(v_vars_2361_);
lean_dec(v_x_2354_);
v___x_2364_ = lean_box(0);
v_isShared_2365_ = v_isSharedCheck_2373_;
goto v_resetjp_2363_;
}
v_resetjp_2363_:
{
lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2369_; 
v___x_2366_ = lean_box(0);
lean_inc(v_head_2356_);
v___x_2367_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2362_, v_head_2356_, v___x_2366_);
if (v_isShared_2365_ == 0)
{
lean_ctor_set(v___x_2364_, 1, v___x_2367_);
v___x_2369_ = v___x_2364_;
goto v_reusejp_2368_;
}
else
{
lean_object* v_reuseFailAlloc_2372_; 
v_reuseFailAlloc_2372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2372_, 0, v_vars_2361_);
lean_ctor_set(v_reuseFailAlloc_2372_, 1, v___x_2367_);
v___x_2369_ = v_reuseFailAlloc_2372_;
goto v_reusejp_2368_;
}
v_reusejp_2368_:
{
lean_object* v___x_2370_; 
v___x_2370_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2352_, v_head_2356_, v_derivedValMap_2353_, v___x_2369_);
lean_dec(v_head_2356_);
v_x_2354_ = v___x_2370_;
v_x_2355_ = v_tail_2357_;
goto _start;
}
}
}
else
{
lean_object* v___x_2374_; 
v___x_2374_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2352_, v_head_2356_, v_derivedValMap_2353_, v_x_2354_);
lean_dec(v_head_2356_);
v_x_2354_ = v___x_2374_;
v_x_2355_ = v_tail_2357_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0(lean_object* v_liveVars_2386_, lean_object* v_derivedValMap_2387_, lean_object* v_x_2388_, lean_object* v_x_2389_){
_start:
{
if (lean_obj_tag(v_x_2389_) == 0)
{
return v_x_2388_;
}
else
{
lean_object* v_head_2390_; lean_object* v_tail_2391_; lean_object* v_cinfo_2410_; lean_object* v_parents_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; uint8_t v___x_2414_; 
v_head_2390_ = lean_ctor_get(v_x_2389_, 0);
lean_inc(v_head_2390_);
v_tail_2391_ = lean_ctor_get(v_x_2389_, 1);
lean_inc(v_tail_2391_);
lean_dec_ref_known(v_x_2389_, 2);
v_cinfo_2410_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2387_, v_head_2390_);
v_parents_2411_ = lean_ctor_get(v_cinfo_2410_, 0);
lean_inc_ref(v_parents_2411_);
lean_dec_ref(v_cinfo_2410_);
v___x_2412_ = lean_unsigned_to_nat(0u);
v___x_2413_ = lean_array_get_size(v_parents_2411_);
v___x_2414_ = lean_nat_dec_lt(v___x_2412_, v___x_2413_);
if (v___x_2414_ == 0)
{
lean_dec_ref(v_parents_2411_);
goto v___jp_2392_;
}
else
{
size_t v___x_2415_; size_t v___x_2416_; uint8_t v___x_2417_; 
v___x_2415_ = ((size_t)0ULL);
v___x_2416_ = lean_usize_of_nat(v___x_2413_);
v___x_2417_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2388_, v_parents_2411_, v___x_2415_, v___x_2416_);
lean_dec_ref(v_parents_2411_);
if (v___x_2417_ == 0)
{
goto v___jp_2392_;
}
else
{
lean_object* v___x_2418_; lean_object* v___x_2419_; 
v___x_2418_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2386_, v_head_2390_, v_derivedValMap_2387_, v_x_2388_);
lean_dec(v_head_2390_);
v___x_2419_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2386_, v_derivedValMap_2387_, v___x_2418_, v_tail_2391_);
return v___x_2419_;
}
}
v___jp_2392_:
{
lean_object* v_vars_2393_; uint8_t v___x_2394_; 
v_vars_2393_ = lean_ctor_get(v_liveVars_2386_, 0);
v___x_2394_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2393_, v_head_2390_);
if (v___x_2394_ == 0)
{
lean_object* v_vars_2395_; lean_object* v_borrows_2396_; lean_object* v___x_2398_; uint8_t v_isShared_2399_; uint8_t v_isSharedCheck_2407_; 
v_vars_2395_ = lean_ctor_get(v_x_2388_, 0);
v_borrows_2396_ = lean_ctor_get(v_x_2388_, 1);
v_isSharedCheck_2407_ = !lean_is_exclusive(v_x_2388_);
if (v_isSharedCheck_2407_ == 0)
{
v___x_2398_ = v_x_2388_;
v_isShared_2399_ = v_isSharedCheck_2407_;
goto v_resetjp_2397_;
}
else
{
lean_inc(v_borrows_2396_);
lean_inc(v_vars_2395_);
lean_dec(v_x_2388_);
v___x_2398_ = lean_box(0);
v_isShared_2399_ = v_isSharedCheck_2407_;
goto v_resetjp_2397_;
}
v_resetjp_2397_:
{
lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2403_; 
v___x_2400_ = lean_box(0);
lean_inc(v_head_2390_);
v___x_2401_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2396_, v_head_2390_, v___x_2400_);
if (v_isShared_2399_ == 0)
{
lean_ctor_set(v___x_2398_, 1, v___x_2401_);
v___x_2403_ = v___x_2398_;
goto v_reusejp_2402_;
}
else
{
lean_object* v_reuseFailAlloc_2406_; 
v_reuseFailAlloc_2406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2406_, 0, v_vars_2395_);
lean_ctor_set(v_reuseFailAlloc_2406_, 1, v___x_2401_);
v___x_2403_ = v_reuseFailAlloc_2406_;
goto v_reusejp_2402_;
}
v_reusejp_2402_:
{
lean_object* v___x_2404_; lean_object* v___x_2405_; 
v___x_2404_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2386_, v_head_2390_, v_derivedValMap_2387_, v___x_2403_);
lean_dec(v_head_2390_);
v___x_2405_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2386_, v_derivedValMap_2387_, v___x_2404_, v_tail_2391_);
return v___x_2405_;
}
}
}
else
{
lean_object* v___x_2408_; lean_object* v___x_2409_; 
v___x_2408_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2386_, v_head_2390_, v_derivedValMap_2387_, v_x_2388_);
lean_dec(v_head_2390_);
v___x_2409_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2386_, v_derivedValMap_2387_, v___x_2408_, v_tail_2391_);
return v___x_2409_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(lean_object* v_liveVars_2420_, lean_object* v_fvarId_2421_, lean_object* v_derivedValMap_2422_, lean_object* v_liveVars_2423_){
_start:
{
lean_object* v___x_2424_; 
v___x_2424_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_derivedValMap_2422_, v_fvarId_2421_);
if (lean_obj_tag(v___x_2424_) == 1)
{
lean_object* v_val_2425_; lean_object* v_children_2426_; lean_object* v___x_2427_; 
v_val_2425_ = lean_ctor_get(v___x_2424_, 0);
lean_inc(v_val_2425_);
lean_dec_ref_known(v___x_2424_, 1);
v_children_2426_ = lean_ctor_get(v_val_2425_, 1);
lean_inc(v_children_2426_);
lean_dec(v_val_2425_);
v___x_2427_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0(v_liveVars_2420_, v_derivedValMap_2422_, v_liveVars_2423_, v_children_2426_);
return v___x_2427_;
}
else
{
lean_dec(v___x_2424_);
return v_liveVars_2423_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0___boxed(lean_object* v_liveVars_2428_, lean_object* v_fvarId_2429_, lean_object* v_derivedValMap_2430_, lean_object* v_liveVars_2431_){
_start:
{
lean_object* v_res_2432_; 
v_res_2432_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2428_, v_fvarId_2429_, v_derivedValMap_2430_, v_liveVars_2431_);
lean_dec(v_derivedValMap_2430_);
lean_dec(v_fvarId_2429_);
lean_dec_ref(v_liveVars_2428_);
return v_res_2432_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1___boxed(lean_object* v_liveVars_2433_, lean_object* v_derivedValMap_2434_, lean_object* v_x_2435_, lean_object* v_x_2436_){
_start:
{
lean_object* v_res_2437_; 
v_res_2437_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2433_, v_derivedValMap_2434_, v_x_2435_, v_x_2436_);
lean_dec(v_derivedValMap_2434_);
lean_dec_ref(v_liveVars_2433_);
return v_res_2437_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0___boxed(lean_object* v_liveVars_2438_, lean_object* v_derivedValMap_2439_, lean_object* v_x_2440_, lean_object* v_x_2441_){
_start:
{
lean_object* v_res_2442_; 
v_res_2442_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0(v_liveVars_2438_, v_derivedValMap_2439_, v_x_2440_, v_x_2441_);
lean_dec(v_derivedValMap_2439_);
lean_dec_ref(v_liveVars_2438_);
return v_res_2442_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2(lean_object* v_a_2443_, lean_object* v_liveVars_2444_, lean_object* v_x_2445_, lean_object* v_x_2446_){
_start:
{
if (lean_obj_tag(v_x_2446_) == 0)
{
return v_x_2445_;
}
else
{
lean_object* v_key_2447_; lean_object* v_tail_2448_; lean_object* v_derivedValMap_2449_; lean_object* v___x_2450_; 
v_key_2447_ = lean_ctor_get(v_x_2446_, 0);
v_tail_2448_ = lean_ctor_get(v_x_2446_, 2);
v_derivedValMap_2449_ = lean_ctor_get(v_a_2443_, 2);
v___x_2450_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2444_, v_key_2447_, v_derivedValMap_2449_, v_x_2445_);
v_x_2445_ = v___x_2450_;
v_x_2446_ = v_tail_2448_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2___boxed(lean_object* v_a_2452_, lean_object* v_liveVars_2453_, lean_object* v_x_2454_, lean_object* v_x_2455_){
_start:
{
lean_object* v_res_2456_; 
v_res_2456_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2(v_a_2452_, v_liveVars_2453_, v_x_2454_, v_x_2455_);
lean_dec(v_x_2455_);
lean_dec_ref(v_liveVars_2453_);
lean_dec_ref(v_a_2452_);
return v_res_2456_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1(lean_object* v_a_2457_, lean_object* v_liveVars_2458_, lean_object* v_x_2459_, lean_object* v_x_2460_){
_start:
{
if (lean_obj_tag(v_x_2460_) == 0)
{
return v_x_2459_;
}
else
{
lean_object* v_key_2461_; lean_object* v_tail_2462_; lean_object* v_derivedValMap_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; 
v_key_2461_ = lean_ctor_get(v_x_2460_, 0);
v_tail_2462_ = lean_ctor_get(v_x_2460_, 2);
v_derivedValMap_2463_ = lean_ctor_get(v_a_2457_, 2);
v___x_2464_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2458_, v_key_2461_, v_derivedValMap_2463_, v_x_2459_);
v___x_2465_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2(v_a_2457_, v_liveVars_2458_, v___x_2464_, v_tail_2462_);
return v___x_2465_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1___boxed(lean_object* v_a_2466_, lean_object* v_liveVars_2467_, lean_object* v_x_2468_, lean_object* v_x_2469_){
_start:
{
lean_object* v_res_2470_; 
v_res_2470_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1(v_a_2466_, v_liveVars_2467_, v_x_2468_, v_x_2469_);
lean_dec(v_x_2469_);
lean_dec_ref(v_liveVars_2467_);
lean_dec_ref(v_a_2466_);
return v_res_2470_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(lean_object* v_a_2471_, lean_object* v_liveVars_2472_, lean_object* v_as_2473_, size_t v_i_2474_, size_t v_stop_2475_, lean_object* v_b_2476_){
_start:
{
uint8_t v___x_2477_; 
v___x_2477_ = lean_usize_dec_eq(v_i_2474_, v_stop_2475_);
if (v___x_2477_ == 0)
{
lean_object* v___x_2478_; lean_object* v___x_2479_; size_t v___x_2480_; size_t v___x_2481_; 
v___x_2478_ = lean_array_uget_borrowed(v_as_2473_, v_i_2474_);
v___x_2479_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1(v_a_2471_, v_liveVars_2472_, v_b_2476_, v___x_2478_);
v___x_2480_ = ((size_t)1ULL);
v___x_2481_ = lean_usize_add(v_i_2474_, v___x_2480_);
v_i_2474_ = v___x_2481_;
v_b_2476_ = v___x_2479_;
goto _start;
}
else
{
return v_b_2476_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2___boxed(lean_object* v_a_2483_, lean_object* v_liveVars_2484_, lean_object* v_as_2485_, lean_object* v_i_2486_, lean_object* v_stop_2487_, lean_object* v_b_2488_){
_start:
{
size_t v_i_boxed_2489_; size_t v_stop_boxed_2490_; lean_object* v_res_2491_; 
v_i_boxed_2489_ = lean_unbox_usize(v_i_2486_);
lean_dec(v_i_2486_);
v_stop_boxed_2490_ = lean_unbox_usize(v_stop_2487_);
lean_dec(v_stop_2487_);
v_res_2491_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(v_a_2483_, v_liveVars_2484_, v_as_2485_, v_i_boxed_2489_, v_stop_boxed_2490_, v_b_2488_);
lean_dec_ref(v_as_2485_);
lean_dec_ref(v_liveVars_2484_);
lean_dec_ref(v_a_2483_);
return v_res_2491_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3(lean_object* v_a_2492_, lean_object* v_liveVars_2493_, lean_object* v_x_2494_, lean_object* v_x_2495_){
_start:
{
if (lean_obj_tag(v_x_2495_) == 0)
{
return v_x_2494_;
}
else
{
lean_object* v_head_2496_; lean_object* v_tail_2497_; lean_object* v_derivedValMap_2498_; lean_object* v_vars_2499_; lean_object* v_borrows_2500_; lean_object* v___x_2502_; uint8_t v_isShared_2503_; uint8_t v_isSharedCheck_2511_; 
v_head_2496_ = lean_ctor_get(v_x_2495_, 0);
lean_inc(v_head_2496_);
v_tail_2497_ = lean_ctor_get(v_x_2495_, 1);
lean_inc(v_tail_2497_);
lean_dec_ref_known(v_x_2495_, 2);
v_derivedValMap_2498_ = lean_ctor_get(v_a_2492_, 2);
v_vars_2499_ = lean_ctor_get(v_x_2494_, 0);
v_borrows_2500_ = lean_ctor_get(v_x_2494_, 1);
v_isSharedCheck_2511_ = !lean_is_exclusive(v_x_2494_);
if (v_isSharedCheck_2511_ == 0)
{
v___x_2502_ = v_x_2494_;
v_isShared_2503_ = v_isSharedCheck_2511_;
goto v_resetjp_2501_;
}
else
{
lean_inc(v_borrows_2500_);
lean_inc(v_vars_2499_);
lean_dec(v_x_2494_);
v___x_2502_ = lean_box(0);
v_isShared_2503_ = v_isSharedCheck_2511_;
goto v_resetjp_2501_;
}
v_resetjp_2501_:
{
lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2507_; 
v___x_2504_ = lean_box(0);
lean_inc(v_head_2496_);
v___x_2505_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2500_, v_head_2496_, v___x_2504_);
if (v_isShared_2503_ == 0)
{
lean_ctor_set(v___x_2502_, 1, v___x_2505_);
v___x_2507_ = v___x_2502_;
goto v_reusejp_2506_;
}
else
{
lean_object* v_reuseFailAlloc_2510_; 
v_reuseFailAlloc_2510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2510_, 0, v_vars_2499_);
lean_ctor_set(v_reuseFailAlloc_2510_, 1, v___x_2505_);
v___x_2507_ = v_reuseFailAlloc_2510_;
goto v_reusejp_2506_;
}
v_reusejp_2506_:
{
lean_object* v___x_2508_; 
v___x_2508_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2493_, v_head_2496_, v_derivedValMap_2498_, v___x_2507_);
lean_dec(v_head_2496_);
v_x_2494_ = v___x_2508_;
v_x_2495_ = v_tail_2497_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3___boxed(lean_object* v_a_2512_, lean_object* v_liveVars_2513_, lean_object* v_x_2514_, lean_object* v_x_2515_){
_start:
{
lean_object* v_res_2516_; 
v_res_2516_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3(v_a_2512_, v_liveVars_2513_, v_x_2514_, v_x_2515_);
lean_dec_ref(v_liveVars_2513_);
lean_dec_ref(v_a_2512_);
return v_res_2516_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(lean_object* v_liveVars_2517_, lean_object* v_a_2518_){
_start:
{
lean_object* v___y_2521_; lean_object* v_unconditionalBorrows_2532_; lean_object* v___x_2533_; lean_object* v_vars_2534_; lean_object* v_buckets_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; uint8_t v___x_2538_; 
v_unconditionalBorrows_2532_ = lean_ctor_get(v_a_2518_, 1);
lean_inc(v_unconditionalBorrows_2532_);
lean_inc_ref(v_liveVars_2517_);
v___x_2533_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3(v_a_2518_, v_liveVars_2517_, v_liveVars_2517_, v_unconditionalBorrows_2532_);
v_vars_2534_ = lean_ctor_get(v_liveVars_2517_, 0);
v_buckets_2535_ = lean_ctor_get(v_vars_2534_, 1);
v___x_2536_ = lean_unsigned_to_nat(0u);
v___x_2537_ = lean_array_get_size(v_buckets_2535_);
v___x_2538_ = lean_nat_dec_lt(v___x_2536_, v___x_2537_);
if (v___x_2538_ == 0)
{
v___y_2521_ = v___x_2533_;
goto v___jp_2520_;
}
else
{
size_t v___x_2539_; size_t v___x_2540_; lean_object* v___x_2541_; 
v___x_2539_ = ((size_t)0ULL);
v___x_2540_ = lean_usize_of_nat(v___x_2537_);
v___x_2541_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(v_a_2518_, v_liveVars_2517_, v_buckets_2535_, v___x_2539_, v___x_2540_, v___x_2533_);
v___y_2521_ = v___x_2541_;
goto v___jp_2520_;
}
v___jp_2520_:
{
lean_object* v_borrows_2522_; lean_object* v_buckets_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; uint8_t v___x_2526_; 
v_borrows_2522_ = lean_ctor_get(v___y_2521_, 1);
v_buckets_2523_ = lean_ctor_get(v_borrows_2522_, 1);
v___x_2524_ = lean_unsigned_to_nat(0u);
v___x_2525_ = lean_array_get_size(v_buckets_2523_);
v___x_2526_ = lean_nat_dec_lt(v___x_2524_, v___x_2525_);
if (v___x_2526_ == 0)
{
lean_object* v___x_2527_; 
lean_dec_ref(v_liveVars_2517_);
v___x_2527_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2527_, 0, v___y_2521_);
return v___x_2527_;
}
else
{
size_t v___x_2528_; size_t v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; 
lean_inc_ref(v_buckets_2523_);
v___x_2528_ = ((size_t)0ULL);
v___x_2529_ = lean_usize_of_nat(v___x_2525_);
v___x_2530_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(v_a_2518_, v_liveVars_2517_, v_buckets_2523_, v___x_2528_, v___x_2529_, v___y_2521_);
lean_dec_ref(v_buckets_2523_);
lean_dec_ref(v_liveVars_2517_);
v___x_2531_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2531_, 0, v___x_2530_);
return v___x_2531_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg___boxed(lean_object* v_liveVars_2542_, lean_object* v_a_2543_, lean_object* v_a_2544_){
_start:
{
lean_object* v_res_2545_; 
v_res_2545_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v_liveVars_2542_, v_a_2543_);
lean_dec_ref(v_a_2543_);
return v_res_2545_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows(lean_object* v_liveVars_2546_, lean_object* v_a_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_){
_start:
{
lean_object* v___x_2554_; 
v___x_2554_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v_liveVars_2546_, v_a_2547_);
return v___x_2554_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___boxed(lean_object* v_liveVars_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_){
_start:
{
lean_object* v_res_2563_; 
v_res_2563_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows(v_liveVars_2555_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_, v_a_2560_, v_a_2561_);
lean_dec(v_a_2561_);
lean_dec_ref(v_a_2560_);
lean_dec(v_a_2559_);
lean_dec_ref(v_a_2558_);
lean_dec(v_a_2557_);
lean_dec_ref(v_a_2556_);
return v_res_2563_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg(lean_object* v_a_2564_, lean_object* v_a_2565_){
_start:
{
lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v_a_2569_; lean_object* v___x_2571_; uint8_t v_isShared_2572_; uint8_t v_isSharedCheck_2579_; 
v___x_2567_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_2568_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_2567_, v_a_2564_);
v_a_2569_ = lean_ctor_get(v___x_2568_, 0);
v_isSharedCheck_2579_ = !lean_is_exclusive(v___x_2568_);
if (v_isSharedCheck_2579_ == 0)
{
v___x_2571_ = v___x_2568_;
v_isShared_2572_ = v_isSharedCheck_2579_;
goto v_resetjp_2570_;
}
else
{
lean_inc(v_a_2569_);
lean_dec(v___x_2568_);
v___x_2571_ = lean_box(0);
v_isShared_2572_ = v_isSharedCheck_2579_;
goto v_resetjp_2570_;
}
v_resetjp_2570_:
{
lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2577_; 
v___x_2573_ = lean_st_ref_take(v_a_2565_);
lean_dec(v___x_2573_);
v___x_2574_ = lean_box(0);
v___x_2575_ = lean_st_ref_put(v_a_2565_, v_a_2569_);
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 0, v___x_2574_);
v___x_2577_ = v___x_2571_;
goto v_reusejp_2576_;
}
else
{
lean_object* v_reuseFailAlloc_2578_; 
v_reuseFailAlloc_2578_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2578_, 0, v___x_2574_);
v___x_2577_ = v_reuseFailAlloc_2578_;
goto v_reusejp_2576_;
}
v_reusejp_2576_:
{
return v___x_2577_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg___boxed(lean_object* v_a_2580_, lean_object* v_a_2581_, lean_object* v_a_2582_){
_start:
{
lean_object* v_res_2583_; 
v_res_2583_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg(v_a_2580_, v_a_2581_);
lean_dec(v_a_2581_);
lean_dec_ref(v_a_2580_);
return v_res_2583_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars(lean_object* v_a_2584_, lean_object* v_a_2585_, lean_object* v_a_2586_, lean_object* v_a_2587_, lean_object* v_a_2588_, lean_object* v_a_2589_){
_start:
{
lean_object* v___x_2591_; lean_object* v___x_2592_; lean_object* v_a_2593_; lean_object* v___x_2595_; uint8_t v_isShared_2596_; uint8_t v_isSharedCheck_2603_; 
v___x_2591_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_2592_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_2591_, v_a_2584_);
v_a_2593_ = lean_ctor_get(v___x_2592_, 0);
v_isSharedCheck_2603_ = !lean_is_exclusive(v___x_2592_);
if (v_isSharedCheck_2603_ == 0)
{
v___x_2595_ = v___x_2592_;
v_isShared_2596_ = v_isSharedCheck_2603_;
goto v_resetjp_2594_;
}
else
{
lean_inc(v_a_2593_);
lean_dec(v___x_2592_);
v___x_2595_ = lean_box(0);
v_isShared_2596_ = v_isSharedCheck_2603_;
goto v_resetjp_2594_;
}
v_resetjp_2594_:
{
lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2601_; 
v___x_2597_ = lean_st_ref_take(v_a_2585_);
lean_dec(v___x_2597_);
v___x_2598_ = lean_box(0);
v___x_2599_ = lean_st_ref_put(v_a_2585_, v_a_2593_);
if (v_isShared_2596_ == 0)
{
lean_ctor_set(v___x_2595_, 0, v___x_2598_);
v___x_2601_ = v___x_2595_;
goto v_reusejp_2600_;
}
else
{
lean_object* v_reuseFailAlloc_2602_; 
v_reuseFailAlloc_2602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2602_, 0, v___x_2598_);
v___x_2601_ = v_reuseFailAlloc_2602_;
goto v_reusejp_2600_;
}
v_reusejp_2600_:
{
return v___x_2601_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___boxed(lean_object* v_a_2604_, lean_object* v_a_2605_, lean_object* v_a_2606_, lean_object* v_a_2607_, lean_object* v_a_2608_, lean_object* v_a_2609_, lean_object* v_a_2610_){
_start:
{
lean_object* v_res_2611_; 
v_res_2611_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars(v_a_2604_, v_a_2605_, v_a_2606_, v_a_2607_, v_a_2608_, v_a_2609_);
lean_dec(v_a_2609_);
lean_dec_ref(v_a_2608_);
lean_dec(v_a_2607_);
lean_dec_ref(v_a_2606_);
lean_dec(v_a_2605_);
lean_dec_ref(v_a_2604_);
return v_res_2611_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg(lean_object* v_fvarId_2612_, lean_object* v_k_2613_, lean_object* v_n_2614_, lean_object* v_a_2615_){
_start:
{
lean_object* v___x_2617_; uint8_t v___x_2618_; 
v___x_2617_ = lean_unsigned_to_nat(0u);
v___x_2618_ = lean_nat_dec_eq(v_n_2614_, v___x_2617_);
if (v___x_2618_ == 0)
{
lean_object* v_varMap_2619_; lean_object* v___f_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; uint8_t v_isDefiniteRef_2623_; uint8_t v_persistent_2624_; uint8_t v___y_2626_; 
v_varMap_2619_ = lean_ctor_get(v_a_2615_, 3);
v___f_2620_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_2621_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_fvarId_2612_);
lean_inc(v_varMap_2619_);
v___x_2622_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_2620_, v___x_2621_, v_varMap_2619_, v_fvarId_2612_);
v_isDefiniteRef_2623_ = lean_ctor_get_uint8(v___x_2622_, sizeof(void*)*2 + 1);
v_persistent_2624_ = lean_ctor_get_uint8(v___x_2622_, sizeof(void*)*2 + 2);
lean_dec(v___x_2622_);
if (v_isDefiniteRef_2623_ == 0)
{
uint8_t v___x_2629_; 
v___x_2629_ = 1;
v___y_2626_ = v___x_2629_;
goto v___jp_2625_;
}
else
{
v___y_2626_ = v___x_2618_;
goto v___jp_2625_;
}
v___jp_2625_:
{
lean_object* v___x_2627_; lean_object* v___x_2628_; 
v___x_2627_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_2627_, 0, v_fvarId_2612_);
lean_ctor_set(v___x_2627_, 1, v_n_2614_);
lean_ctor_set(v___x_2627_, 2, v_k_2613_);
lean_ctor_set_uint8(v___x_2627_, sizeof(void*)*3, v___y_2626_);
lean_ctor_set_uint8(v___x_2627_, sizeof(void*)*3 + 1, v_persistent_2624_);
v___x_2628_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2628_, 0, v___x_2627_);
return v___x_2628_;
}
}
else
{
lean_object* v___x_2630_; 
lean_dec(v_n_2614_);
lean_dec(v_fvarId_2612_);
v___x_2630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2630_, 0, v_k_2613_);
return v___x_2630_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg___boxed(lean_object* v_fvarId_2631_, lean_object* v_k_2632_, lean_object* v_n_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_){
_start:
{
lean_object* v_res_2636_; 
v_res_2636_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg(v_fvarId_2631_, v_k_2632_, v_n_2633_, v_a_2634_);
lean_dec_ref(v_a_2634_);
return v_res_2636_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc(lean_object* v_fvarId_2637_, lean_object* v_k_2638_, lean_object* v_n_2639_, lean_object* v_a_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_, lean_object* v_a_2644_, lean_object* v_a_2645_){
_start:
{
lean_object* v___x_2647_; uint8_t v___x_2648_; 
v___x_2647_ = lean_unsigned_to_nat(0u);
v___x_2648_ = lean_nat_dec_eq(v_n_2639_, v___x_2647_);
if (v___x_2648_ == 0)
{
lean_object* v_varMap_2649_; lean_object* v___f_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; uint8_t v_isDefiniteRef_2653_; uint8_t v_persistent_2654_; uint8_t v___y_2656_; 
v_varMap_2649_ = lean_ctor_get(v_a_2640_, 3);
v___f_2650_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_2651_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_fvarId_2637_);
lean_inc(v_varMap_2649_);
v___x_2652_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_2650_, v___x_2651_, v_varMap_2649_, v_fvarId_2637_);
v_isDefiniteRef_2653_ = lean_ctor_get_uint8(v___x_2652_, sizeof(void*)*2 + 1);
v_persistent_2654_ = lean_ctor_get_uint8(v___x_2652_, sizeof(void*)*2 + 2);
lean_dec(v___x_2652_);
if (v_isDefiniteRef_2653_ == 0)
{
uint8_t v___x_2659_; 
v___x_2659_ = 1;
v___y_2656_ = v___x_2659_;
goto v___jp_2655_;
}
else
{
v___y_2656_ = v___x_2648_;
goto v___jp_2655_;
}
v___jp_2655_:
{
lean_object* v___x_2657_; lean_object* v___x_2658_; 
v___x_2657_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_2657_, 0, v_fvarId_2637_);
lean_ctor_set(v___x_2657_, 1, v_n_2639_);
lean_ctor_set(v___x_2657_, 2, v_k_2638_);
lean_ctor_set_uint8(v___x_2657_, sizeof(void*)*3, v___y_2656_);
lean_ctor_set_uint8(v___x_2657_, sizeof(void*)*3 + 1, v_persistent_2654_);
v___x_2658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2658_, 0, v___x_2657_);
return v___x_2658_;
}
}
else
{
lean_object* v___x_2660_; 
lean_dec(v_n_2639_);
lean_dec(v_fvarId_2637_);
v___x_2660_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2660_, 0, v_k_2638_);
return v___x_2660_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___boxed(lean_object* v_fvarId_2661_, lean_object* v_k_2662_, lean_object* v_n_2663_, lean_object* v_a_2664_, lean_object* v_a_2665_, lean_object* v_a_2666_, lean_object* v_a_2667_, lean_object* v_a_2668_, lean_object* v_a_2669_, lean_object* v_a_2670_){
_start:
{
lean_object* v_res_2671_; 
v_res_2671_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc(v_fvarId_2661_, v_k_2662_, v_n_2663_, v_a_2664_, v_a_2665_, v_a_2666_, v_a_2667_, v_a_2668_, v_a_2669_);
lean_dec(v_a_2669_);
lean_dec_ref(v_a_2668_);
lean_dec(v_a_2667_);
lean_dec_ref(v_a_2666_);
lean_dec(v_a_2665_);
lean_dec_ref(v_a_2664_);
return v_res_2671_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0_spec__0(lean_object* v_msg_2672_){
_start:
{
lean_object* v___x_2673_; lean_object* v___x_2674_; 
v___x_2673_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
v___x_2674_ = lean_panic_fn_borrowed(v___x_2673_, v_msg_2672_);
return v___x_2674_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(lean_object* v_t_2675_, lean_object* v_k_2676_){
_start:
{
if (lean_obj_tag(v_t_2675_) == 0)
{
lean_object* v_k_2677_; lean_object* v_v_2678_; lean_object* v_l_2679_; lean_object* v_r_2680_; uint8_t v___x_2681_; 
v_k_2677_ = lean_ctor_get(v_t_2675_, 1);
v_v_2678_ = lean_ctor_get(v_t_2675_, 2);
v_l_2679_ = lean_ctor_get(v_t_2675_, 3);
v_r_2680_ = lean_ctor_get(v_t_2675_, 4);
v___x_2681_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2676_, v_k_2677_);
switch(v___x_2681_)
{
case 0:
{
v_t_2675_ = v_l_2679_;
goto _start;
}
case 1:
{
lean_inc(v_v_2678_);
return v_v_2678_;
}
default: 
{
v_t_2675_ = v_r_2680_;
goto _start;
}
}
}
else
{
lean_object* v___x_2684_; lean_object* v___x_2685_; 
v___x_2684_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3);
v___x_2685_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0_spec__0(v___x_2684_);
return v___x_2685_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0___boxed(lean_object* v_t_2686_, lean_object* v_k_2687_){
_start:
{
lean_object* v_res_2688_; 
v_res_2688_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_t_2686_, v_k_2687_);
lean_dec(v_k_2687_);
lean_dec(v_t_2686_);
return v_res_2688_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(lean_object* v_fvarId_2689_, lean_object* v_k_2690_, lean_object* v_a_2691_){
_start:
{
lean_object* v_varMap_2693_; lean_object* v___x_2694_; lean_object* v_ctorInfo_2695_; 
v_varMap_2693_ = lean_ctor_get(v_a_2691_, 3);
v___x_2694_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_2693_, v_fvarId_2689_);
v_ctorInfo_2695_ = lean_ctor_get(v___x_2694_, 1);
lean_inc(v_ctorInfo_2695_);
if (lean_obj_tag(v_ctorInfo_2695_) == 0)
{
uint8_t v_isDefiniteRef_2696_; uint8_t v_persistent_2697_; lean_object* v___x_2698_; uint8_t v___y_2700_; 
v_isDefiniteRef_2696_ = lean_ctor_get_uint8(v___x_2694_, sizeof(void*)*2 + 1);
v_persistent_2697_ = lean_ctor_get_uint8(v___x_2694_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_2694_);
v___x_2698_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_2696_ == 0)
{
uint8_t v___x_2704_; 
v___x_2704_ = 1;
v___y_2700_ = v___x_2704_;
goto v___jp_2699_;
}
else
{
uint8_t v___x_2705_; 
v___x_2705_ = 0;
v___y_2700_ = v___x_2705_;
goto v___jp_2699_;
}
v___jp_2699_:
{
lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; 
v___x_2701_ = lean_box(0);
v___x_2702_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_2702_, 0, v_fvarId_2689_);
lean_ctor_set(v___x_2702_, 1, v___x_2698_);
lean_ctor_set(v___x_2702_, 2, v___x_2701_);
lean_ctor_set(v___x_2702_, 3, v_k_2690_);
lean_ctor_set_uint8(v___x_2702_, sizeof(void*)*4, v___y_2700_);
lean_ctor_set_uint8(v___x_2702_, sizeof(void*)*4 + 1, v_persistent_2697_);
v___x_2703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2703_, 0, v___x_2702_);
return v___x_2703_;
}
}
else
{
uint8_t v_persistent_2706_; lean_object* v_val_2707_; lean_object* v___x_2709_; uint8_t v_isShared_2710_; uint8_t v_isSharedCheck_2721_; 
v_persistent_2706_ = lean_ctor_get_uint8(v___x_2694_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_2694_);
v_val_2707_ = lean_ctor_get(v_ctorInfo_2695_, 0);
v_isSharedCheck_2721_ = !lean_is_exclusive(v_ctorInfo_2695_);
if (v_isSharedCheck_2721_ == 0)
{
v___x_2709_ = v_ctorInfo_2695_;
v_isShared_2710_ = v_isSharedCheck_2721_;
goto v_resetjp_2708_;
}
else
{
lean_inc(v_val_2707_);
lean_dec(v_ctorInfo_2695_);
v___x_2709_ = lean_box(0);
v_isShared_2710_ = v_isSharedCheck_2721_;
goto v_resetjp_2708_;
}
v_resetjp_2708_:
{
uint8_t v___x_2711_; 
v___x_2711_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_val_2707_);
if (v___x_2711_ == 0)
{
lean_object* v___x_2712_; 
lean_del_object(v___x_2709_);
lean_dec(v_val_2707_);
lean_dec(v_fvarId_2689_);
v___x_2712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2712_, 0, v_k_2690_);
return v___x_2712_;
}
else
{
lean_object* v_size_2713_; lean_object* v___x_2714_; uint8_t v___x_2715_; lean_object* v___x_2717_; 
v_size_2713_ = lean_ctor_get(v_val_2707_, 2);
lean_inc(v_size_2713_);
lean_dec(v_val_2707_);
v___x_2714_ = lean_unsigned_to_nat(1u);
v___x_2715_ = 0;
if (v_isShared_2710_ == 0)
{
lean_ctor_set(v___x_2709_, 0, v_size_2713_);
v___x_2717_ = v___x_2709_;
goto v_reusejp_2716_;
}
else
{
lean_object* v_reuseFailAlloc_2720_; 
v_reuseFailAlloc_2720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2720_, 0, v_size_2713_);
v___x_2717_ = v_reuseFailAlloc_2720_;
goto v_reusejp_2716_;
}
v_reusejp_2716_:
{
lean_object* v___x_2718_; lean_object* v___x_2719_; 
v___x_2718_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_2718_, 0, v_fvarId_2689_);
lean_ctor_set(v___x_2718_, 1, v___x_2714_);
lean_ctor_set(v___x_2718_, 2, v___x_2717_);
lean_ctor_set(v___x_2718_, 3, v_k_2690_);
lean_ctor_set_uint8(v___x_2718_, sizeof(void*)*4, v___x_2715_);
lean_ctor_set_uint8(v___x_2718_, sizeof(void*)*4 + 1, v_persistent_2706_);
v___x_2719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2719_, 0, v___x_2718_);
return v___x_2719_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg___boxed(lean_object* v_fvarId_2722_, lean_object* v_k_2723_, lean_object* v_a_2724_, lean_object* v_a_2725_){
_start:
{
lean_object* v_res_2726_; 
v_res_2726_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_2722_, v_k_2723_, v_a_2724_);
lean_dec_ref(v_a_2724_);
return v_res_2726_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec(lean_object* v_fvarId_2727_, lean_object* v_k_2728_, lean_object* v_a_2729_, lean_object* v_a_2730_, lean_object* v_a_2731_, lean_object* v_a_2732_, lean_object* v_a_2733_, lean_object* v_a_2734_){
_start:
{
lean_object* v___x_2736_; 
v___x_2736_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_2727_, v_k_2728_, v_a_2729_);
return v___x_2736_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___boxed(lean_object* v_fvarId_2737_, lean_object* v_k_2738_, lean_object* v_a_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_, lean_object* v_a_2742_, lean_object* v_a_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_){
_start:
{
lean_object* v_res_2746_; 
v_res_2746_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec(v_fvarId_2737_, v_k_2738_, v_a_2739_, v_a_2740_, v_a_2741_, v_a_2742_, v_a_2743_, v_a_2744_);
lean_dec(v_a_2744_);
lean_dec_ref(v_a_2743_);
lean_dec(v_a_2742_);
lean_dec_ref(v_a_2741_);
lean_dec(v_a_2740_);
lean_dec_ref(v_a_2739_);
return v_res_2746_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0(lean_object* v_x_2747_, lean_object* v_x_2748_){
_start:
{
lean_object* v_snd_2749_; lean_object* v_snd_2750_; uint8_t v___x_2751_; 
v_snd_2749_ = lean_ctor_get(v_x_2747_, 1);
v_snd_2750_ = lean_ctor_get(v_x_2748_, 1);
v___x_2751_ = lean_nat_dec_lt(v_snd_2749_, v_snd_2750_);
return v___x_2751_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0___boxed(lean_object* v_x_2752_, lean_object* v_x_2753_){
_start:
{
uint8_t v_res_2754_; lean_object* v_r_2755_; 
v_res_2754_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0(v_x_2752_, v_x_2753_);
lean_dec_ref(v_x_2753_);
lean_dec_ref(v_x_2752_);
v_r_2755_ = lean_box(v_res_2754_);
return v_r_2755_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___redArg(lean_object* v_hi_2756_, lean_object* v_pivot_2757_, lean_object* v_as_2758_, lean_object* v_i_2759_, lean_object* v_k_2760_){
_start:
{
uint8_t v___x_2761_; 
v___x_2761_ = lean_nat_dec_lt(v_k_2760_, v_hi_2756_);
if (v___x_2761_ == 0)
{
lean_object* v___x_2762_; lean_object* v___x_2763_; 
lean_dec(v_k_2760_);
v___x_2762_ = lean_array_fswap(v_as_2758_, v_i_2759_, v_hi_2756_);
v___x_2763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2763_, 0, v_i_2759_);
lean_ctor_set(v___x_2763_, 1, v___x_2762_);
return v___x_2763_;
}
else
{
lean_object* v___x_2764_; lean_object* v_snd_2765_; lean_object* v_snd_2766_; uint8_t v___x_2767_; 
v___x_2764_ = lean_array_fget_borrowed(v_as_2758_, v_k_2760_);
v_snd_2765_ = lean_ctor_get(v___x_2764_, 1);
v_snd_2766_ = lean_ctor_get(v_pivot_2757_, 1);
v___x_2767_ = lean_nat_dec_lt(v_snd_2765_, v_snd_2766_);
if (v___x_2767_ == 0)
{
lean_object* v___x_2768_; lean_object* v___x_2769_; 
v___x_2768_ = lean_unsigned_to_nat(1u);
v___x_2769_ = lean_nat_add(v_k_2760_, v___x_2768_);
lean_dec(v_k_2760_);
v_k_2760_ = v___x_2769_;
goto _start;
}
else
{
lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; 
v___x_2771_ = lean_array_fswap(v_as_2758_, v_i_2759_, v_k_2760_);
v___x_2772_ = lean_unsigned_to_nat(1u);
v___x_2773_ = lean_nat_add(v_i_2759_, v___x_2772_);
lean_dec(v_i_2759_);
v___x_2774_ = lean_nat_add(v_k_2760_, v___x_2772_);
lean_dec(v_k_2760_);
v_as_2758_ = v___x_2771_;
v_i_2759_ = v___x_2773_;
v_k_2760_ = v___x_2774_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___redArg___boxed(lean_object* v_hi_2776_, lean_object* v_pivot_2777_, lean_object* v_as_2778_, lean_object* v_i_2779_, lean_object* v_k_2780_){
_start:
{
lean_object* v_res_2781_; 
v_res_2781_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___redArg(v_hi_2776_, v_pivot_2777_, v_as_2778_, v_i_2779_, v_k_2780_);
lean_dec_ref(v_pivot_2777_);
lean_dec(v_hi_2776_);
return v_res_2781_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(lean_object* v_n_2782_, lean_object* v_as_2783_, lean_object* v_lo_2784_, lean_object* v_hi_2785_){
_start:
{
lean_object* v___y_2787_; uint8_t v___x_2797_; 
v___x_2797_ = lean_nat_dec_lt(v_lo_2784_, v_hi_2785_);
if (v___x_2797_ == 0)
{
lean_dec(v_lo_2784_);
return v_as_2783_;
}
else
{
lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v_mid_2800_; lean_object* v___y_2802_; lean_object* v___y_2808_; lean_object* v___x_2813_; lean_object* v___x_2814_; uint8_t v___x_2815_; 
v___x_2798_ = lean_nat_add(v_lo_2784_, v_hi_2785_);
v___x_2799_ = lean_unsigned_to_nat(1u);
v_mid_2800_ = lean_nat_shiftr(v___x_2798_, v___x_2799_);
lean_dec(v___x_2798_);
v___x_2813_ = lean_array_fget_borrowed(v_as_2783_, v_mid_2800_);
v___x_2814_ = lean_array_fget_borrowed(v_as_2783_, v_lo_2784_);
v___x_2815_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0(v___x_2813_, v___x_2814_);
if (v___x_2815_ == 0)
{
v___y_2808_ = v_as_2783_;
goto v___jp_2807_;
}
else
{
lean_object* v___x_2816_; 
v___x_2816_ = lean_array_fswap(v_as_2783_, v_lo_2784_, v_mid_2800_);
v___y_2808_ = v___x_2816_;
goto v___jp_2807_;
}
v___jp_2801_:
{
lean_object* v___x_2803_; lean_object* v___x_2804_; uint8_t v___x_2805_; 
v___x_2803_ = lean_array_fget_borrowed(v___y_2802_, v_mid_2800_);
v___x_2804_ = lean_array_fget_borrowed(v___y_2802_, v_hi_2785_);
v___x_2805_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0(v___x_2803_, v___x_2804_);
if (v___x_2805_ == 0)
{
lean_dec(v_mid_2800_);
v___y_2787_ = v___y_2802_;
goto v___jp_2786_;
}
else
{
lean_object* v___x_2806_; 
v___x_2806_ = lean_array_fswap(v___y_2802_, v_mid_2800_, v_hi_2785_);
lean_dec(v_mid_2800_);
v___y_2787_ = v___x_2806_;
goto v___jp_2786_;
}
}
v___jp_2807_:
{
lean_object* v___x_2809_; lean_object* v___x_2810_; uint8_t v___x_2811_; 
v___x_2809_ = lean_array_fget_borrowed(v___y_2808_, v_hi_2785_);
v___x_2810_ = lean_array_fget_borrowed(v___y_2808_, v_lo_2784_);
v___x_2811_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0(v___x_2809_, v___x_2810_);
if (v___x_2811_ == 0)
{
v___y_2802_ = v___y_2808_;
goto v___jp_2801_;
}
else
{
lean_object* v___x_2812_; 
v___x_2812_ = lean_array_fswap(v___y_2808_, v_lo_2784_, v_hi_2785_);
v___y_2802_ = v___x_2812_;
goto v___jp_2801_;
}
}
}
v___jp_2786_:
{
lean_object* v_pivot_2788_; lean_object* v___x_2789_; lean_object* v_fst_2790_; lean_object* v_snd_2791_; uint8_t v___x_2792_; 
v_pivot_2788_ = lean_array_fget(v___y_2787_, v_hi_2785_);
lean_inc_n(v_lo_2784_, 2);
v___x_2789_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___redArg(v_hi_2785_, v_pivot_2788_, v___y_2787_, v_lo_2784_, v_lo_2784_);
lean_dec(v_pivot_2788_);
v_fst_2790_ = lean_ctor_get(v___x_2789_, 0);
lean_inc(v_fst_2790_);
v_snd_2791_ = lean_ctor_get(v___x_2789_, 1);
lean_inc(v_snd_2791_);
lean_dec_ref(v___x_2789_);
v___x_2792_ = lean_nat_dec_le(v_hi_2785_, v_fst_2790_);
if (v___x_2792_ == 0)
{
lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; 
v___x_2793_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_n_2782_, v_snd_2791_, v_lo_2784_, v_fst_2790_);
v___x_2794_ = lean_unsigned_to_nat(1u);
v___x_2795_ = lean_nat_add(v_fst_2790_, v___x_2794_);
lean_dec(v_fst_2790_);
v_as_2783_ = v___x_2793_;
v_lo_2784_ = v___x_2795_;
goto _start;
}
else
{
lean_dec(v_fst_2790_);
lean_dec(v_lo_2784_);
return v_snd_2791_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___boxed(lean_object* v_n_2817_, lean_object* v_as_2818_, lean_object* v_lo_2819_, lean_object* v_hi_2820_){
_start:
{
lean_object* v_res_2821_; 
v_res_2821_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_n_2817_, v_as_2818_, v_lo_2819_, v_hi_2820_);
lean_dec(v_hi_2820_);
lean_dec(v_n_2817_);
return v_res_2821_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(lean_object* v_altLiveVars_2822_, lean_object* v_a_2823_, lean_object* v_a_2824_, lean_object* v___y_2825_, lean_object* v___y_2826_){
_start:
{
if (lean_obj_tag(v_a_2823_) == 0)
{
lean_object* v___x_2828_; lean_object* v___x_2829_; 
v___x_2828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2828_, 0, v_a_2824_);
v___x_2829_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2829_, 0, v___x_2828_);
return v___x_2829_;
}
else
{
lean_object* v_key_2830_; lean_object* v_tail_2831_; lean_object* v_fst_2832_; lean_object* v_snd_2833_; lean_object* v___x_2835_; uint8_t v_isShared_2836_; uint8_t v_isSharedCheck_2884_; 
v_key_2830_ = lean_ctor_get(v_a_2823_, 0);
v_tail_2831_ = lean_ctor_get(v_a_2823_, 2);
v_fst_2832_ = lean_ctor_get(v_a_2824_, 0);
v_snd_2833_ = lean_ctor_get(v_a_2824_, 1);
v_isSharedCheck_2884_ = !lean_is_exclusive(v_a_2824_);
if (v_isSharedCheck_2884_ == 0)
{
v___x_2835_ = v_a_2824_;
v_isShared_2836_ = v_isSharedCheck_2884_;
goto v_resetjp_2834_;
}
else
{
lean_inc(v_snd_2833_);
lean_inc(v_fst_2832_);
lean_dec(v_a_2824_);
v___x_2835_ = lean_box(0);
v_isShared_2836_ = v_isSharedCheck_2884_;
goto v_resetjp_2834_;
}
v_resetjp_2834_:
{
lean_object* v_varMap_2837_; lean_object* v_vars_2838_; lean_object* v_borrows_2839_; lean_object* v___x_2840_; uint8_t v___x_2841_; 
v_varMap_2837_ = lean_ctor_get(v___y_2825_, 3);
v_vars_2838_ = lean_ctor_get(v_altLiveVars_2822_, 0);
v_borrows_2839_ = lean_ctor_get(v_altLiveVars_2822_, 1);
v___x_2840_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_2837_, v_key_2830_);
v___x_2841_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2838_, v_key_2830_);
if (v___x_2841_ == 0)
{
lean_object* v___x_2842_; uint8_t v_isPossibleRef_2848_; 
v___x_2842_ = lean_st_ref_get(v___y_2826_);
v_isPossibleRef_2848_ = lean_ctor_get_uint8(v___x_2840_, sizeof(void*)*2);
if (v_isPossibleRef_2848_ == 0)
{
lean_dec(v___x_2842_);
lean_dec_ref(v___x_2840_);
goto v___jp_2843_;
}
else
{
lean_object* v_idx_2849_; lean_object* v_borrows_2850_; lean_object* v___x_2852_; uint8_t v_isShared_2853_; uint8_t v_isSharedCheck_2861_; 
v_idx_2849_ = lean_ctor_get(v___x_2840_, 0);
lean_inc(v_idx_2849_);
lean_dec_ref(v___x_2840_);
v_borrows_2850_ = lean_ctor_get(v___x_2842_, 1);
v_isSharedCheck_2861_ = !lean_is_exclusive(v___x_2842_);
if (v_isSharedCheck_2861_ == 0)
{
lean_object* v_unused_2862_; 
v_unused_2862_ = lean_ctor_get(v___x_2842_, 0);
lean_dec(v_unused_2862_);
v___x_2852_ = v___x_2842_;
v_isShared_2853_ = v_isSharedCheck_2861_;
goto v_resetjp_2851_;
}
else
{
lean_inc(v_borrows_2850_);
lean_dec(v___x_2842_);
v___x_2852_ = lean_box(0);
v_isShared_2853_ = v_isSharedCheck_2861_;
goto v_resetjp_2851_;
}
v_resetjp_2851_:
{
uint8_t v___x_2854_; 
v___x_2854_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_2850_, v_key_2830_);
lean_dec_ref(v_borrows_2850_);
if (v___x_2854_ == 0)
{
lean_object* v___x_2856_; 
lean_del_object(v___x_2835_);
lean_inc(v_key_2830_);
if (v_isShared_2853_ == 0)
{
lean_ctor_set(v___x_2852_, 1, v_idx_2849_);
lean_ctor_set(v___x_2852_, 0, v_key_2830_);
v___x_2856_ = v___x_2852_;
goto v_reusejp_2855_;
}
else
{
lean_object* v_reuseFailAlloc_2860_; 
v_reuseFailAlloc_2860_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2860_, 0, v_key_2830_);
lean_ctor_set(v_reuseFailAlloc_2860_, 1, v_idx_2849_);
v___x_2856_ = v_reuseFailAlloc_2860_;
goto v_reusejp_2855_;
}
v_reusejp_2855_:
{
lean_object* v___x_2857_; lean_object* v___x_2858_; 
v___x_2857_ = lean_array_push(v_snd_2833_, v___x_2856_);
v___x_2858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2858_, 0, v_fst_2832_);
lean_ctor_set(v___x_2858_, 1, v___x_2857_);
v_a_2823_ = v_tail_2831_;
v_a_2824_ = v___x_2858_;
goto _start;
}
}
else
{
lean_del_object(v___x_2852_);
lean_dec(v_idx_2849_);
goto v___jp_2843_;
}
}
}
v___jp_2843_:
{
lean_object* v___x_2845_; 
if (v_isShared_2836_ == 0)
{
v___x_2845_ = v___x_2835_;
goto v_reusejp_2844_;
}
else
{
lean_object* v_reuseFailAlloc_2847_; 
v_reuseFailAlloc_2847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2847_, 0, v_fst_2832_);
lean_ctor_set(v_reuseFailAlloc_2847_, 1, v_snd_2833_);
v___x_2845_ = v_reuseFailAlloc_2847_;
goto v_reusejp_2844_;
}
v_reusejp_2844_:
{
v_a_2823_ = v_tail_2831_;
v_a_2824_ = v___x_2845_;
goto _start;
}
}
}
else
{
lean_object* v___x_2863_; lean_object* v_borrows_2869_; lean_object* v___x_2871_; uint8_t v_isShared_2872_; uint8_t v_isSharedCheck_2882_; 
v___x_2863_ = lean_st_ref_get(v___y_2826_);
v_borrows_2869_ = lean_ctor_get(v___x_2863_, 1);
v_isSharedCheck_2882_ = !lean_is_exclusive(v___x_2863_);
if (v_isSharedCheck_2882_ == 0)
{
lean_object* v_unused_2883_; 
v_unused_2883_ = lean_ctor_get(v___x_2863_, 0);
lean_dec(v_unused_2883_);
v___x_2871_ = v___x_2863_;
v_isShared_2872_ = v_isSharedCheck_2882_;
goto v_resetjp_2870_;
}
else
{
lean_inc(v_borrows_2869_);
lean_dec(v___x_2863_);
v___x_2871_ = lean_box(0);
v_isShared_2872_ = v_isSharedCheck_2882_;
goto v_resetjp_2870_;
}
v___jp_2864_:
{
lean_object* v___x_2866_; 
if (v_isShared_2836_ == 0)
{
v___x_2866_ = v___x_2835_;
goto v_reusejp_2865_;
}
else
{
lean_object* v_reuseFailAlloc_2868_; 
v_reuseFailAlloc_2868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2868_, 0, v_fst_2832_);
lean_ctor_set(v_reuseFailAlloc_2868_, 1, v_snd_2833_);
v___x_2866_ = v_reuseFailAlloc_2868_;
goto v_reusejp_2865_;
}
v_reusejp_2865_:
{
v_a_2823_ = v_tail_2831_;
v_a_2824_ = v___x_2866_;
goto _start;
}
}
v_resetjp_2870_:
{
uint8_t v___x_2873_; 
v___x_2873_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_2869_, v_key_2830_);
lean_dec_ref(v_borrows_2869_);
if (v___x_2873_ == 0)
{
lean_del_object(v___x_2871_);
lean_dec_ref(v___x_2840_);
goto v___jp_2864_;
}
else
{
uint8_t v___x_2874_; 
v___x_2874_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_2839_, v_key_2830_);
if (v___x_2874_ == 0)
{
lean_object* v_idx_2875_; lean_object* v___x_2877_; 
lean_del_object(v___x_2835_);
v_idx_2875_ = lean_ctor_get(v___x_2840_, 0);
lean_inc(v_idx_2875_);
lean_dec_ref(v___x_2840_);
lean_inc(v_key_2830_);
if (v_isShared_2872_ == 0)
{
lean_ctor_set(v___x_2871_, 1, v_idx_2875_);
lean_ctor_set(v___x_2871_, 0, v_key_2830_);
v___x_2877_ = v___x_2871_;
goto v_reusejp_2876_;
}
else
{
lean_object* v_reuseFailAlloc_2881_; 
v_reuseFailAlloc_2881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2881_, 0, v_key_2830_);
lean_ctor_set(v_reuseFailAlloc_2881_, 1, v_idx_2875_);
v___x_2877_ = v_reuseFailAlloc_2881_;
goto v_reusejp_2876_;
}
v_reusejp_2876_:
{
lean_object* v___x_2878_; lean_object* v___x_2879_; 
v___x_2878_ = lean_array_push(v_fst_2832_, v___x_2877_);
v___x_2879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2879_, 0, v___x_2878_);
lean_ctor_set(v___x_2879_, 1, v_snd_2833_);
v_a_2823_ = v_tail_2831_;
v_a_2824_ = v___x_2879_;
goto _start;
}
}
else
{
lean_del_object(v___x_2871_);
lean_dec_ref(v___x_2840_);
goto v___jp_2864_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg___boxed(lean_object* v_altLiveVars_2885_, lean_object* v_a_2886_, lean_object* v_a_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_){
_start:
{
lean_object* v_res_2891_; 
v_res_2891_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(v_altLiveVars_2885_, v_a_2886_, v_a_2887_, v___y_2888_, v___y_2889_);
lean_dec(v___y_2889_);
lean_dec_ref(v___y_2888_);
lean_dec(v_a_2886_);
lean_dec_ref(v_altLiveVars_2885_);
return v_res_2891_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(lean_object* v_altLiveVars_2892_, lean_object* v_as_2893_, size_t v_sz_2894_, size_t v_i_2895_, lean_object* v_b_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_, lean_object* v___y_2902_){
_start:
{
uint8_t v___x_2904_; 
v___x_2904_ = lean_usize_dec_lt(v_i_2895_, v_sz_2894_);
if (v___x_2904_ == 0)
{
lean_object* v___x_2905_; 
v___x_2905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2905_, 0, v_b_2896_);
return v___x_2905_;
}
else
{
lean_object* v_a_2906_; lean_object* v___x_2907_; 
v_a_2906_ = lean_array_uget_borrowed(v_as_2893_, v_i_2895_);
v___x_2907_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(v_altLiveVars_2892_, v_a_2906_, v_b_2896_, v___y_2897_, v___y_2898_);
if (lean_obj_tag(v___x_2907_) == 0)
{
lean_object* v_a_2908_; lean_object* v___x_2910_; uint8_t v_isShared_2911_; uint8_t v_isSharedCheck_2920_; 
v_a_2908_ = lean_ctor_get(v___x_2907_, 0);
v_isSharedCheck_2920_ = !lean_is_exclusive(v___x_2907_);
if (v_isSharedCheck_2920_ == 0)
{
v___x_2910_ = v___x_2907_;
v_isShared_2911_ = v_isSharedCheck_2920_;
goto v_resetjp_2909_;
}
else
{
lean_inc(v_a_2908_);
lean_dec(v___x_2907_);
v___x_2910_ = lean_box(0);
v_isShared_2911_ = v_isSharedCheck_2920_;
goto v_resetjp_2909_;
}
v_resetjp_2909_:
{
if (lean_obj_tag(v_a_2908_) == 0)
{
lean_object* v_a_2912_; lean_object* v___x_2914_; 
v_a_2912_ = lean_ctor_get(v_a_2908_, 0);
lean_inc(v_a_2912_);
lean_dec_ref_known(v_a_2908_, 1);
if (v_isShared_2911_ == 0)
{
lean_ctor_set(v___x_2910_, 0, v_a_2912_);
v___x_2914_ = v___x_2910_;
goto v_reusejp_2913_;
}
else
{
lean_object* v_reuseFailAlloc_2915_; 
v_reuseFailAlloc_2915_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2915_, 0, v_a_2912_);
v___x_2914_ = v_reuseFailAlloc_2915_;
goto v_reusejp_2913_;
}
v_reusejp_2913_:
{
return v___x_2914_;
}
}
else
{
lean_object* v_a_2916_; size_t v___x_2917_; size_t v___x_2918_; 
lean_del_object(v___x_2910_);
v_a_2916_ = lean_ctor_get(v_a_2908_, 0);
lean_inc(v_a_2916_);
lean_dec_ref_known(v_a_2908_, 1);
v___x_2917_ = ((size_t)1ULL);
v___x_2918_ = lean_usize_add(v_i_2895_, v___x_2917_);
v_i_2895_ = v___x_2918_;
v_b_2896_ = v_a_2916_;
goto _start;
}
}
}
else
{
lean_object* v_a_2921_; lean_object* v___x_2923_; uint8_t v_isShared_2924_; uint8_t v_isSharedCheck_2928_; 
v_a_2921_ = lean_ctor_get(v___x_2907_, 0);
v_isSharedCheck_2928_ = !lean_is_exclusive(v___x_2907_);
if (v_isSharedCheck_2928_ == 0)
{
v___x_2923_ = v___x_2907_;
v_isShared_2924_ = v_isSharedCheck_2928_;
goto v_resetjp_2922_;
}
else
{
lean_inc(v_a_2921_);
lean_dec(v___x_2907_);
v___x_2923_ = lean_box(0);
v_isShared_2924_ = v_isSharedCheck_2928_;
goto v_resetjp_2922_;
}
v_resetjp_2922_:
{
lean_object* v___x_2926_; 
if (v_isShared_2924_ == 0)
{
v___x_2926_ = v___x_2923_;
goto v_reusejp_2925_;
}
else
{
lean_object* v_reuseFailAlloc_2927_; 
v_reuseFailAlloc_2927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2927_, 0, v_a_2921_);
v___x_2926_ = v_reuseFailAlloc_2927_;
goto v_reusejp_2925_;
}
v_reusejp_2925_:
{
return v___x_2926_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1___boxed(lean_object* v_altLiveVars_2929_, lean_object* v_as_2930_, lean_object* v_sz_2931_, lean_object* v_i_2932_, lean_object* v_b_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_, lean_object* v___y_2940_){
_start:
{
size_t v_sz_boxed_2941_; size_t v_i_boxed_2942_; lean_object* v_res_2943_; 
v_sz_boxed_2941_ = lean_unbox_usize(v_sz_2931_);
lean_dec(v_sz_2931_);
v_i_boxed_2942_ = lean_unbox_usize(v_i_2932_);
lean_dec(v_i_2932_);
v_res_2943_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(v_altLiveVars_2929_, v_as_2930_, v_sz_boxed_2941_, v_i_boxed_2942_, v_b_2933_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_);
lean_dec(v___y_2939_);
lean_dec_ref(v___y_2938_);
lean_dec(v___y_2937_);
lean_dec_ref(v___y_2936_);
lean_dec(v___y_2935_);
lean_dec_ref(v___y_2934_);
lean_dec_ref(v_as_2930_);
lean_dec_ref(v_altLiveVars_2929_);
return v_res_2943_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(lean_object* v_as_2944_, size_t v_i_2945_, size_t v_stop_2946_, lean_object* v_b_2947_, lean_object* v___y_2948_){
_start:
{
uint8_t v___x_2950_; 
v___x_2950_ = lean_usize_dec_eq(v_i_2945_, v_stop_2946_);
if (v___x_2950_ == 0)
{
lean_object* v___x_2951_; lean_object* v_fst_2952_; lean_object* v___x_2953_; 
v___x_2951_ = lean_array_uget_borrowed(v_as_2944_, v_i_2945_);
v_fst_2952_ = lean_ctor_get(v___x_2951_, 0);
lean_inc(v_fst_2952_);
v___x_2953_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fst_2952_, v_b_2947_, v___y_2948_);
if (lean_obj_tag(v___x_2953_) == 0)
{
lean_object* v_a_2954_; size_t v___x_2955_; size_t v___x_2956_; 
v_a_2954_ = lean_ctor_get(v___x_2953_, 0);
lean_inc(v_a_2954_);
lean_dec_ref_known(v___x_2953_, 1);
v___x_2955_ = ((size_t)1ULL);
v___x_2956_ = lean_usize_add(v_i_2945_, v___x_2955_);
v_i_2945_ = v___x_2956_;
v_b_2947_ = v_a_2954_;
goto _start;
}
else
{
return v___x_2953_;
}
}
else
{
lean_object* v___x_2958_; 
v___x_2958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2958_, 0, v_b_2947_);
return v___x_2958_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg___boxed(lean_object* v_as_2959_, lean_object* v_i_2960_, lean_object* v_stop_2961_, lean_object* v_b_2962_, lean_object* v___y_2963_, lean_object* v___y_2964_){
_start:
{
size_t v_i_boxed_2965_; size_t v_stop_boxed_2966_; lean_object* v_res_2967_; 
v_i_boxed_2965_ = lean_unbox_usize(v_i_2960_);
lean_dec(v_i_2960_);
v_stop_boxed_2966_ = lean_unbox_usize(v_stop_2961_);
lean_dec(v_stop_2961_);
v_res_2967_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(v_as_2959_, v_i_boxed_2965_, v_stop_boxed_2966_, v_b_2962_, v___y_2963_);
lean_dec_ref(v___y_2963_);
lean_dec_ref(v_as_2959_);
return v_res_2967_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(lean_object* v_as_2968_, size_t v_i_2969_, size_t v_stop_2970_, lean_object* v_b_2971_, lean_object* v___y_2972_){
_start:
{
uint8_t v___x_2974_; 
v___x_2974_ = lean_usize_dec_eq(v_i_2969_, v_stop_2970_);
if (v___x_2974_ == 0)
{
lean_object* v___x_2975_; lean_object* v_fst_2976_; lean_object* v_varMap_2977_; lean_object* v___x_2978_; uint8_t v_isDefiniteRef_2979_; uint8_t v_persistent_2980_; lean_object* v___x_2981_; uint8_t v___y_2983_; 
v___x_2975_ = lean_array_uget_borrowed(v_as_2968_, v_i_2969_);
v_fst_2976_ = lean_ctor_get(v___x_2975_, 0);
v_varMap_2977_ = lean_ctor_get(v___y_2972_, 3);
v___x_2978_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_2977_, v_fst_2976_);
v_isDefiniteRef_2979_ = lean_ctor_get_uint8(v___x_2978_, sizeof(void*)*2 + 1);
v_persistent_2980_ = lean_ctor_get_uint8(v___x_2978_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_2978_);
v___x_2981_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_2979_ == 0)
{
uint8_t v___x_2988_; 
v___x_2988_ = 1;
v___y_2983_ = v___x_2988_;
goto v___jp_2982_;
}
else
{
v___y_2983_ = v___x_2974_;
goto v___jp_2982_;
}
v___jp_2982_:
{
lean_object* v___x_2984_; size_t v___x_2985_; size_t v___x_2986_; 
lean_inc(v_fst_2976_);
v___x_2984_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_2984_, 0, v_fst_2976_);
lean_ctor_set(v___x_2984_, 1, v___x_2981_);
lean_ctor_set(v___x_2984_, 2, v_b_2971_);
lean_ctor_set_uint8(v___x_2984_, sizeof(void*)*3, v___y_2983_);
lean_ctor_set_uint8(v___x_2984_, sizeof(void*)*3 + 1, v_persistent_2980_);
v___x_2985_ = ((size_t)1ULL);
v___x_2986_ = lean_usize_add(v_i_2969_, v___x_2985_);
v_i_2969_ = v___x_2986_;
v_b_2971_ = v___x_2984_;
goto _start;
}
}
else
{
lean_object* v___x_2989_; 
v___x_2989_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2989_, 0, v_b_2971_);
return v___x_2989_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg___boxed(lean_object* v_as_2990_, lean_object* v_i_2991_, lean_object* v_stop_2992_, lean_object* v_b_2993_, lean_object* v___y_2994_, lean_object* v___y_2995_){
_start:
{
size_t v_i_boxed_2996_; size_t v_stop_boxed_2997_; lean_object* v_res_2998_; 
v_i_boxed_2996_ = lean_unbox_usize(v_i_2991_);
lean_dec(v_i_2991_);
v_stop_boxed_2997_ = lean_unbox_usize(v_stop_2992_);
lean_dec(v_stop_2992_);
v_res_2998_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(v_as_2990_, v_i_boxed_2996_, v_stop_boxed_2997_, v_b_2993_, v___y_2994_);
lean_dec_ref(v___y_2994_);
lean_dec_ref(v_as_2990_);
return v_res_2998_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(lean_object* v_altLiveVars_3003_, lean_object* v_k_3004_, lean_object* v_a_3005_, lean_object* v_a_3006_, lean_object* v_a_3007_, lean_object* v_a_3008_, lean_object* v_a_3009_, lean_object* v_a_3010_){
_start:
{
lean_object* v___x_3012_; lean_object* v___x_3013_; lean_object* v_vars_3014_; lean_object* v___x_3015_; lean_object* v_buckets_3016_; size_t v_sz_3017_; size_t v___x_3018_; lean_object* v___y_3020_; lean_object* v___y_3021_; lean_object* v___y_3022_; lean_object* v___x_3027_; 
v___x_3012_ = lean_unsigned_to_nat(0u);
v___x_3013_ = lean_st_ref_get(v_a_3006_);
v_vars_3014_ = lean_ctor_get(v___x_3013_, 0);
lean_inc_ref(v_vars_3014_);
lean_dec(v___x_3013_);
v___x_3015_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__1));
v_buckets_3016_ = lean_ctor_get(v_vars_3014_, 1);
lean_inc_ref(v_buckets_3016_);
lean_dec_ref(v_vars_3014_);
v_sz_3017_ = lean_array_size(v_buckets_3016_);
v___x_3018_ = ((size_t)0ULL);
v___x_3027_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(v_altLiveVars_3003_, v_buckets_3016_, v_sz_3017_, v___x_3018_, v___x_3015_, v_a_3005_, v_a_3006_, v_a_3007_, v_a_3008_, v_a_3009_, v_a_3010_);
lean_dec_ref(v_buckets_3016_);
if (lean_obj_tag(v___x_3027_) == 0)
{
lean_object* v_a_3028_; lean_object* v___x_3030_; uint8_t v_isShared_3031_; uint8_t v_isSharedCheck_3077_; 
v_a_3028_ = lean_ctor_get(v___x_3027_, 0);
v_isSharedCheck_3077_ = !lean_is_exclusive(v___x_3027_);
if (v_isSharedCheck_3077_ == 0)
{
v___x_3030_ = v___x_3027_;
v_isShared_3031_ = v_isSharedCheck_3077_;
goto v_resetjp_3029_;
}
else
{
lean_inc(v_a_3028_);
lean_dec(v___x_3027_);
v___x_3030_ = lean_box(0);
v_isShared_3031_ = v_isSharedCheck_3077_;
goto v_resetjp_3029_;
}
v_resetjp_3029_:
{
lean_object* v_fst_3032_; lean_object* v_snd_3033_; lean_object* v___y_3035_; lean_object* v___y_3036_; lean_object* v___y_3037_; lean_object* v___y_3038_; lean_object* v___y_3039_; lean_object* v___y_3042_; lean_object* v___y_3043_; lean_object* v___y_3044_; lean_object* v___y_3045_; lean_object* v___y_3046_; lean_object* v___x_3048_; lean_object* v___y_3050_; lean_object* v_a_3051_; lean_object* v___y_3057_; lean_object* v___x_3066_; lean_object* v___y_3068_; lean_object* v___y_3069_; uint8_t v___x_3071_; 
v_fst_3032_ = lean_ctor_get(v_a_3028_, 0);
lean_inc(v_fst_3032_);
v_snd_3033_ = lean_ctor_get(v_a_3028_, 1);
lean_inc(v_snd_3033_);
lean_dec(v_a_3028_);
v___x_3048_ = lean_unsigned_to_nat(1u);
v___x_3066_ = lean_array_get_size(v_snd_3033_);
v___x_3071_ = lean_nat_dec_eq(v___x_3066_, v___x_3012_);
if (v___x_3071_ == 0)
{
lean_object* v___x_3072_; lean_object* v___y_3074_; uint8_t v___x_3076_; 
v___x_3072_ = lean_nat_sub(v___x_3066_, v___x_3048_);
v___x_3076_ = lean_nat_dec_le(v___x_3012_, v___x_3072_);
if (v___x_3076_ == 0)
{
lean_inc(v___x_3072_);
v___y_3074_ = v___x_3072_;
goto v___jp_3073_;
}
else
{
v___y_3074_ = v___x_3012_;
goto v___jp_3073_;
}
v___jp_3073_:
{
uint8_t v___x_3075_; 
v___x_3075_ = lean_nat_dec_le(v___y_3074_, v___x_3072_);
if (v___x_3075_ == 0)
{
lean_dec(v___x_3072_);
lean_inc(v___y_3074_);
v___y_3068_ = v___y_3074_;
v___y_3069_ = v___y_3074_;
goto v___jp_3067_;
}
else
{
v___y_3068_ = v___y_3074_;
v___y_3069_ = v___x_3072_;
goto v___jp_3067_;
}
}
}
else
{
v___y_3057_ = v_snd_3033_;
goto v___jp_3056_;
}
v___jp_3034_:
{
lean_object* v___x_3040_; 
v___x_3040_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v___y_3038_, v_fst_3032_, v___y_3035_, v___y_3039_);
lean_dec(v___y_3039_);
lean_dec(v___y_3038_);
v___y_3020_ = v___y_3036_;
v___y_3021_ = v___y_3037_;
v___y_3022_ = v___x_3040_;
goto v___jp_3019_;
}
v___jp_3041_:
{
uint8_t v___x_3047_; 
v___x_3047_ = lean_nat_dec_le(v___y_3046_, v___y_3045_);
if (v___x_3047_ == 0)
{
lean_dec(v___y_3045_);
lean_inc(v___y_3046_);
v___y_3035_ = v___y_3046_;
v___y_3036_ = v___y_3042_;
v___y_3037_ = v___y_3043_;
v___y_3038_ = v___y_3044_;
v___y_3039_ = v___y_3046_;
goto v___jp_3034_;
}
else
{
v___y_3035_ = v___y_3046_;
v___y_3036_ = v___y_3042_;
v___y_3037_ = v___y_3043_;
v___y_3038_ = v___y_3044_;
v___y_3039_ = v___y_3045_;
goto v___jp_3034_;
}
}
v___jp_3049_:
{
lean_object* v___x_3052_; uint8_t v___x_3053_; 
v___x_3052_ = lean_array_get_size(v_fst_3032_);
v___x_3053_ = lean_nat_dec_eq(v___x_3052_, v___x_3012_);
if (v___x_3053_ == 0)
{
lean_object* v___x_3054_; uint8_t v___x_3055_; 
v___x_3054_ = lean_nat_sub(v___x_3052_, v___x_3048_);
v___x_3055_ = lean_nat_dec_le(v___x_3012_, v___x_3054_);
if (v___x_3055_ == 0)
{
lean_inc(v___x_3054_);
v___y_3042_ = v_a_3051_;
v___y_3043_ = v___y_3050_;
v___y_3044_ = v___x_3052_;
v___y_3045_ = v___x_3054_;
v___y_3046_ = v___x_3054_;
goto v___jp_3041_;
}
else
{
v___y_3042_ = v_a_3051_;
v___y_3043_ = v___y_3050_;
v___y_3044_ = v___x_3052_;
v___y_3045_ = v___x_3054_;
v___y_3046_ = v___x_3012_;
goto v___jp_3041_;
}
}
else
{
v___y_3020_ = v_a_3051_;
v___y_3021_ = v___y_3050_;
v___y_3022_ = v_fst_3032_;
goto v___jp_3019_;
}
}
v___jp_3056_:
{
lean_object* v___x_3058_; uint8_t v___x_3059_; 
v___x_3058_ = lean_array_get_size(v___y_3057_);
v___x_3059_ = lean_nat_dec_lt(v___x_3012_, v___x_3058_);
if (v___x_3059_ == 0)
{
lean_object* v___x_3061_; 
lean_dec_ref(v___y_3057_);
lean_inc_ref(v_k_3004_);
if (v_isShared_3031_ == 0)
{
lean_ctor_set(v___x_3030_, 0, v_k_3004_);
v___x_3061_ = v___x_3030_;
goto v_reusejp_3060_;
}
else
{
lean_object* v_reuseFailAlloc_3062_; 
v_reuseFailAlloc_3062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3062_, 0, v_k_3004_);
v___x_3061_ = v_reuseFailAlloc_3062_;
goto v_reusejp_3060_;
}
v_reusejp_3060_:
{
v___y_3050_ = v___x_3061_;
v_a_3051_ = v_k_3004_;
goto v___jp_3049_;
}
}
else
{
size_t v___x_3063_; lean_object* v___x_3064_; 
lean_del_object(v___x_3030_);
v___x_3063_ = lean_usize_of_nat(v___x_3058_);
v___x_3064_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(v___y_3057_, v___x_3018_, v___x_3063_, v_k_3004_, v_a_3005_);
lean_dec_ref(v___y_3057_);
if (lean_obj_tag(v___x_3064_) == 0)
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
lean_dec(v_fst_3032_);
return v___x_3064_;
}
}
}
v___jp_3067_:
{
lean_object* v___x_3070_; 
v___x_3070_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v___x_3066_, v_snd_3033_, v___y_3068_, v___y_3069_);
lean_dec(v___y_3069_);
v___y_3057_ = v___x_3070_;
goto v___jp_3056_;
}
}
}
else
{
lean_object* v_a_3078_; lean_object* v___x_3080_; uint8_t v_isShared_3081_; uint8_t v_isSharedCheck_3085_; 
lean_dec_ref(v_k_3004_);
v_a_3078_ = lean_ctor_get(v___x_3027_, 0);
v_isSharedCheck_3085_ = !lean_is_exclusive(v___x_3027_);
if (v_isSharedCheck_3085_ == 0)
{
v___x_3080_ = v___x_3027_;
v_isShared_3081_ = v_isSharedCheck_3085_;
goto v_resetjp_3079_;
}
else
{
lean_inc(v_a_3078_);
lean_dec(v___x_3027_);
v___x_3080_ = lean_box(0);
v_isShared_3081_ = v_isSharedCheck_3085_;
goto v_resetjp_3079_;
}
v_resetjp_3079_:
{
lean_object* v___x_3083_; 
if (v_isShared_3081_ == 0)
{
v___x_3083_ = v___x_3080_;
goto v_reusejp_3082_;
}
else
{
lean_object* v_reuseFailAlloc_3084_; 
v_reuseFailAlloc_3084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3084_, 0, v_a_3078_);
v___x_3083_ = v_reuseFailAlloc_3084_;
goto v_reusejp_3082_;
}
v_reusejp_3082_:
{
return v___x_3083_;
}
}
}
v___jp_3019_:
{
lean_object* v___x_3023_; uint8_t v___x_3024_; 
v___x_3023_ = lean_array_get_size(v___y_3022_);
v___x_3024_ = lean_nat_dec_lt(v___x_3012_, v___x_3023_);
if (v___x_3024_ == 0)
{
lean_dec_ref(v___y_3022_);
lean_dec_ref(v___y_3020_);
return v___y_3021_;
}
else
{
size_t v___x_3025_; lean_object* v___x_3026_; 
lean_dec_ref(v___y_3021_);
v___x_3025_ = lean_usize_of_nat(v___x_3023_);
v___x_3026_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(v___y_3022_, v___x_3018_, v___x_3025_, v___y_3020_, v_a_3005_);
lean_dec_ref(v___y_3022_);
return v___x_3026_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___boxed(lean_object* v_altLiveVars_3086_, lean_object* v_k_3087_, lean_object* v_a_3088_, lean_object* v_a_3089_, lean_object* v_a_3090_, lean_object* v_a_3091_, lean_object* v_a_3092_, lean_object* v_a_3093_, lean_object* v_a_3094_){
_start:
{
lean_object* v_res_3095_; 
v_res_3095_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(v_altLiveVars_3086_, v_k_3087_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_, v_a_3093_);
lean_dec(v_a_3093_);
lean_dec_ref(v_a_3092_);
lean_dec(v_a_3091_);
lean_dec_ref(v_a_3090_);
lean_dec(v_a_3089_);
lean_dec_ref(v_a_3088_);
lean_dec_ref(v_altLiveVars_3086_);
return v_res_3095_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0(lean_object* v_altLiveVars_3096_, lean_object* v_a_3097_, lean_object* v_a_3098_, lean_object* v___y_3099_, lean_object* v___y_3100_, lean_object* v___y_3101_, lean_object* v___y_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_){
_start:
{
lean_object* v___x_3106_; 
v___x_3106_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(v_altLiveVars_3096_, v_a_3097_, v_a_3098_, v___y_3099_, v___y_3100_);
return v___x_3106_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___boxed(lean_object* v_altLiveVars_3107_, lean_object* v_a_3108_, lean_object* v_a_3109_, lean_object* v___y_3110_, lean_object* v___y_3111_, lean_object* v___y_3112_, lean_object* v___y_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_, lean_object* v___y_3116_){
_start:
{
lean_object* v_res_3117_; 
v_res_3117_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0(v_altLiveVars_3107_, v_a_3108_, v_a_3109_, v___y_3110_, v___y_3111_, v___y_3112_, v___y_3113_, v___y_3114_, v___y_3115_);
lean_dec(v___y_3115_);
lean_dec_ref(v___y_3114_);
lean_dec(v___y_3113_);
lean_dec_ref(v___y_3112_);
lean_dec(v___y_3111_);
lean_dec_ref(v___y_3110_);
lean_dec(v_a_3108_);
lean_dec_ref(v_altLiveVars_3107_);
return v_res_3117_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2(lean_object* v_as_3118_, size_t v_i_3119_, size_t v_stop_3120_, lean_object* v_b_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_, lean_object* v___y_3127_){
_start:
{
lean_object* v___x_3129_; 
v___x_3129_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(v_as_3118_, v_i_3119_, v_stop_3120_, v_b_3121_, v___y_3122_);
return v___x_3129_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___boxed(lean_object* v_as_3130_, lean_object* v_i_3131_, lean_object* v_stop_3132_, lean_object* v_b_3133_, lean_object* v___y_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_, lean_object* v___y_3139_, lean_object* v___y_3140_){
_start:
{
size_t v_i_boxed_3141_; size_t v_stop_boxed_3142_; lean_object* v_res_3143_; 
v_i_boxed_3141_ = lean_unbox_usize(v_i_3131_);
lean_dec(v_i_3131_);
v_stop_boxed_3142_ = lean_unbox_usize(v_stop_3132_);
lean_dec(v_stop_3132_);
v_res_3143_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2(v_as_3130_, v_i_boxed_3141_, v_stop_boxed_3142_, v_b_3133_, v___y_3134_, v___y_3135_, v___y_3136_, v___y_3137_, v___y_3138_, v___y_3139_);
lean_dec(v___y_3139_);
lean_dec_ref(v___y_3138_);
lean_dec(v___y_3137_);
lean_dec_ref(v___y_3136_);
lean_dec(v___y_3135_);
lean_dec_ref(v___y_3134_);
lean_dec_ref(v_as_3130_);
return v_res_3143_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3(lean_object* v_n_3144_, lean_object* v_as_3145_, lean_object* v_lo_3146_, lean_object* v_hi_3147_, lean_object* v_w_3148_, lean_object* v_hlo_3149_, lean_object* v_hhi_3150_){
_start:
{
lean_object* v___x_3151_; 
v___x_3151_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_n_3144_, v_as_3145_, v_lo_3146_, v_hi_3147_);
return v___x_3151_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___boxed(lean_object* v_n_3152_, lean_object* v_as_3153_, lean_object* v_lo_3154_, lean_object* v_hi_3155_, lean_object* v_w_3156_, lean_object* v_hlo_3157_, lean_object* v_hhi_3158_){
_start:
{
lean_object* v_res_3159_; 
v_res_3159_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3(v_n_3152_, v_as_3153_, v_lo_3154_, v_hi_3155_, v_w_3156_, v_hlo_3157_, v_hhi_3158_);
lean_dec(v_hi_3155_);
lean_dec(v_n_3152_);
return v_res_3159_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4(lean_object* v_as_3160_, size_t v_i_3161_, size_t v_stop_3162_, lean_object* v_b_3163_, lean_object* v___y_3164_, lean_object* v___y_3165_, lean_object* v___y_3166_, lean_object* v___y_3167_, lean_object* v___y_3168_, lean_object* v___y_3169_){
_start:
{
lean_object* v___x_3171_; 
v___x_3171_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(v_as_3160_, v_i_3161_, v_stop_3162_, v_b_3163_, v___y_3164_);
return v___x_3171_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___boxed(lean_object* v_as_3172_, lean_object* v_i_3173_, lean_object* v_stop_3174_, lean_object* v_b_3175_, lean_object* v___y_3176_, lean_object* v___y_3177_, lean_object* v___y_3178_, lean_object* v___y_3179_, lean_object* v___y_3180_, lean_object* v___y_3181_, lean_object* v___y_3182_){
_start:
{
size_t v_i_boxed_3183_; size_t v_stop_boxed_3184_; lean_object* v_res_3185_; 
v_i_boxed_3183_ = lean_unbox_usize(v_i_3173_);
lean_dec(v_i_3173_);
v_stop_boxed_3184_ = lean_unbox_usize(v_stop_3174_);
lean_dec(v_stop_3174_);
v_res_3185_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4(v_as_3172_, v_i_boxed_3183_, v_stop_boxed_3184_, v_b_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_, v___y_3181_);
lean_dec(v___y_3181_);
lean_dec_ref(v___y_3180_);
lean_dec(v___y_3179_);
lean_dec_ref(v___y_3178_);
lean_dec(v___y_3177_);
lean_dec_ref(v___y_3176_);
lean_dec_ref(v_as_3172_);
return v_res_3185_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3(lean_object* v_n_3186_, lean_object* v_lo_3187_, lean_object* v_hi_3188_, lean_object* v_hhi_3189_, lean_object* v_pivot_3190_, lean_object* v_as_3191_, lean_object* v_i_3192_, lean_object* v_k_3193_, lean_object* v_ilo_3194_, lean_object* v_ik_3195_, lean_object* v_w_3196_){
_start:
{
lean_object* v___x_3197_; 
v___x_3197_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___redArg(v_hi_3188_, v_pivot_3190_, v_as_3191_, v_i_3192_, v_k_3193_);
return v___x_3197_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___boxed(lean_object* v_n_3198_, lean_object* v_lo_3199_, lean_object* v_hi_3200_, lean_object* v_hhi_3201_, lean_object* v_pivot_3202_, lean_object* v_as_3203_, lean_object* v_i_3204_, lean_object* v_k_3205_, lean_object* v_ilo_3206_, lean_object* v_ik_3207_, lean_object* v_w_3208_){
_start:
{
lean_object* v_res_3209_; 
v_res_3209_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3(v_n_3198_, v_lo_3199_, v_hi_3200_, v_hhi_3201_, v_pivot_3202_, v_as_3203_, v_i_3204_, v_k_3205_, v_ilo_3206_, v_ik_3207_, v_w_3208_);
lean_dec_ref(v_pivot_3202_);
lean_dec(v_hi_3200_);
lean_dec(v_lo_3199_);
lean_dec(v_n_3198_);
return v_res_3209_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(lean_object* v_args_3210_, lean_object* v_x_3211_, lean_object* v_n_3212_, lean_object* v_i_3213_){
_start:
{
lean_object* v_zero_3214_; uint8_t v_isZero_3215_; 
v_zero_3214_ = lean_unsigned_to_nat(0u);
v_isZero_3215_ = lean_nat_dec_eq(v_i_3213_, v_zero_3214_);
if (v_isZero_3215_ == 1)
{
lean_dec(v_i_3213_);
return v_isZero_3215_;
}
else
{
lean_object* v___x_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; uint8_t v___x_3219_; 
v___x_3216_ = lean_box(0);
v___x_3217_ = lean_nat_sub(v_n_3212_, v_i_3213_);
v___x_3218_ = lean_array_get_borrowed(v___x_3216_, v_args_3210_, v___x_3217_);
lean_dec(v___x_3217_);
v___x_3219_ = l_Lean_Compiler_LCNF_instBEqArg_beq___redArg(v___x_3218_, v_x_3211_);
if (v___x_3219_ == 0)
{
lean_object* v_one_3220_; lean_object* v_n_3221_; 
v_one_3220_ = lean_unsigned_to_nat(1u);
v_n_3221_ = lean_nat_sub(v_i_3213_, v_one_3220_);
lean_dec(v_i_3213_);
v_i_3213_ = v_n_3221_;
goto _start;
}
else
{
lean_dec(v_i_3213_);
return v_isZero_3215_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg___boxed(lean_object* v_args_3223_, lean_object* v_x_3224_, lean_object* v_n_3225_, lean_object* v_i_3226_){
_start:
{
uint8_t v_res_3227_; lean_object* v_r_3228_; 
v_res_3227_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(v_args_3223_, v_x_3224_, v_n_3225_, v_i_3226_);
lean_dec(v_n_3225_);
lean_dec(v_x_3224_);
lean_dec_ref(v_args_3223_);
v_r_3228_ = lean_box(v_res_3227_);
return v_r_3228_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(lean_object* v_args_3229_, lean_object* v_i_3230_){
_start:
{
lean_object* v___x_3231_; lean_object* v_x_3232_; uint8_t v___x_3233_; 
v___x_3231_ = lean_box(0);
v_x_3232_ = lean_array_get_borrowed(v___x_3231_, v_args_3229_, v_i_3230_);
lean_inc(v_i_3230_);
v___x_3233_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(v_args_3229_, v_x_3232_, v_i_3230_, v_i_3230_);
lean_dec(v_i_3230_);
return v___x_3233_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc___boxed(lean_object* v_args_3234_, lean_object* v_i_3235_){
_start:
{
uint8_t v_res_3236_; lean_object* v_r_3237_; 
v_res_3236_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(v_args_3234_, v_i_3235_);
lean_dec_ref(v_args_3234_);
v_r_3237_ = lean_box(v_res_3236_);
return v_r_3237_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0(lean_object* v_args_3238_, lean_object* v_x_3239_, lean_object* v_n_3240_, lean_object* v_i_3241_, lean_object* v_a_3242_){
_start:
{
uint8_t v___x_3243_; 
v___x_3243_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(v_args_3238_, v_x_3239_, v_n_3240_, v_i_3241_);
return v___x_3243_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___boxed(lean_object* v_args_3244_, lean_object* v_x_3245_, lean_object* v_n_3246_, lean_object* v_i_3247_, lean_object* v_a_3248_){
_start:
{
uint8_t v_res_3249_; lean_object* v_r_3250_; 
v_res_3249_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0(v_args_3244_, v_x_3245_, v_n_3246_, v_i_3247_, v_a_3248_);
lean_dec(v_n_3246_);
lean_dec(v_x_3245_);
lean_dec_ref(v_args_3244_);
v_r_3250_ = lean_box(v_res_3249_);
return v_r_3250_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(lean_object* v_args_3251_, lean_object* v_arg_3252_, lean_object* v_consumeParamPred_3253_, lean_object* v_n_3254_, lean_object* v_i_3255_){
_start:
{
lean_object* v_zero_3256_; uint8_t v_isZero_3257_; 
v_zero_3256_ = lean_unsigned_to_nat(0u);
v_isZero_3257_ = lean_nat_dec_eq(v_i_3255_, v_zero_3256_);
if (v_isZero_3257_ == 1)
{
uint8_t v___x_3258_; 
lean_dec(v_i_3255_);
lean_dec_ref(v_consumeParamPred_3253_);
v___x_3258_ = 0;
return v___x_3258_;
}
else
{
lean_object* v_one_3259_; lean_object* v_n_3260_; lean_object* v___x_3261_; lean_object* v_arg_x27_3262_; 
v_one_3259_ = lean_unsigned_to_nat(1u);
v_n_3260_ = lean_nat_sub(v_i_3255_, v_one_3259_);
v___x_3261_ = lean_nat_sub(v_n_3254_, v_i_3255_);
lean_dec(v_i_3255_);
v_arg_x27_3262_ = lean_array_fget_borrowed(v_args_3251_, v___x_3261_);
if (lean_obj_tag(v_arg_x27_3262_) == 0)
{
lean_dec(v___x_3261_);
v_i_3255_ = v_n_3260_;
goto _start;
}
else
{
lean_object* v_fvarId_3264_; uint8_t v___x_3265_; 
v_fvarId_3264_ = lean_ctor_get(v_arg_x27_3262_, 0);
v___x_3265_ = l_Lean_instBEqFVarId_beq(v_arg_3252_, v_fvarId_3264_);
if (v___x_3265_ == 0)
{
lean_dec(v___x_3261_);
v_i_3255_ = v_n_3260_;
goto _start;
}
else
{
lean_object* v___x_3267_; uint8_t v___x_3268_; 
lean_inc_ref(v_consumeParamPred_3253_);
v___x_3267_ = lean_apply_1(v_consumeParamPred_3253_, v___x_3261_);
v___x_3268_ = lean_unbox(v___x_3267_);
if (v___x_3268_ == 0)
{
lean_dec(v_n_3260_);
lean_dec_ref(v_consumeParamPred_3253_);
return v___x_3265_;
}
else
{
v_i_3255_ = v_n_3260_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg___boxed(lean_object* v_args_3270_, lean_object* v_arg_3271_, lean_object* v_consumeParamPred_3272_, lean_object* v_n_3273_, lean_object* v_i_3274_){
_start:
{
uint8_t v_res_3275_; lean_object* v_r_3276_; 
v_res_3275_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(v_args_3270_, v_arg_3271_, v_consumeParamPred_3272_, v_n_3273_, v_i_3274_);
lean_dec(v_n_3273_);
lean_dec(v_arg_3271_);
lean_dec_ref(v_args_3270_);
v_r_3276_ = lean_box(v_res_3275_);
return v_r_3276_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(lean_object* v_arg_3277_, lean_object* v_args_3278_, lean_object* v_consumeParamPred_3279_){
_start:
{
lean_object* v___x_3280_; uint8_t v___x_3281_; 
v___x_3280_ = lean_array_get_size(v_args_3278_);
v___x_3281_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(v_args_3278_, v_arg_3277_, v_consumeParamPred_3279_, v___x_3280_, v___x_3280_);
return v___x_3281_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux___boxed(lean_object* v_arg_3282_, lean_object* v_args_3283_, lean_object* v_consumeParamPred_3284_){
_start:
{
uint8_t v_res_3285_; lean_object* v_r_3286_; 
v_res_3285_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(v_arg_3282_, v_args_3283_, v_consumeParamPred_3284_);
lean_dec_ref(v_args_3283_);
lean_dec(v_arg_3282_);
v_r_3286_ = lean_box(v_res_3285_);
return v_r_3286_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0(lean_object* v_args_3287_, lean_object* v_arg_3288_, lean_object* v_consumeParamPred_3289_, lean_object* v_n_3290_, lean_object* v_i_3291_, lean_object* v_a_3292_){
_start:
{
uint8_t v___x_3293_; 
v___x_3293_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(v_args_3287_, v_arg_3288_, v_consumeParamPred_3289_, v_n_3290_, v_i_3291_);
return v___x_3293_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___boxed(lean_object* v_args_3294_, lean_object* v_arg_3295_, lean_object* v_consumeParamPred_3296_, lean_object* v_n_3297_, lean_object* v_i_3298_, lean_object* v_a_3299_){
_start:
{
uint8_t v_res_3300_; lean_object* v_r_3301_; 
v_res_3300_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0(v_args_3294_, v_arg_3295_, v_consumeParamPred_3296_, v_n_3297_, v_i_3298_, v_a_3299_);
lean_dec(v_n_3297_);
lean_dec(v_arg_3295_);
lean_dec_ref(v_args_3294_);
v_r_3301_ = lean_box(v_res_3300_);
return v_r_3301_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3302_; 
v___x_3302_ = l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
return v___x_3302_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0(lean_object* v_ps_3303_, lean_object* v_i_3304_){
_start:
{
lean_object* v___x_3305_; lean_object* v___x_3306_; uint8_t v_borrow_3307_; 
v___x_3305_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0);
v___x_3306_ = lean_array_get_borrowed(v___x_3305_, v_ps_3303_, v_i_3304_);
v_borrow_3307_ = lean_ctor_get_uint8(v___x_3306_, sizeof(void*)*3);
if (v_borrow_3307_ == 0)
{
uint8_t v___x_3308_; 
v___x_3308_ = 1;
return v___x_3308_;
}
else
{
uint8_t v___x_3309_; 
v___x_3309_ = 0;
return v___x_3309_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed(lean_object* v_ps_3310_, lean_object* v_i_3311_){
_start:
{
uint8_t v_res_3312_; lean_object* v_r_3313_; 
v_res_3312_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0(v_ps_3310_, v_i_3311_);
lean_dec(v_i_3311_);
lean_dec_ref(v_ps_3310_);
v_r_3313_ = lean_box(v_res_3312_);
return v_r_3313_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(lean_object* v_arg_3314_, lean_object* v_args_3315_, lean_object* v_ps_3316_){
_start:
{
lean_object* v___f_3317_; uint8_t v___x_3318_; 
v___f_3317_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3317_, 0, v_ps_3316_);
v___x_3318_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(v_arg_3314_, v_args_3315_, v___f_3317_);
return v___x_3318_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___boxed(lean_object* v_arg_3319_, lean_object* v_args_3320_, lean_object* v_ps_3321_){
_start:
{
uint8_t v_res_3322_; lean_object* v_r_3323_; 
v_res_3322_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(v_arg_3319_, v_args_3320_, v_ps_3321_);
lean_dec_ref(v_args_3320_);
lean_dec(v_arg_3319_);
v_r_3323_ = lean_box(v_res_3322_);
return v_r_3323_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(lean_object* v_upperBound_3324_, lean_object* v_args_3325_, lean_object* v_arg_3326_, lean_object* v_consumeParamPred_3327_, lean_object* v_a_3328_, lean_object* v_b_3329_){
_start:
{
lean_object* v_a_3331_; uint8_t v___x_3335_; 
v___x_3335_ = lean_nat_dec_lt(v_a_3328_, v_upperBound_3324_);
if (v___x_3335_ == 0)
{
lean_dec(v_a_3328_);
lean_dec_ref(v_consumeParamPred_3327_);
return v_b_3329_;
}
else
{
lean_object* v___x_3336_; 
v___x_3336_ = lean_array_fget_borrowed(v_args_3325_, v_a_3328_);
if (lean_obj_tag(v___x_3336_) == 1)
{
lean_object* v_fvarId_3337_; uint8_t v___x_3338_; 
v_fvarId_3337_ = lean_ctor_get(v___x_3336_, 0);
v___x_3338_ = l_Lean_instBEqFVarId_beq(v_arg_3326_, v_fvarId_3337_);
if (v___x_3338_ == 0)
{
v_a_3331_ = v_b_3329_;
goto v___jp_3330_;
}
else
{
lean_object* v___x_3339_; uint8_t v___x_3340_; 
lean_inc_ref(v_consumeParamPred_3327_);
lean_inc(v_a_3328_);
v___x_3339_ = lean_apply_1(v_consumeParamPred_3327_, v_a_3328_);
v___x_3340_ = lean_unbox(v___x_3339_);
if (v___x_3340_ == 0)
{
v_a_3331_ = v_b_3329_;
goto v___jp_3330_;
}
else
{
lean_object* v___x_3341_; lean_object* v___x_3342_; 
v___x_3341_ = lean_unsigned_to_nat(1u);
v___x_3342_ = lean_nat_add(v_b_3329_, v___x_3341_);
lean_dec(v_b_3329_);
v_a_3331_ = v___x_3342_;
goto v___jp_3330_;
}
}
}
else
{
v_a_3331_ = v_b_3329_;
goto v___jp_3330_;
}
}
v___jp_3330_:
{
lean_object* v___x_3332_; lean_object* v___x_3333_; 
v___x_3332_ = lean_unsigned_to_nat(1u);
v___x_3333_ = lean_nat_add(v_a_3328_, v___x_3332_);
lean_dec(v_a_3328_);
v_a_3328_ = v___x_3333_;
v_b_3329_ = v_a_3331_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg___boxed(lean_object* v_upperBound_3343_, lean_object* v_args_3344_, lean_object* v_arg_3345_, lean_object* v_consumeParamPred_3346_, lean_object* v_a_3347_, lean_object* v_b_3348_){
_start:
{
lean_object* v_res_3349_; 
v_res_3349_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(v_upperBound_3343_, v_args_3344_, v_arg_3345_, v_consumeParamPred_3346_, v_a_3347_, v_b_3348_);
lean_dec(v_arg_3345_);
lean_dec_ref(v_args_3344_);
lean_dec(v_upperBound_3343_);
return v_res_3349_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(lean_object* v_arg_3350_, lean_object* v_args_3351_, lean_object* v_consumeParamPred_3352_){
_start:
{
lean_object* v_num_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; 
v_num_3353_ = lean_unsigned_to_nat(0u);
v___x_3354_ = lean_array_get_size(v_args_3351_);
v___x_3355_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(v___x_3354_, v_args_3351_, v_arg_3350_, v_consumeParamPred_3352_, v_num_3353_, v_num_3353_);
return v___x_3355_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions___boxed(lean_object* v_arg_3356_, lean_object* v_args_3357_, lean_object* v_consumeParamPred_3358_){
_start:
{
lean_object* v_res_3359_; 
v_res_3359_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(v_arg_3356_, v_args_3357_, v_consumeParamPred_3358_);
lean_dec_ref(v_args_3357_);
lean_dec(v_arg_3356_);
return v_res_3359_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0(lean_object* v_upperBound_3360_, lean_object* v_args_3361_, lean_object* v_arg_3362_, lean_object* v_consumeParamPred_3363_, lean_object* v_inst_3364_, lean_object* v_R_3365_, lean_object* v_a_3366_, lean_object* v_b_3367_, lean_object* v_c_3368_){
_start:
{
lean_object* v___x_3369_; 
v___x_3369_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(v_upperBound_3360_, v_args_3361_, v_arg_3362_, v_consumeParamPred_3363_, v_a_3366_, v_b_3367_);
return v___x_3369_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___boxed(lean_object* v_upperBound_3370_, lean_object* v_args_3371_, lean_object* v_arg_3372_, lean_object* v_consumeParamPred_3373_, lean_object* v_inst_3374_, lean_object* v_R_3375_, lean_object* v_a_3376_, lean_object* v_b_3377_, lean_object* v_c_3378_){
_start:
{
lean_object* v_res_3379_; 
v_res_3379_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0(v_upperBound_3370_, v_args_3371_, v_arg_3372_, v_consumeParamPred_3373_, v_inst_3374_, v_R_3375_, v_a_3376_, v_b_3377_, v_c_3378_);
lean_dec(v_arg_3372_);
lean_dec_ref(v_args_3371_);
lean_dec(v_upperBound_3370_);
return v_res_3379_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(lean_object* v_fvarId_3380_, lean_object* v_b_3381_, uint8_t v___x_3382_, lean_object* v_numIncs_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_){
_start:
{
lean_object* v_a_3392_; lean_object* v___x_3395_; uint8_t v___x_3396_; 
v___x_3395_ = lean_unsigned_to_nat(0u);
v___x_3396_ = lean_nat_dec_eq(v_numIncs_3383_, v___x_3395_);
if (v___x_3396_ == 0)
{
lean_object* v_varMap_3397_; lean_object* v___x_3398_; uint8_t v_isDefiniteRef_3399_; uint8_t v_persistent_3400_; uint8_t v___y_3402_; 
v_varMap_3397_ = lean_ctor_get(v___y_3384_, 3);
v___x_3398_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3397_, v_fvarId_3380_);
v_isDefiniteRef_3399_ = lean_ctor_get_uint8(v___x_3398_, sizeof(void*)*2 + 1);
v_persistent_3400_ = lean_ctor_get_uint8(v___x_3398_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_3398_);
if (v_isDefiniteRef_3399_ == 0)
{
v___y_3402_ = v___x_3382_;
goto v___jp_3401_;
}
else
{
v___y_3402_ = v___x_3396_;
goto v___jp_3401_;
}
v___jp_3401_:
{
lean_object* v___x_3403_; 
v___x_3403_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_3403_, 0, v_fvarId_3380_);
lean_ctor_set(v___x_3403_, 1, v_numIncs_3383_);
lean_ctor_set(v___x_3403_, 2, v_b_3381_);
lean_ctor_set_uint8(v___x_3403_, sizeof(void*)*3, v___y_3402_);
lean_ctor_set_uint8(v___x_3403_, sizeof(void*)*3 + 1, v_persistent_3400_);
v_a_3392_ = v___x_3403_;
goto v___jp_3391_;
}
}
else
{
lean_dec(v_numIncs_3383_);
lean_dec(v_fvarId_3380_);
v_a_3392_ = v_b_3381_;
goto v___jp_3391_;
}
v___jp_3391_:
{
lean_object* v___x_3393_; lean_object* v___x_3394_; 
v___x_3393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3393_, 0, v_a_3392_);
v___x_3394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3394_, 0, v___x_3393_);
return v___x_3394_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0___boxed(lean_object* v_fvarId_3404_, lean_object* v_b_3405_, lean_object* v___x_3406_, lean_object* v_numIncs_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_){
_start:
{
uint8_t v___x_7166__boxed_3415_; lean_object* v_res_3416_; 
v___x_7166__boxed_3415_ = lean_unbox(v___x_3406_);
v_res_3416_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(v_fvarId_3404_, v_b_3405_, v___x_7166__boxed_3415_, v_numIncs_3407_, v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_);
lean_dec(v___y_3413_);
lean_dec_ref(v___y_3412_);
lean_dec(v___y_3411_);
lean_dec_ref(v___y_3410_);
lean_dec(v___y_3409_);
lean_dec_ref(v___y_3408_);
return v_res_3416_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(lean_object* v_upperBound_3417_, lean_object* v_args_3418_, lean_object* v_consumeParamPred_3419_, lean_object* v_a_3420_, lean_object* v_b_3421_, lean_object* v___y_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_){
_start:
{
lean_object* v_a_3430_; lean_object* v___y_3435_; uint8_t v___x_3454_; 
v___x_3454_ = lean_nat_dec_lt(v_a_3420_, v_upperBound_3417_);
if (v___x_3454_ == 0)
{
lean_object* v___x_3455_; 
lean_dec(v_a_3420_);
lean_dec_ref(v_consumeParamPred_3419_);
v___x_3455_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3455_, 0, v_b_3421_);
return v___x_3455_;
}
else
{
lean_object* v___x_3456_; 
v___x_3456_ = lean_array_fget_borrowed(v_args_3418_, v_a_3420_);
if (lean_obj_tag(v___x_3456_) == 1)
{
lean_object* v_fvarId_3457_; lean_object* v_varMap_3458_; lean_object* v___x_3459_; uint8_t v_isPossibleRef_3460_; 
v_fvarId_3457_ = lean_ctor_get(v___x_3456_, 0);
v_varMap_3458_ = lean_ctor_get(v___y_3422_, 3);
v___x_3459_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3458_, v_fvarId_3457_);
v_isPossibleRef_3460_ = lean_ctor_get_uint8(v___x_3459_, sizeof(void*)*2);
lean_dec_ref(v___x_3459_);
if (v_isPossibleRef_3460_ == 0)
{
v_a_3430_ = v_b_3421_;
goto v___jp_3429_;
}
else
{
uint8_t v___x_3461_; 
lean_inc(v_a_3420_);
v___x_3461_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(v_args_3418_, v_a_3420_);
if (v___x_3461_ == 0)
{
v_a_3430_ = v_b_3421_;
goto v___jp_3429_;
}
else
{
lean_object* v___x_3462_; lean_object* v___x_3463_; lean_object* v_vars_3464_; uint8_t v___x_3465_; lean_object* v___x_3466_; 
lean_inc_ref(v_consumeParamPred_3419_);
v___x_3462_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(v_fvarId_3457_, v_args_3418_, v_consumeParamPred_3419_);
v___x_3463_ = lean_st_ref_get(v___y_3423_);
v_vars_3464_ = lean_ctor_get(v___x_3463_, 0);
lean_inc_ref(v_vars_3464_);
lean_dec(v___x_3463_);
v___x_3465_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_3464_, v_fvarId_3457_);
lean_dec_ref(v_vars_3464_);
v___x_3466_ = lean_st_ref_get(v___y_3423_);
if (v___x_3465_ == 0)
{
lean_object* v_borrows_3469_; uint8_t v___x_3470_; 
v_borrows_3469_ = lean_ctor_get(v___x_3466_, 1);
lean_inc_ref(v_borrows_3469_);
lean_dec(v___x_3466_);
v___x_3470_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_3469_, v_fvarId_3457_);
lean_dec_ref(v_borrows_3469_);
if (v___x_3470_ == 0)
{
uint8_t v___x_3471_; 
lean_inc_ref(v_consumeParamPred_3419_);
v___x_3471_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(v_fvarId_3457_, v_args_3418_, v_consumeParamPred_3419_);
if (v___x_3471_ == 0)
{
lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; 
v___x_3472_ = lean_unsigned_to_nat(1u);
v___x_3473_ = lean_nat_sub(v___x_3462_, v___x_3472_);
lean_dec(v___x_3462_);
lean_inc(v_fvarId_3457_);
v___x_3474_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(v_fvarId_3457_, v_b_3421_, v___x_3454_, v___x_3473_, v___y_3422_, v___y_3423_, v___y_3424_, v___y_3425_, v___y_3426_, v___y_3427_);
v___y_3435_ = v___x_3474_;
goto v___jp_3434_;
}
else
{
goto v___jp_3467_;
}
}
else
{
goto v___jp_3467_;
}
}
else
{
lean_dec(v___x_3466_);
goto v___jp_3467_;
}
v___jp_3467_:
{
lean_object* v___x_3468_; 
lean_inc(v_fvarId_3457_);
v___x_3468_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(v_fvarId_3457_, v_b_3421_, v___x_3454_, v___x_3462_, v___y_3422_, v___y_3423_, v___y_3424_, v___y_3425_, v___y_3426_, v___y_3427_);
v___y_3435_ = v___x_3468_;
goto v___jp_3434_;
}
}
}
}
else
{
v_a_3430_ = v_b_3421_;
goto v___jp_3429_;
}
}
v___jp_3429_:
{
lean_object* v___x_3431_; lean_object* v___x_3432_; 
v___x_3431_ = lean_unsigned_to_nat(1u);
v___x_3432_ = lean_nat_add(v_a_3420_, v___x_3431_);
lean_dec(v_a_3420_);
v_a_3420_ = v___x_3432_;
v_b_3421_ = v_a_3430_;
goto _start;
}
v___jp_3434_:
{
if (lean_obj_tag(v___y_3435_) == 0)
{
lean_object* v_a_3436_; lean_object* v___x_3438_; uint8_t v_isShared_3439_; uint8_t v_isSharedCheck_3445_; 
v_a_3436_ = lean_ctor_get(v___y_3435_, 0);
v_isSharedCheck_3445_ = !lean_is_exclusive(v___y_3435_);
if (v_isSharedCheck_3445_ == 0)
{
v___x_3438_ = v___y_3435_;
v_isShared_3439_ = v_isSharedCheck_3445_;
goto v_resetjp_3437_;
}
else
{
lean_inc(v_a_3436_);
lean_dec(v___y_3435_);
v___x_3438_ = lean_box(0);
v_isShared_3439_ = v_isSharedCheck_3445_;
goto v_resetjp_3437_;
}
v_resetjp_3437_:
{
if (lean_obj_tag(v_a_3436_) == 0)
{
lean_object* v_a_3440_; lean_object* v___x_3442_; 
lean_dec(v_a_3420_);
lean_dec_ref(v_consumeParamPred_3419_);
v_a_3440_ = lean_ctor_get(v_a_3436_, 0);
lean_inc(v_a_3440_);
lean_dec_ref_known(v_a_3436_, 1);
if (v_isShared_3439_ == 0)
{
lean_ctor_set(v___x_3438_, 0, v_a_3440_);
v___x_3442_ = v___x_3438_;
goto v_reusejp_3441_;
}
else
{
lean_object* v_reuseFailAlloc_3443_; 
v_reuseFailAlloc_3443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3443_, 0, v_a_3440_);
v___x_3442_ = v_reuseFailAlloc_3443_;
goto v_reusejp_3441_;
}
v_reusejp_3441_:
{
return v___x_3442_;
}
}
else
{
lean_object* v_a_3444_; 
lean_del_object(v___x_3438_);
v_a_3444_ = lean_ctor_get(v_a_3436_, 0);
lean_inc(v_a_3444_);
lean_dec_ref_known(v_a_3436_, 1);
v_a_3430_ = v_a_3444_;
goto v___jp_3429_;
}
}
}
else
{
lean_object* v_a_3446_; lean_object* v___x_3448_; uint8_t v_isShared_3449_; uint8_t v_isSharedCheck_3453_; 
lean_dec(v_a_3420_);
lean_dec_ref(v_consumeParamPred_3419_);
v_a_3446_ = lean_ctor_get(v___y_3435_, 0);
v_isSharedCheck_3453_ = !lean_is_exclusive(v___y_3435_);
if (v_isSharedCheck_3453_ == 0)
{
v___x_3448_ = v___y_3435_;
v_isShared_3449_ = v_isSharedCheck_3453_;
goto v_resetjp_3447_;
}
else
{
lean_inc(v_a_3446_);
lean_dec(v___y_3435_);
v___x_3448_ = lean_box(0);
v_isShared_3449_ = v_isSharedCheck_3453_;
goto v_resetjp_3447_;
}
v_resetjp_3447_:
{
lean_object* v___x_3451_; 
if (v_isShared_3449_ == 0)
{
v___x_3451_ = v___x_3448_;
goto v_reusejp_3450_;
}
else
{
lean_object* v_reuseFailAlloc_3452_; 
v_reuseFailAlloc_3452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3452_, 0, v_a_3446_);
v___x_3451_ = v_reuseFailAlloc_3452_;
goto v_reusejp_3450_;
}
v_reusejp_3450_:
{
return v___x_3451_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___boxed(lean_object* v_upperBound_3475_, lean_object* v_args_3476_, lean_object* v_consumeParamPred_3477_, lean_object* v_a_3478_, lean_object* v_b_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_){
_start:
{
lean_object* v_res_3487_; 
v_res_3487_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(v_upperBound_3475_, v_args_3476_, v_consumeParamPred_3477_, v_a_3478_, v_b_3479_, v___y_3480_, v___y_3481_, v___y_3482_, v___y_3483_, v___y_3484_, v___y_3485_);
lean_dec(v___y_3485_);
lean_dec_ref(v___y_3484_);
lean_dec(v___y_3483_);
lean_dec_ref(v___y_3482_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3480_);
lean_dec_ref(v_args_3476_);
lean_dec(v_upperBound_3475_);
return v_res_3487_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(lean_object* v_args_3488_, lean_object* v_consumeParamPred_3489_, lean_object* v_k_3490_, lean_object* v_a_3491_, lean_object* v_a_3492_, lean_object* v_a_3493_, lean_object* v_a_3494_, lean_object* v_a_3495_, lean_object* v_a_3496_){
_start:
{
lean_object* v___x_3498_; lean_object* v___x_3499_; lean_object* v___x_3500_; 
v___x_3498_ = lean_unsigned_to_nat(0u);
v___x_3499_ = lean_array_get_size(v_args_3488_);
v___x_3500_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(v___x_3499_, v_args_3488_, v_consumeParamPred_3489_, v___x_3498_, v_k_3490_, v_a_3491_, v_a_3492_, v_a_3493_, v_a_3494_, v_a_3495_, v_a_3496_);
return v___x_3500_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux___boxed(lean_object* v_args_3501_, lean_object* v_consumeParamPred_3502_, lean_object* v_k_3503_, lean_object* v_a_3504_, lean_object* v_a_3505_, lean_object* v_a_3506_, lean_object* v_a_3507_, lean_object* v_a_3508_, lean_object* v_a_3509_, lean_object* v_a_3510_){
_start:
{
lean_object* v_res_3511_; 
v_res_3511_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(v_args_3501_, v_consumeParamPred_3502_, v_k_3503_, v_a_3504_, v_a_3505_, v_a_3506_, v_a_3507_, v_a_3508_, v_a_3509_);
lean_dec(v_a_3509_);
lean_dec_ref(v_a_3508_);
lean_dec(v_a_3507_);
lean_dec_ref(v_a_3506_);
lean_dec(v_a_3505_);
lean_dec_ref(v_a_3504_);
lean_dec_ref(v_args_3501_);
return v_res_3511_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0(lean_object* v_upperBound_3512_, lean_object* v_args_3513_, lean_object* v_consumeParamPred_3514_, lean_object* v_inst_3515_, lean_object* v_R_3516_, lean_object* v_a_3517_, lean_object* v_b_3518_, lean_object* v_c_3519_, lean_object* v___y_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_, lean_object* v___y_3524_, lean_object* v___y_3525_){
_start:
{
lean_object* v___x_3527_; 
v___x_3527_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(v_upperBound_3512_, v_args_3513_, v_consumeParamPred_3514_, v_a_3517_, v_b_3518_, v___y_3520_, v___y_3521_, v___y_3522_, v___y_3523_, v___y_3524_, v___y_3525_);
return v___x_3527_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___boxed(lean_object* v_upperBound_3528_, lean_object* v_args_3529_, lean_object* v_consumeParamPred_3530_, lean_object* v_inst_3531_, lean_object* v_R_3532_, lean_object* v_a_3533_, lean_object* v_b_3534_, lean_object* v_c_3535_, lean_object* v___y_3536_, lean_object* v___y_3537_, lean_object* v___y_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_, lean_object* v___y_3542_){
_start:
{
lean_object* v_res_3543_; 
v_res_3543_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0(v_upperBound_3528_, v_args_3529_, v_consumeParamPred_3530_, v_inst_3531_, v_R_3532_, v_a_3533_, v_b_3534_, v_c_3535_, v___y_3536_, v___y_3537_, v___y_3538_, v___y_3539_, v___y_3540_, v___y_3541_);
lean_dec(v___y_3541_);
lean_dec_ref(v___y_3540_);
lean_dec(v___y_3539_);
lean_dec_ref(v___y_3538_);
lean_dec(v___y_3537_);
lean_dec_ref(v___y_3536_);
lean_dec_ref(v_args_3529_);
lean_dec(v_upperBound_3528_);
return v_res_3543_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(lean_object* v_args_3544_, lean_object* v_ps_3545_, lean_object* v_k_3546_, lean_object* v_a_3547_, lean_object* v_a_3548_, lean_object* v_a_3549_, lean_object* v_a_3550_, lean_object* v_a_3551_, lean_object* v_a_3552_){
_start:
{
lean_object* v___f_3554_; lean_object* v___x_3555_; 
v___f_3554_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3554_, 0, v_ps_3545_);
v___x_3555_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(v_args_3544_, v___f_3554_, v_k_3546_, v_a_3547_, v_a_3548_, v_a_3549_, v_a_3550_, v_a_3551_, v_a_3552_);
return v___x_3555_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore___boxed(lean_object* v_args_3556_, lean_object* v_ps_3557_, lean_object* v_k_3558_, lean_object* v_a_3559_, lean_object* v_a_3560_, lean_object* v_a_3561_, lean_object* v_a_3562_, lean_object* v_a_3563_, lean_object* v_a_3564_, lean_object* v_a_3565_){
_start:
{
lean_object* v_res_3566_; 
v_res_3566_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_3556_, v_ps_3557_, v_k_3558_, v_a_3559_, v_a_3560_, v_a_3561_, v_a_3562_, v_a_3563_, v_a_3564_);
lean_dec(v_a_3564_);
lean_dec_ref(v_a_3563_);
lean_dec(v_a_3562_);
lean_dec_ref(v_a_3561_);
lean_dec(v_a_3560_);
lean_dec_ref(v_a_3559_);
lean_dec_ref(v_args_3556_);
return v_res_3566_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0(lean_object* v_x_3567_){
_start:
{
uint8_t v___x_3568_; 
v___x_3568_ = 1;
return v___x_3568_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0___boxed(lean_object* v_x_3569_){
_start:
{
uint8_t v_res_3570_; lean_object* v_r_3571_; 
v_res_3570_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0(v_x_3569_);
lean_dec(v_x_3569_);
v_r_3571_ = lean_box(v_res_3570_);
return v_r_3571_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(lean_object* v_args_3573_, lean_object* v_k_3574_, lean_object* v_a_3575_, lean_object* v_a_3576_, lean_object* v_a_3577_, lean_object* v_a_3578_, lean_object* v_a_3579_, lean_object* v_a_3580_){
_start:
{
lean_object* v___f_3582_; lean_object* v___x_3583_; 
v___f_3582_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___closed__0));
v___x_3583_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(v_args_3573_, v___f_3582_, v_k_3574_, v_a_3575_, v_a_3576_, v_a_3577_, v_a_3578_, v_a_3579_, v_a_3580_);
return v___x_3583_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___boxed(lean_object* v_args_3584_, lean_object* v_k_3585_, lean_object* v_a_3586_, lean_object* v_a_3587_, lean_object* v_a_3588_, lean_object* v_a_3589_, lean_object* v_a_3590_, lean_object* v_a_3591_, lean_object* v_a_3592_){
_start:
{
lean_object* v_res_3593_; 
v_res_3593_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_3584_, v_k_3585_, v_a_3586_, v_a_3587_, v_a_3588_, v_a_3589_, v_a_3590_, v_a_3591_);
lean_dec(v_a_3591_);
lean_dec_ref(v_a_3590_);
lean_dec(v_a_3589_);
lean_dec_ref(v_a_3588_);
lean_dec(v_a_3587_);
lean_dec_ref(v_a_3586_);
lean_dec_ref(v_args_3584_);
return v_res_3593_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(lean_object* v_upperBound_3594_, lean_object* v_args_3595_, lean_object* v_ps_3596_, lean_object* v_a_3597_, lean_object* v_b_3598_, lean_object* v___y_3599_, lean_object* v___y_3600_){
_start:
{
lean_object* v_a_3603_; uint8_t v___x_3607_; 
v___x_3607_ = lean_nat_dec_lt(v_a_3597_, v_upperBound_3594_);
if (v___x_3607_ == 0)
{
lean_object* v___x_3608_; 
lean_dec(v_a_3597_);
lean_dec_ref(v_ps_3596_);
v___x_3608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3608_, 0, v_b_3598_);
return v___x_3608_;
}
else
{
lean_object* v___x_3609_; 
v___x_3609_ = lean_array_fget_borrowed(v_args_3595_, v_a_3597_);
if (lean_obj_tag(v___x_3609_) == 0)
{
v_a_3603_ = v_b_3598_;
goto v___jp_3602_;
}
else
{
lean_object* v_fvarId_3610_; lean_object* v_varMap_3611_; lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v_vars_3614_; uint8_t v___x_3615_; lean_object* v___x_3616_; uint8_t v_isPossibleRef_3617_; 
v_fvarId_3610_ = lean_ctor_get(v___x_3609_, 0);
v_varMap_3611_ = lean_ctor_get(v___y_3599_, 3);
v___x_3612_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3611_, v_fvarId_3610_);
v___x_3613_ = lean_st_ref_get(v___y_3600_);
v_vars_3614_ = lean_ctor_get(v___x_3613_, 0);
lean_inc_ref(v_vars_3614_);
lean_dec(v___x_3613_);
v___x_3615_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_3614_, v_fvarId_3610_);
lean_dec_ref(v_vars_3614_);
v___x_3616_ = lean_st_ref_get(v___y_3600_);
v_isPossibleRef_3617_ = lean_ctor_get_uint8(v___x_3612_, sizeof(void*)*2);
lean_dec_ref(v___x_3612_);
if (v_isPossibleRef_3617_ == 0)
{
lean_dec(v___x_3616_);
v_a_3603_ = v_b_3598_;
goto v___jp_3602_;
}
else
{
uint8_t v___x_3618_; 
lean_inc(v_a_3597_);
v___x_3618_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(v_args_3595_, v_a_3597_);
if (v___x_3618_ == 0)
{
lean_dec(v___x_3616_);
v_a_3603_ = v_b_3598_;
goto v___jp_3602_;
}
else
{
uint8_t v___x_3619_; 
lean_inc_ref(v_ps_3596_);
v___x_3619_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(v_fvarId_3610_, v_args_3595_, v_ps_3596_);
if (v___x_3619_ == 0)
{
lean_dec(v___x_3616_);
v_a_3603_ = v_b_3598_;
goto v___jp_3602_;
}
else
{
if (v___x_3615_ == 0)
{
lean_object* v_borrows_3620_; uint8_t v___x_3621_; 
v_borrows_3620_ = lean_ctor_get(v___x_3616_, 1);
lean_inc_ref(v_borrows_3620_);
lean_dec(v___x_3616_);
v___x_3621_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_3620_, v_fvarId_3610_);
lean_dec_ref(v_borrows_3620_);
if (v___x_3621_ == 0)
{
lean_object* v___x_3622_; 
lean_inc(v_fvarId_3610_);
v___x_3622_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_3610_, v_b_3598_, v___y_3599_);
if (lean_obj_tag(v___x_3622_) == 0)
{
lean_object* v_a_3623_; 
v_a_3623_ = lean_ctor_get(v___x_3622_, 0);
lean_inc(v_a_3623_);
lean_dec_ref_known(v___x_3622_, 1);
v_a_3603_ = v_a_3623_;
goto v___jp_3602_;
}
else
{
lean_dec(v_a_3597_);
lean_dec_ref(v_ps_3596_);
return v___x_3622_;
}
}
else
{
v_a_3603_ = v_b_3598_;
goto v___jp_3602_;
}
}
else
{
lean_dec(v___x_3616_);
v_a_3603_ = v_b_3598_;
goto v___jp_3602_;
}
}
}
}
}
}
v___jp_3602_:
{
lean_object* v___x_3604_; lean_object* v___x_3605_; 
v___x_3604_ = lean_unsigned_to_nat(1u);
v___x_3605_ = lean_nat_add(v_a_3597_, v___x_3604_);
lean_dec(v_a_3597_);
v_a_3597_ = v___x_3605_;
v_b_3598_ = v_a_3603_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg___boxed(lean_object* v_upperBound_3624_, lean_object* v_args_3625_, lean_object* v_ps_3626_, lean_object* v_a_3627_, lean_object* v_b_3628_, lean_object* v___y_3629_, lean_object* v___y_3630_, lean_object* v___y_3631_){
_start:
{
lean_object* v_res_3632_; 
v_res_3632_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(v_upperBound_3624_, v_args_3625_, v_ps_3626_, v_a_3627_, v_b_3628_, v___y_3629_, v___y_3630_);
lean_dec(v___y_3630_);
lean_dec_ref(v___y_3629_);
lean_dec_ref(v_args_3625_);
lean_dec(v_upperBound_3624_);
return v_res_3632_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(lean_object* v_args_3633_, lean_object* v_ps_3634_, lean_object* v_k_3635_, lean_object* v_a_3636_, lean_object* v_a_3637_, lean_object* v_a_3638_, lean_object* v_a_3639_, lean_object* v_a_3640_, lean_object* v_a_3641_){
_start:
{
lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; 
v___x_3643_ = lean_unsigned_to_nat(0u);
v___x_3644_ = lean_array_get_size(v_args_3633_);
v___x_3645_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(v___x_3644_, v_args_3633_, v_ps_3634_, v___x_3643_, v_k_3635_, v_a_3636_, v_a_3637_);
return v___x_3645_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp___boxed(lean_object* v_args_3646_, lean_object* v_ps_3647_, lean_object* v_k_3648_, lean_object* v_a_3649_, lean_object* v_a_3650_, lean_object* v_a_3651_, lean_object* v_a_3652_, lean_object* v_a_3653_, lean_object* v_a_3654_, lean_object* v_a_3655_){
_start:
{
lean_object* v_res_3656_; 
v_res_3656_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(v_args_3646_, v_ps_3647_, v_k_3648_, v_a_3649_, v_a_3650_, v_a_3651_, v_a_3652_, v_a_3653_, v_a_3654_);
lean_dec(v_a_3654_);
lean_dec_ref(v_a_3653_);
lean_dec(v_a_3652_);
lean_dec_ref(v_a_3651_);
lean_dec(v_a_3650_);
lean_dec_ref(v_a_3649_);
lean_dec_ref(v_args_3646_);
return v_res_3656_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0(lean_object* v_upperBound_3657_, lean_object* v_args_3658_, lean_object* v_ps_3659_, lean_object* v_inst_3660_, lean_object* v_R_3661_, lean_object* v_a_3662_, lean_object* v_b_3663_, lean_object* v_c_3664_, lean_object* v___y_3665_, lean_object* v___y_3666_, lean_object* v___y_3667_, lean_object* v___y_3668_, lean_object* v___y_3669_, lean_object* v___y_3670_){
_start:
{
lean_object* v___x_3672_; 
v___x_3672_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(v_upperBound_3657_, v_args_3658_, v_ps_3659_, v_a_3662_, v_b_3663_, v___y_3665_, v___y_3666_);
return v___x_3672_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___boxed(lean_object* v_upperBound_3673_, lean_object* v_args_3674_, lean_object* v_ps_3675_, lean_object* v_inst_3676_, lean_object* v_R_3677_, lean_object* v_a_3678_, lean_object* v_b_3679_, lean_object* v_c_3680_, lean_object* v___y_3681_, lean_object* v___y_3682_, lean_object* v___y_3683_, lean_object* v___y_3684_, lean_object* v___y_3685_, lean_object* v___y_3686_, lean_object* v___y_3687_){
_start:
{
lean_object* v_res_3688_; 
v_res_3688_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0(v_upperBound_3673_, v_args_3674_, v_ps_3675_, v_inst_3676_, v_R_3677_, v_a_3678_, v_b_3679_, v_c_3680_, v___y_3681_, v___y_3682_, v___y_3683_, v___y_3684_, v___y_3685_, v___y_3686_);
lean_dec(v___y_3686_);
lean_dec_ref(v___y_3685_);
lean_dec(v___y_3684_);
lean_dec_ref(v___y_3683_);
lean_dec(v___y_3682_);
lean_dec_ref(v___y_3681_);
lean_dec_ref(v_args_3674_);
lean_dec(v_upperBound_3673_);
return v_res_3688_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(lean_object* v_fvarId_3689_, lean_object* v_k_3690_, lean_object* v_a_3691_, lean_object* v_a_3692_){
_start:
{
lean_object* v_varMap_3694_; lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v_borrows_3697_; uint8_t v___x_3698_; lean_object* v___x_3699_; uint8_t v_isPossibleRef_3700_; 
v_varMap_3694_ = lean_ctor_get(v_a_3691_, 3);
v___x_3695_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3694_, v_fvarId_3689_);
v___x_3696_ = lean_st_ref_get(v_a_3692_);
v_borrows_3697_ = lean_ctor_get(v___x_3696_, 1);
lean_inc_ref(v_borrows_3697_);
lean_dec(v___x_3696_);
v___x_3698_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_3697_, v_fvarId_3689_);
lean_dec_ref(v_borrows_3697_);
v___x_3699_ = lean_st_ref_get(v_a_3692_);
v_isPossibleRef_3700_ = lean_ctor_get_uint8(v___x_3695_, sizeof(void*)*2);
lean_dec_ref(v___x_3695_);
if (v_isPossibleRef_3700_ == 0)
{
lean_object* v___x_3701_; 
lean_dec(v___x_3699_);
lean_dec(v_fvarId_3689_);
v___x_3701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3701_, 0, v_k_3690_);
return v___x_3701_;
}
else
{
if (v___x_3698_ == 0)
{
lean_object* v_vars_3702_; uint8_t v___x_3703_; 
v_vars_3702_ = lean_ctor_get(v___x_3699_, 0);
lean_inc_ref(v_vars_3702_);
lean_dec(v___x_3699_);
v___x_3703_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_3702_, v_fvarId_3689_);
lean_dec_ref(v_vars_3702_);
if (v___x_3703_ == 0)
{
lean_object* v___x_3704_; 
v___x_3704_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_3689_, v_k_3690_, v_a_3691_);
return v___x_3704_;
}
else
{
lean_object* v___x_3705_; 
lean_dec(v_fvarId_3689_);
v___x_3705_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3705_, 0, v_k_3690_);
return v___x_3705_;
}
}
else
{
lean_object* v___x_3706_; 
lean_dec(v___x_3699_);
lean_dec(v_fvarId_3689_);
v___x_3706_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3706_, 0, v_k_3690_);
return v___x_3706_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg___boxed(lean_object* v_fvarId_3707_, lean_object* v_k_3708_, lean_object* v_a_3709_, lean_object* v_a_3710_, lean_object* v_a_3711_){
_start:
{
lean_object* v_res_3712_; 
v_res_3712_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3707_, v_k_3708_, v_a_3709_, v_a_3710_);
lean_dec(v_a_3710_);
lean_dec_ref(v_a_3709_);
return v_res_3712_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded(lean_object* v_fvarId_3713_, lean_object* v_k_3714_, lean_object* v_a_3715_, lean_object* v_a_3716_, lean_object* v_a_3717_, lean_object* v_a_3718_, lean_object* v_a_3719_, lean_object* v_a_3720_){
_start:
{
lean_object* v___x_3722_; 
v___x_3722_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3713_, v_k_3714_, v_a_3715_, v_a_3716_);
return v___x_3722_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___boxed(lean_object* v_fvarId_3723_, lean_object* v_k_3724_, lean_object* v_a_3725_, lean_object* v_a_3726_, lean_object* v_a_3727_, lean_object* v_a_3728_, lean_object* v_a_3729_, lean_object* v_a_3730_, lean_object* v_a_3731_){
_start:
{
lean_object* v_res_3732_; 
v_res_3732_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded(v_fvarId_3723_, v_k_3724_, v_a_3725_, v_a_3726_, v_a_3727_, v_a_3728_, v_a_3729_, v_a_3730_);
lean_dec(v_a_3730_);
lean_dec_ref(v_a_3729_);
lean_dec(v_a_3728_);
lean_dec_ref(v_a_3727_);
lean_dec(v_a_3726_);
lean_dec_ref(v_a_3725_);
return v_res_3732_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(lean_object* v_a_3733_, lean_object* v_x_3734_){
_start:
{
if (lean_obj_tag(v_x_3734_) == 0)
{
return v_x_3734_;
}
else
{
lean_object* v_key_3735_; lean_object* v_value_3736_; lean_object* v_tail_3737_; lean_object* v___x_3739_; uint8_t v_isShared_3740_; uint8_t v_isSharedCheck_3746_; 
v_key_3735_ = lean_ctor_get(v_x_3734_, 0);
v_value_3736_ = lean_ctor_get(v_x_3734_, 1);
v_tail_3737_ = lean_ctor_get(v_x_3734_, 2);
v_isSharedCheck_3746_ = !lean_is_exclusive(v_x_3734_);
if (v_isSharedCheck_3746_ == 0)
{
v___x_3739_ = v_x_3734_;
v_isShared_3740_ = v_isSharedCheck_3746_;
goto v_resetjp_3738_;
}
else
{
lean_inc(v_tail_3737_);
lean_inc(v_value_3736_);
lean_inc(v_key_3735_);
lean_dec(v_x_3734_);
v___x_3739_ = lean_box(0);
v_isShared_3740_ = v_isSharedCheck_3746_;
goto v_resetjp_3738_;
}
v_resetjp_3738_:
{
uint8_t v___x_3741_; 
v___x_3741_ = l_Lean_instBEqFVarId_beq(v_key_3735_, v_a_3733_);
if (v___x_3741_ == 0)
{
lean_object* v___x_3742_; lean_object* v___x_3744_; 
v___x_3742_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3733_, v_tail_3737_);
if (v_isShared_3740_ == 0)
{
lean_ctor_set(v___x_3739_, 2, v___x_3742_);
v___x_3744_ = v___x_3739_;
goto v_reusejp_3743_;
}
else
{
lean_object* v_reuseFailAlloc_3745_; 
v_reuseFailAlloc_3745_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3745_, 0, v_key_3735_);
lean_ctor_set(v_reuseFailAlloc_3745_, 1, v_value_3736_);
lean_ctor_set(v_reuseFailAlloc_3745_, 2, v___x_3742_);
v___x_3744_ = v_reuseFailAlloc_3745_;
goto v_reusejp_3743_;
}
v_reusejp_3743_:
{
return v___x_3744_;
}
}
else
{
lean_del_object(v___x_3739_);
lean_dec(v_value_3736_);
lean_dec(v_key_3735_);
return v_tail_3737_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg___boxed(lean_object* v_a_3747_, lean_object* v_x_3748_){
_start:
{
lean_object* v_res_3749_; 
v_res_3749_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3747_, v_x_3748_);
lean_dec(v_a_3747_);
return v_res_3749_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(lean_object* v_m_3750_, lean_object* v_a_3751_){
_start:
{
lean_object* v_size_3752_; lean_object* v_buckets_3753_; lean_object* v___x_3754_; uint64_t v___x_3755_; uint64_t v___x_3756_; uint64_t v___x_3757_; uint64_t v_fold_3758_; uint64_t v___x_3759_; uint64_t v___x_3760_; uint64_t v___x_3761_; size_t v___x_3762_; size_t v___x_3763_; size_t v___x_3764_; size_t v___x_3765_; size_t v___x_3766_; lean_object* v_bkt_3767_; uint8_t v___x_3768_; 
v_size_3752_ = lean_ctor_get(v_m_3750_, 0);
v_buckets_3753_ = lean_ctor_get(v_m_3750_, 1);
v___x_3754_ = lean_array_get_size(v_buckets_3753_);
v___x_3755_ = l_Lean_instHashableFVarId_hash(v_a_3751_);
v___x_3756_ = 32ULL;
v___x_3757_ = lean_uint64_shift_right(v___x_3755_, v___x_3756_);
v_fold_3758_ = lean_uint64_xor(v___x_3755_, v___x_3757_);
v___x_3759_ = 16ULL;
v___x_3760_ = lean_uint64_shift_right(v_fold_3758_, v___x_3759_);
v___x_3761_ = lean_uint64_xor(v_fold_3758_, v___x_3760_);
v___x_3762_ = lean_uint64_to_usize(v___x_3761_);
v___x_3763_ = lean_usize_of_nat(v___x_3754_);
v___x_3764_ = ((size_t)1ULL);
v___x_3765_ = lean_usize_sub(v___x_3763_, v___x_3764_);
v___x_3766_ = lean_usize_land(v___x_3762_, v___x_3765_);
v_bkt_3767_ = lean_array_uget_borrowed(v_buckets_3753_, v___x_3766_);
v___x_3768_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_3751_, v_bkt_3767_);
if (v___x_3768_ == 0)
{
return v_m_3750_;
}
else
{
lean_object* v___x_3770_; uint8_t v_isShared_3771_; uint8_t v_isSharedCheck_3781_; 
lean_inc(v_bkt_3767_);
lean_inc_ref(v_buckets_3753_);
lean_inc(v_size_3752_);
v_isSharedCheck_3781_ = !lean_is_exclusive(v_m_3750_);
if (v_isSharedCheck_3781_ == 0)
{
lean_object* v_unused_3782_; lean_object* v_unused_3783_; 
v_unused_3782_ = lean_ctor_get(v_m_3750_, 1);
lean_dec(v_unused_3782_);
v_unused_3783_ = lean_ctor_get(v_m_3750_, 0);
lean_dec(v_unused_3783_);
v___x_3770_ = v_m_3750_;
v_isShared_3771_ = v_isSharedCheck_3781_;
goto v_resetjp_3769_;
}
else
{
lean_dec(v_m_3750_);
v___x_3770_ = lean_box(0);
v_isShared_3771_ = v_isSharedCheck_3781_;
goto v_resetjp_3769_;
}
v_resetjp_3769_:
{
lean_object* v___x_3772_; lean_object* v_buckets_x27_3773_; lean_object* v___x_3774_; lean_object* v___x_3775_; lean_object* v___x_3776_; lean_object* v___x_3777_; lean_object* v___x_3779_; 
v___x_3772_ = lean_box(0);
v_buckets_x27_3773_ = lean_array_uset(v_buckets_3753_, v___x_3766_, v___x_3772_);
v___x_3774_ = lean_unsigned_to_nat(1u);
v___x_3775_ = lean_nat_sub(v_size_3752_, v___x_3774_);
lean_dec(v_size_3752_);
v___x_3776_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3751_, v_bkt_3767_);
v___x_3777_ = lean_array_uset(v_buckets_x27_3773_, v___x_3766_, v___x_3776_);
if (v_isShared_3771_ == 0)
{
lean_ctor_set(v___x_3770_, 1, v___x_3777_);
lean_ctor_set(v___x_3770_, 0, v___x_3775_);
v___x_3779_ = v___x_3770_;
goto v_reusejp_3778_;
}
else
{
lean_object* v_reuseFailAlloc_3780_; 
v_reuseFailAlloc_3780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3780_, 0, v___x_3775_);
lean_ctor_set(v_reuseFailAlloc_3780_, 1, v___x_3777_);
v___x_3779_ = v_reuseFailAlloc_3780_;
goto v_reusejp_3778_;
}
v_reusejp_3778_:
{
return v___x_3779_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg___boxed(lean_object* v_m_3784_, lean_object* v_a_3785_){
_start:
{
lean_object* v_res_3786_; 
v_res_3786_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_m_3784_, v_a_3785_);
lean_dec(v_a_3785_);
return v_res_3786_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(lean_object* v_as_3787_, size_t v_i_3788_, size_t v_stop_3789_, lean_object* v_b_3790_, lean_object* v___y_3791_, lean_object* v___y_3792_){
_start:
{
uint8_t v___x_3794_; 
v___x_3794_ = lean_usize_dec_eq(v_i_3788_, v_stop_3789_);
if (v___x_3794_ == 0)
{
lean_object* v___x_3795_; lean_object* v_fvarId_3796_; lean_object* v___x_3797_; 
v___x_3795_ = lean_array_uget_borrowed(v_as_3787_, v_i_3788_);
v_fvarId_3796_ = lean_ctor_get(v___x_3795_, 0);
lean_inc(v_fvarId_3796_);
v___x_3797_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3796_, v_b_3790_, v___y_3791_, v___y_3792_);
if (lean_obj_tag(v___x_3797_) == 0)
{
lean_object* v_a_3798_; lean_object* v___x_3799_; lean_object* v_vars_3800_; lean_object* v_borrows_3801_; lean_object* v___x_3803_; uint8_t v_isShared_3804_; uint8_t v_isSharedCheck_3814_; 
v_a_3798_ = lean_ctor_get(v___x_3797_, 0);
lean_inc(v_a_3798_);
lean_dec_ref_known(v___x_3797_, 1);
v___x_3799_ = lean_st_ref_take(v___y_3792_);
v_vars_3800_ = lean_ctor_get(v___x_3799_, 0);
v_borrows_3801_ = lean_ctor_get(v___x_3799_, 1);
v_isSharedCheck_3814_ = !lean_is_exclusive(v___x_3799_);
if (v_isSharedCheck_3814_ == 0)
{
v___x_3803_ = v___x_3799_;
v_isShared_3804_ = v_isSharedCheck_3814_;
goto v_resetjp_3802_;
}
else
{
lean_inc(v_borrows_3801_);
lean_inc(v_vars_3800_);
lean_dec(v___x_3799_);
v___x_3803_ = lean_box(0);
v_isShared_3804_ = v_isSharedCheck_3814_;
goto v_resetjp_3802_;
}
v_resetjp_3802_:
{
lean_object* v_vars_3805_; lean_object* v_borrows_3806_; lean_object* v___x_3808_; 
v_vars_3805_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_vars_3800_, v_fvarId_3796_);
v_borrows_3806_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_borrows_3801_, v_fvarId_3796_);
if (v_isShared_3804_ == 0)
{
lean_ctor_set(v___x_3803_, 1, v_borrows_3806_);
lean_ctor_set(v___x_3803_, 0, v_vars_3805_);
v___x_3808_ = v___x_3803_;
goto v_reusejp_3807_;
}
else
{
lean_object* v_reuseFailAlloc_3813_; 
v_reuseFailAlloc_3813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3813_, 0, v_vars_3805_);
lean_ctor_set(v_reuseFailAlloc_3813_, 1, v_borrows_3806_);
v___x_3808_ = v_reuseFailAlloc_3813_;
goto v_reusejp_3807_;
}
v_reusejp_3807_:
{
lean_object* v___x_3809_; size_t v___x_3810_; size_t v___x_3811_; 
v___x_3809_ = lean_st_ref_put(v___y_3792_, v___x_3808_);
v___x_3810_ = ((size_t)1ULL);
v___x_3811_ = lean_usize_add(v_i_3788_, v___x_3810_);
v_i_3788_ = v___x_3811_;
v_b_3790_ = v_a_3798_;
goto _start;
}
}
}
else
{
return v___x_3797_;
}
}
else
{
lean_object* v___x_3815_; 
v___x_3815_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3815_, 0, v_b_3790_);
return v___x_3815_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg___boxed(lean_object* v_as_3816_, lean_object* v_i_3817_, lean_object* v_stop_3818_, lean_object* v_b_3819_, lean_object* v___y_3820_, lean_object* v___y_3821_, lean_object* v___y_3822_){
_start:
{
size_t v_i_boxed_3823_; size_t v_stop_boxed_3824_; lean_object* v_res_3825_; 
v_i_boxed_3823_ = lean_unbox_usize(v_i_3817_);
lean_dec(v_i_3817_);
v_stop_boxed_3824_ = lean_unbox_usize(v_stop_3818_);
lean_dec(v_stop_3818_);
v_res_3825_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(v_as_3816_, v_i_boxed_3823_, v_stop_boxed_3824_, v_b_3819_, v___y_3820_, v___y_3821_);
lean_dec(v___y_3821_);
lean_dec_ref(v___y_3820_);
lean_dec_ref(v_as_3816_);
return v_res_3825_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(lean_object* v_ps_3826_, lean_object* v_k_3827_, lean_object* v_a_3828_, lean_object* v_a_3829_, lean_object* v_a_3830_, lean_object* v_a_3831_, lean_object* v_a_3832_, lean_object* v_a_3833_){
_start:
{
lean_object* v___x_3835_; lean_object* v___x_3836_; uint8_t v___x_3837_; 
v___x_3835_ = lean_unsigned_to_nat(0u);
v___x_3836_ = lean_array_get_size(v_ps_3826_);
v___x_3837_ = lean_nat_dec_lt(v___x_3835_, v___x_3836_);
if (v___x_3837_ == 0)
{
lean_object* v___x_3838_; 
v___x_3838_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3838_, 0, v_k_3827_);
return v___x_3838_;
}
else
{
size_t v___x_3839_; size_t v___x_3840_; lean_object* v___x_3841_; 
v___x_3839_ = ((size_t)0ULL);
v___x_3840_ = lean_usize_of_nat(v___x_3836_);
v___x_3841_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(v_ps_3826_, v___x_3839_, v___x_3840_, v_k_3827_, v_a_3828_, v_a_3829_);
return v___x_3841_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams___boxed(lean_object* v_ps_3842_, lean_object* v_k_3843_, lean_object* v_a_3844_, lean_object* v_a_3845_, lean_object* v_a_3846_, lean_object* v_a_3847_, lean_object* v_a_3848_, lean_object* v_a_3849_, lean_object* v_a_3850_){
_start:
{
lean_object* v_res_3851_; 
v_res_3851_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_ps_3842_, v_k_3843_, v_a_3844_, v_a_3845_, v_a_3846_, v_a_3847_, v_a_3848_, v_a_3849_);
lean_dec(v_a_3849_);
lean_dec_ref(v_a_3848_);
lean_dec(v_a_3847_);
lean_dec_ref(v_a_3846_);
lean_dec(v_a_3845_);
lean_dec_ref(v_a_3844_);
lean_dec_ref(v_ps_3842_);
return v_res_3851_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0(lean_object* v_00_u03b2_3852_, lean_object* v_m_3853_, lean_object* v_a_3854_){
_start:
{
lean_object* v___x_3855_; 
v___x_3855_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_m_3853_, v_a_3854_);
return v___x_3855_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___boxed(lean_object* v_00_u03b2_3856_, lean_object* v_m_3857_, lean_object* v_a_3858_){
_start:
{
lean_object* v_res_3859_; 
v_res_3859_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0(v_00_u03b2_3856_, v_m_3857_, v_a_3858_);
lean_dec(v_a_3858_);
return v_res_3859_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1(lean_object* v_as_3860_, size_t v_i_3861_, size_t v_stop_3862_, lean_object* v_b_3863_, lean_object* v___y_3864_, lean_object* v___y_3865_, lean_object* v___y_3866_, lean_object* v___y_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_){
_start:
{
lean_object* v___x_3871_; 
v___x_3871_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(v_as_3860_, v_i_3861_, v_stop_3862_, v_b_3863_, v___y_3864_, v___y_3865_);
return v___x_3871_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___boxed(lean_object* v_as_3872_, lean_object* v_i_3873_, lean_object* v_stop_3874_, lean_object* v_b_3875_, lean_object* v___y_3876_, lean_object* v___y_3877_, lean_object* v___y_3878_, lean_object* v___y_3879_, lean_object* v___y_3880_, lean_object* v___y_3881_, lean_object* v___y_3882_){
_start:
{
size_t v_i_boxed_3883_; size_t v_stop_boxed_3884_; lean_object* v_res_3885_; 
v_i_boxed_3883_ = lean_unbox_usize(v_i_3873_);
lean_dec(v_i_3873_);
v_stop_boxed_3884_ = lean_unbox_usize(v_stop_3874_);
lean_dec(v_stop_3874_);
v_res_3885_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1(v_as_3872_, v_i_boxed_3883_, v_stop_boxed_3884_, v_b_3875_, v___y_3876_, v___y_3877_, v___y_3878_, v___y_3879_, v___y_3880_, v___y_3881_);
lean_dec(v___y_3881_);
lean_dec_ref(v___y_3880_);
lean_dec(v___y_3879_);
lean_dec_ref(v___y_3878_);
lean_dec(v___y_3877_);
lean_dec_ref(v___y_3876_);
lean_dec_ref(v_as_3872_);
return v_res_3885_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0(lean_object* v_00_u03b2_3886_, lean_object* v_a_3887_, lean_object* v_x_3888_){
_start:
{
lean_object* v___x_3889_; 
v___x_3889_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3887_, v_x_3888_);
return v___x_3889_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3890_, lean_object* v_a_3891_, lean_object* v_x_3892_){
_start:
{
lean_object* v_res_3893_; 
v_res_3893_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0(v_00_u03b2_3890_, v_a_3891_, v_x_3892_);
lean_dec(v_a_3891_);
return v_res_3893_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3894_; 
v___x_3894_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_3894_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(lean_object* v_msg_3895_){
_start:
{
lean_object* v___x_3896_; lean_object* v___x_3897_; 
v___x_3896_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0);
v___x_3897_ = lean_panic_fn_borrowed(v___x_3896_, v_msg_3895_);
return v___x_3897_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0(void){
_start:
{
lean_object* v___x_3898_; 
v___x_3898_ = l_Lean_Compiler_LCNF_instInhabitedSignature_default___redArg();
return v___x_3898_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1(lean_object* v_msg_3899_){
_start:
{
lean_object* v___x_3900_; lean_object* v___x_3901_; 
v___x_3900_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0);
v___x_3901_ = lean_panic_fn_borrowed(v___x_3900_, v_msg_3899_);
return v___x_3901_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(lean_object* v_msg_3902_, lean_object* v___y_3903_, lean_object* v___y_3904_, lean_object* v___y_3905_, lean_object* v___y_3906_, lean_object* v___y_3907_, lean_object* v___y_3908_){
_start:
{
lean_object* v___x_3910_; lean_object* v___x_3911_; lean_object* v_toApplicative_3912_; lean_object* v___x_3914_; uint8_t v_isShared_3915_; uint8_t v_isSharedCheck_3975_; 
v___x_3910_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0);
v___x_3911_ = l_StateRefT_x27_instMonad___redArg(v___x_3910_);
v_toApplicative_3912_ = lean_ctor_get(v___x_3911_, 0);
v_isSharedCheck_3975_ = !lean_is_exclusive(v___x_3911_);
if (v_isSharedCheck_3975_ == 0)
{
lean_object* v_unused_3976_; 
v_unused_3976_ = lean_ctor_get(v___x_3911_, 1);
lean_dec(v_unused_3976_);
v___x_3914_ = v___x_3911_;
v_isShared_3915_ = v_isSharedCheck_3975_;
goto v_resetjp_3913_;
}
else
{
lean_inc(v_toApplicative_3912_);
lean_dec(v___x_3911_);
v___x_3914_ = lean_box(0);
v_isShared_3915_ = v_isSharedCheck_3975_;
goto v_resetjp_3913_;
}
v_resetjp_3913_:
{
lean_object* v_toFunctor_3916_; lean_object* v_toSeq_3917_; lean_object* v_toSeqLeft_3918_; lean_object* v_toSeqRight_3919_; lean_object* v___x_3921_; uint8_t v_isShared_3922_; uint8_t v_isSharedCheck_3973_; 
v_toFunctor_3916_ = lean_ctor_get(v_toApplicative_3912_, 0);
v_toSeq_3917_ = lean_ctor_get(v_toApplicative_3912_, 2);
v_toSeqLeft_3918_ = lean_ctor_get(v_toApplicative_3912_, 3);
v_toSeqRight_3919_ = lean_ctor_get(v_toApplicative_3912_, 4);
v_isSharedCheck_3973_ = !lean_is_exclusive(v_toApplicative_3912_);
if (v_isSharedCheck_3973_ == 0)
{
lean_object* v_unused_3974_; 
v_unused_3974_ = lean_ctor_get(v_toApplicative_3912_, 1);
lean_dec(v_unused_3974_);
v___x_3921_ = v_toApplicative_3912_;
v_isShared_3922_ = v_isSharedCheck_3973_;
goto v_resetjp_3920_;
}
else
{
lean_inc(v_toSeqRight_3919_);
lean_inc(v_toSeqLeft_3918_);
lean_inc(v_toSeq_3917_);
lean_inc(v_toFunctor_3916_);
lean_dec(v_toApplicative_3912_);
v___x_3921_ = lean_box(0);
v_isShared_3922_ = v_isSharedCheck_3973_;
goto v_resetjp_3920_;
}
v_resetjp_3920_:
{
lean_object* v___f_3923_; lean_object* v___f_3924_; lean_object* v___f_3925_; lean_object* v___f_3926_; lean_object* v___x_3927_; lean_object* v___f_3928_; lean_object* v___f_3929_; lean_object* v___f_3930_; lean_object* v___x_3932_; 
v___f_3923_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__1));
v___f_3924_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__2));
lean_inc_ref(v_toFunctor_3916_);
v___f_3925_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3925_, 0, v_toFunctor_3916_);
v___f_3926_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3926_, 0, v_toFunctor_3916_);
v___x_3927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3927_, 0, v___f_3925_);
lean_ctor_set(v___x_3927_, 1, v___f_3926_);
v___f_3928_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3928_, 0, v_toSeqRight_3919_);
v___f_3929_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3929_, 0, v_toSeqLeft_3918_);
v___f_3930_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3930_, 0, v_toSeq_3917_);
if (v_isShared_3922_ == 0)
{
lean_ctor_set(v___x_3921_, 4, v___f_3928_);
lean_ctor_set(v___x_3921_, 3, v___f_3929_);
lean_ctor_set(v___x_3921_, 2, v___f_3930_);
lean_ctor_set(v___x_3921_, 1, v___f_3923_);
lean_ctor_set(v___x_3921_, 0, v___x_3927_);
v___x_3932_ = v___x_3921_;
goto v_reusejp_3931_;
}
else
{
lean_object* v_reuseFailAlloc_3972_; 
v_reuseFailAlloc_3972_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3972_, 0, v___x_3927_);
lean_ctor_set(v_reuseFailAlloc_3972_, 1, v___f_3923_);
lean_ctor_set(v_reuseFailAlloc_3972_, 2, v___f_3930_);
lean_ctor_set(v_reuseFailAlloc_3972_, 3, v___f_3929_);
lean_ctor_set(v_reuseFailAlloc_3972_, 4, v___f_3928_);
v___x_3932_ = v_reuseFailAlloc_3972_;
goto v_reusejp_3931_;
}
v_reusejp_3931_:
{
lean_object* v___x_3934_; 
if (v_isShared_3915_ == 0)
{
lean_ctor_set(v___x_3914_, 1, v___f_3924_);
lean_ctor_set(v___x_3914_, 0, v___x_3932_);
v___x_3934_ = v___x_3914_;
goto v_reusejp_3933_;
}
else
{
lean_object* v_reuseFailAlloc_3971_; 
v_reuseFailAlloc_3971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3971_, 0, v___x_3932_);
lean_ctor_set(v_reuseFailAlloc_3971_, 1, v___f_3924_);
v___x_3934_ = v_reuseFailAlloc_3971_;
goto v_reusejp_3933_;
}
v_reusejp_3933_:
{
lean_object* v___x_3935_; lean_object* v_toApplicative_3936_; lean_object* v___x_3938_; uint8_t v_isShared_3939_; uint8_t v_isSharedCheck_3969_; 
v___x_3935_ = l_StateRefT_x27_instMonad___redArg(v___x_3934_);
v_toApplicative_3936_ = lean_ctor_get(v___x_3935_, 0);
v_isSharedCheck_3969_ = !lean_is_exclusive(v___x_3935_);
if (v_isSharedCheck_3969_ == 0)
{
lean_object* v_unused_3970_; 
v_unused_3970_ = lean_ctor_get(v___x_3935_, 1);
lean_dec(v_unused_3970_);
v___x_3938_ = v___x_3935_;
v_isShared_3939_ = v_isSharedCheck_3969_;
goto v_resetjp_3937_;
}
else
{
lean_inc(v_toApplicative_3936_);
lean_dec(v___x_3935_);
v___x_3938_ = lean_box(0);
v_isShared_3939_ = v_isSharedCheck_3969_;
goto v_resetjp_3937_;
}
v_resetjp_3937_:
{
lean_object* v_toFunctor_3940_; lean_object* v_toSeq_3941_; lean_object* v_toSeqLeft_3942_; lean_object* v_toSeqRight_3943_; lean_object* v___x_3945_; uint8_t v_isShared_3946_; uint8_t v_isSharedCheck_3967_; 
v_toFunctor_3940_ = lean_ctor_get(v_toApplicative_3936_, 0);
v_toSeq_3941_ = lean_ctor_get(v_toApplicative_3936_, 2);
v_toSeqLeft_3942_ = lean_ctor_get(v_toApplicative_3936_, 3);
v_toSeqRight_3943_ = lean_ctor_get(v_toApplicative_3936_, 4);
v_isSharedCheck_3967_ = !lean_is_exclusive(v_toApplicative_3936_);
if (v_isSharedCheck_3967_ == 0)
{
lean_object* v_unused_3968_; 
v_unused_3968_ = lean_ctor_get(v_toApplicative_3936_, 1);
lean_dec(v_unused_3968_);
v___x_3945_ = v_toApplicative_3936_;
v_isShared_3946_ = v_isSharedCheck_3967_;
goto v_resetjp_3944_;
}
else
{
lean_inc(v_toSeqRight_3943_);
lean_inc(v_toSeqLeft_3942_);
lean_inc(v_toSeq_3941_);
lean_inc(v_toFunctor_3940_);
lean_dec(v_toApplicative_3936_);
v___x_3945_ = lean_box(0);
v_isShared_3946_ = v_isSharedCheck_3967_;
goto v_resetjp_3944_;
}
v_resetjp_3944_:
{
lean_object* v___f_3947_; lean_object* v___f_3948_; lean_object* v___f_3949_; lean_object* v___f_3950_; lean_object* v___x_3951_; lean_object* v___f_3952_; lean_object* v___f_3953_; lean_object* v___f_3954_; lean_object* v___x_3956_; 
v___f_3947_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__3));
v___f_3948_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__4));
lean_inc_ref(v_toFunctor_3940_);
v___f_3949_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3949_, 0, v_toFunctor_3940_);
v___f_3950_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3950_, 0, v_toFunctor_3940_);
v___x_3951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3951_, 0, v___f_3949_);
lean_ctor_set(v___x_3951_, 1, v___f_3950_);
v___f_3952_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3952_, 0, v_toSeqRight_3943_);
v___f_3953_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3953_, 0, v_toSeqLeft_3942_);
v___f_3954_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3954_, 0, v_toSeq_3941_);
if (v_isShared_3946_ == 0)
{
lean_ctor_set(v___x_3945_, 4, v___f_3952_);
lean_ctor_set(v___x_3945_, 3, v___f_3953_);
lean_ctor_set(v___x_3945_, 2, v___f_3954_);
lean_ctor_set(v___x_3945_, 1, v___f_3947_);
lean_ctor_set(v___x_3945_, 0, v___x_3951_);
v___x_3956_ = v___x_3945_;
goto v_reusejp_3955_;
}
else
{
lean_object* v_reuseFailAlloc_3966_; 
v_reuseFailAlloc_3966_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3966_, 0, v___x_3951_);
lean_ctor_set(v_reuseFailAlloc_3966_, 1, v___f_3947_);
lean_ctor_set(v_reuseFailAlloc_3966_, 2, v___f_3954_);
lean_ctor_set(v_reuseFailAlloc_3966_, 3, v___f_3953_);
lean_ctor_set(v_reuseFailAlloc_3966_, 4, v___f_3952_);
v___x_3956_ = v_reuseFailAlloc_3966_;
goto v_reusejp_3955_;
}
v_reusejp_3955_:
{
lean_object* v___x_3958_; 
if (v_isShared_3939_ == 0)
{
lean_ctor_set(v___x_3938_, 1, v___f_3948_);
lean_ctor_set(v___x_3938_, 0, v___x_3956_);
v___x_3958_ = v___x_3938_;
goto v_reusejp_3957_;
}
else
{
lean_object* v_reuseFailAlloc_3965_; 
v_reuseFailAlloc_3965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3965_, 0, v___x_3956_);
lean_ctor_set(v_reuseFailAlloc_3965_, 1, v___f_3948_);
v___x_3958_ = v_reuseFailAlloc_3965_;
goto v_reusejp_3957_;
}
v_reusejp_3957_:
{
lean_object* v___x_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; lean_object* v___f_3962_; lean_object* v___x_15568__overap_3963_; lean_object* v___x_3964_; 
v___x_3959_ = l_StateRefT_x27_instMonad___redArg(v___x_3958_);
v___x_3960_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0);
v___x_3961_ = l_instInhabitedOfMonad___redArg(v___x_3959_, v___x_3960_);
v___f_3962_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3962_, 0, v___x_3961_);
v___x_15568__overap_3963_ = lean_panic_fn_borrowed(v___f_3962_, v_msg_3902_);
lean_dec_ref(v___f_3962_);
lean_inc(v___y_3908_);
lean_inc_ref(v___y_3907_);
lean_inc(v___y_3906_);
lean_inc_ref(v___y_3905_);
lean_inc(v___y_3904_);
lean_inc_ref(v___y_3903_);
v___x_3964_ = lean_apply_7(v___x_15568__overap_3963_, v___y_3903_, v___y_3904_, v___y_3905_, v___y_3906_, v___y_3907_, v___y_3908_, lean_box(0));
return v___x_3964_;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2___boxed(lean_object* v_msg_3977_, lean_object* v___y_3978_, lean_object* v___y_3979_, lean_object* v___y_3980_, lean_object* v___y_3981_, lean_object* v___y_3982_, lean_object* v___y_3983_, lean_object* v___y_3984_){
_start:
{
lean_object* v_res_3985_; 
v_res_3985_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(v_msg_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_);
lean_dec(v___y_3983_);
lean_dec_ref(v___y_3982_);
lean_dec(v___y_3981_);
lean_dec_ref(v___y_3980_);
lean_dec(v___y_3979_);
lean_dec_ref(v___y_3978_);
return v_res_3985_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2(void){
_start:
{
lean_object* v___x_3988_; lean_object* v___x_3989_; lean_object* v___x_3990_; lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; 
v___x_3988_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_3989_ = lean_unsigned_to_nat(9u);
v___x_3990_ = lean_unsigned_to_nat(639u);
v___x_3991_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__1));
v___x_3992_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__0));
v___x_3993_ = l_mkPanicMessageWithDecl(v___x_3992_, v___x_3991_, v___x_3990_, v___x_3989_, v___x_3988_);
return v___x_3993_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11(void){
_start:
{
lean_object* v___x_4006_; lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___x_4009_; lean_object* v___x_4010_; lean_object* v___x_4011_; 
v___x_4006_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__10));
v___x_4007_ = lean_unsigned_to_nat(14u);
v___x_4008_ = lean_unsigned_to_nat(22u);
v___x_4009_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__9));
v___x_4010_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__8));
v___x_4011_ = l_mkPanicMessageWithDecl(v___x_4010_, v___x_4009_, v___x_4008_, v___x_4007_, v___x_4006_);
return v___x_4011_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13(void){
_start:
{
lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; 
v___x_4013_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_4014_ = lean_unsigned_to_nat(22u);
v___x_4015_ = lean_unsigned_to_nat(575u);
v___x_4016_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__12));
v___x_4017_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_4018_ = l_mkPanicMessageWithDecl(v___x_4017_, v___x_4016_, v___x_4015_, v___x_4014_, v___x_4013_);
return v___x_4018_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(lean_object* v_code_4019_, lean_object* v_decl_4020_, lean_object* v_k_4021_, lean_object* v_a_4022_, lean_object* v_a_4023_, lean_object* v_a_4024_, lean_object* v_a_4025_, lean_object* v_a_4026_, lean_object* v_a_4027_){
_start:
{
lean_object* v_fvarId_4029_; lean_object* v_value_4030_; lean_object* v_k_4032_; lean_object* v___y_4033_; lean_object* v___y_4034_; lean_object* v___y_4035_; lean_object* v___y_4036_; lean_object* v___y_4037_; lean_object* v___y_4038_; lean_object* v_k_4070_; lean_object* v___y_4071_; lean_object* v___y_4072_; lean_object* v___y_4073_; lean_object* v___y_4074_; lean_object* v___y_4075_; lean_object* v___y_4076_; lean_object* v___x_4105_; 
v_fvarId_4029_ = lean_ctor_get(v_decl_4020_, 0);
lean_inc_n(v_fvarId_4029_, 2);
v_value_4030_ = lean_ctor_get(v_decl_4020_, 3);
lean_inc(v_value_4030_);
v___x_4105_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_4029_, v_k_4021_, v_a_4022_, v_a_4023_);
switch(lean_obj_tag(v_value_4030_))
{
case 4:
{
lean_object* v_a_4106_; lean_object* v___x_4108_; uint8_t v_isShared_4109_; uint8_t v_isSharedCheck_4148_; 
v_a_4106_ = lean_ctor_get(v___x_4105_, 0);
v_isSharedCheck_4148_ = !lean_is_exclusive(v___x_4105_);
if (v_isSharedCheck_4148_ == 0)
{
v___x_4108_ = v___x_4105_;
v_isShared_4109_ = v_isSharedCheck_4148_;
goto v_resetjp_4107_;
}
else
{
lean_inc(v_a_4106_);
lean_dec(v___x_4105_);
v___x_4108_ = lean_box(0);
v_isShared_4109_ = v_isSharedCheck_4148_;
goto v_resetjp_4107_;
}
v_resetjp_4107_:
{
lean_object* v_fvarId_4110_; lean_object* v_args_4111_; lean_object* v___x_4113_; 
v_fvarId_4110_ = lean_ctor_get(v_value_4030_, 0);
v_args_4111_ = lean_ctor_get(v_value_4030_, 1);
lean_inc(v_fvarId_4110_);
if (v_isShared_4109_ == 0)
{
lean_ctor_set_tag(v___x_4108_, 1);
lean_ctor_set(v___x_4108_, 0, v_fvarId_4110_);
v___x_4113_ = v___x_4108_;
goto v_reusejp_4112_;
}
else
{
lean_object* v_reuseFailAlloc_4147_; 
v_reuseFailAlloc_4147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4147_, 0, v_fvarId_4110_);
v___x_4113_ = v_reuseFailAlloc_4147_;
goto v_reusejp_4112_;
}
v_reusejp_4112_:
{
lean_object* v___x_4114_; lean_object* v___y_4116_; 
lean_inc_ref(v_args_4111_);
v___x_4114_ = lean_array_push(v_args_4111_, v___x_4113_);
if (lean_obj_tag(v_code_4019_) == 0)
{
lean_object* v_decl_4119_; lean_object* v_k_4120_; size_t v___x_4121_; size_t v___x_4122_; uint8_t v___x_4123_; 
v_decl_4119_ = lean_ctor_get(v_code_4019_, 0);
v_k_4120_ = lean_ctor_get(v_code_4019_, 1);
v___x_4121_ = lean_ptr_addr(v_k_4120_);
v___x_4122_ = lean_ptr_addr(v_a_4106_);
v___x_4123_ = lean_usize_dec_eq(v___x_4121_, v___x_4122_);
if (v___x_4123_ == 0)
{
lean_object* v___x_4125_; uint8_t v_isShared_4126_; uint8_t v_isSharedCheck_4130_; 
v_isSharedCheck_4130_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4130_ == 0)
{
lean_object* v_unused_4131_; lean_object* v_unused_4132_; 
v_unused_4131_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4131_);
v_unused_4132_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4132_);
v___x_4125_ = v_code_4019_;
v_isShared_4126_ = v_isSharedCheck_4130_;
goto v_resetjp_4124_;
}
else
{
lean_dec(v_code_4019_);
v___x_4125_ = lean_box(0);
v_isShared_4126_ = v_isSharedCheck_4130_;
goto v_resetjp_4124_;
}
v_resetjp_4124_:
{
lean_object* v___x_4128_; 
if (v_isShared_4126_ == 0)
{
lean_ctor_set(v___x_4125_, 1, v_a_4106_);
lean_ctor_set(v___x_4125_, 0, v_decl_4020_);
v___x_4128_ = v___x_4125_;
goto v_reusejp_4127_;
}
else
{
lean_object* v_reuseFailAlloc_4129_; 
v_reuseFailAlloc_4129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4129_, 0, v_decl_4020_);
lean_ctor_set(v_reuseFailAlloc_4129_, 1, v_a_4106_);
v___x_4128_ = v_reuseFailAlloc_4129_;
goto v_reusejp_4127_;
}
v_reusejp_4127_:
{
v___y_4116_ = v___x_4128_;
goto v___jp_4115_;
}
}
}
else
{
size_t v___x_4133_; size_t v___x_4134_; uint8_t v___x_4135_; 
v___x_4133_ = lean_ptr_addr(v_decl_4119_);
v___x_4134_ = lean_ptr_addr(v_decl_4020_);
v___x_4135_ = lean_usize_dec_eq(v___x_4133_, v___x_4134_);
if (v___x_4135_ == 0)
{
lean_object* v___x_4137_; uint8_t v_isShared_4138_; uint8_t v_isSharedCheck_4142_; 
v_isSharedCheck_4142_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4142_ == 0)
{
lean_object* v_unused_4143_; lean_object* v_unused_4144_; 
v_unused_4143_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4143_);
v_unused_4144_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4144_);
v___x_4137_ = v_code_4019_;
v_isShared_4138_ = v_isSharedCheck_4142_;
goto v_resetjp_4136_;
}
else
{
lean_dec(v_code_4019_);
v___x_4137_ = lean_box(0);
v_isShared_4138_ = v_isSharedCheck_4142_;
goto v_resetjp_4136_;
}
v_resetjp_4136_:
{
lean_object* v___x_4140_; 
if (v_isShared_4138_ == 0)
{
lean_ctor_set(v___x_4137_, 1, v_a_4106_);
lean_ctor_set(v___x_4137_, 0, v_decl_4020_);
v___x_4140_ = v___x_4137_;
goto v_reusejp_4139_;
}
else
{
lean_object* v_reuseFailAlloc_4141_; 
v_reuseFailAlloc_4141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4141_, 0, v_decl_4020_);
lean_ctor_set(v_reuseFailAlloc_4141_, 1, v_a_4106_);
v___x_4140_ = v_reuseFailAlloc_4141_;
goto v_reusejp_4139_;
}
v_reusejp_4139_:
{
v___y_4116_ = v___x_4140_;
goto v___jp_4115_;
}
}
}
else
{
lean_dec(v_a_4106_);
lean_dec_ref(v_decl_4020_);
v___y_4116_ = v_code_4019_;
goto v___jp_4115_;
}
}
}
else
{
lean_object* v___x_4145_; lean_object* v___x_4146_; 
lean_dec(v_a_4106_);
lean_dec_ref(v_decl_4020_);
lean_dec_ref(v_code_4019_);
v___x_4145_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4146_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4145_);
v___y_4116_ = v___x_4146_;
goto v___jp_4115_;
}
v___jp_4115_:
{
lean_object* v___x_4117_; 
v___x_4117_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v___x_4114_, v___y_4116_, v_a_4022_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_);
lean_dec_ref(v___x_4114_);
if (lean_obj_tag(v___x_4117_) == 0)
{
lean_object* v_a_4118_; 
v_a_4118_ = lean_ctor_get(v___x_4117_, 0);
lean_inc(v_a_4118_);
lean_dec_ref_known(v___x_4117_, 1);
v_k_4032_ = v_a_4118_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
else
{
lean_dec_ref_known(v_value_4030_, 2);
lean_dec(v_fvarId_4029_);
return v___x_4117_;
}
}
}
}
}
case 5:
{
lean_object* v_a_4149_; lean_object* v_args_4150_; lean_object* v___y_4152_; 
v_a_4149_ = lean_ctor_get(v___x_4105_, 0);
lean_inc(v_a_4149_);
lean_dec_ref(v___x_4105_);
v_args_4150_ = lean_ctor_get(v_value_4030_, 1);
if (lean_obj_tag(v_code_4019_) == 0)
{
lean_object* v_decl_4155_; lean_object* v_k_4156_; size_t v___x_4157_; size_t v___x_4158_; uint8_t v___x_4159_; 
v_decl_4155_ = lean_ctor_get(v_code_4019_, 0);
v_k_4156_ = lean_ctor_get(v_code_4019_, 1);
v___x_4157_ = lean_ptr_addr(v_k_4156_);
v___x_4158_ = lean_ptr_addr(v_a_4149_);
v___x_4159_ = lean_usize_dec_eq(v___x_4157_, v___x_4158_);
if (v___x_4159_ == 0)
{
lean_object* v___x_4161_; uint8_t v_isShared_4162_; uint8_t v_isSharedCheck_4166_; 
v_isSharedCheck_4166_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4166_ == 0)
{
lean_object* v_unused_4167_; lean_object* v_unused_4168_; 
v_unused_4167_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4167_);
v_unused_4168_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4168_);
v___x_4161_ = v_code_4019_;
v_isShared_4162_ = v_isSharedCheck_4166_;
goto v_resetjp_4160_;
}
else
{
lean_dec(v_code_4019_);
v___x_4161_ = lean_box(0);
v_isShared_4162_ = v_isSharedCheck_4166_;
goto v_resetjp_4160_;
}
v_resetjp_4160_:
{
lean_object* v___x_4164_; 
if (v_isShared_4162_ == 0)
{
lean_ctor_set(v___x_4161_, 1, v_a_4149_);
lean_ctor_set(v___x_4161_, 0, v_decl_4020_);
v___x_4164_ = v___x_4161_;
goto v_reusejp_4163_;
}
else
{
lean_object* v_reuseFailAlloc_4165_; 
v_reuseFailAlloc_4165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4165_, 0, v_decl_4020_);
lean_ctor_set(v_reuseFailAlloc_4165_, 1, v_a_4149_);
v___x_4164_ = v_reuseFailAlloc_4165_;
goto v_reusejp_4163_;
}
v_reusejp_4163_:
{
v___y_4152_ = v___x_4164_;
goto v___jp_4151_;
}
}
}
else
{
size_t v___x_4169_; size_t v___x_4170_; uint8_t v___x_4171_; 
v___x_4169_ = lean_ptr_addr(v_decl_4155_);
v___x_4170_ = lean_ptr_addr(v_decl_4020_);
v___x_4171_ = lean_usize_dec_eq(v___x_4169_, v___x_4170_);
if (v___x_4171_ == 0)
{
lean_object* v___x_4173_; uint8_t v_isShared_4174_; uint8_t v_isSharedCheck_4178_; 
v_isSharedCheck_4178_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4178_ == 0)
{
lean_object* v_unused_4179_; lean_object* v_unused_4180_; 
v_unused_4179_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4179_);
v_unused_4180_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4180_);
v___x_4173_ = v_code_4019_;
v_isShared_4174_ = v_isSharedCheck_4178_;
goto v_resetjp_4172_;
}
else
{
lean_dec(v_code_4019_);
v___x_4173_ = lean_box(0);
v_isShared_4174_ = v_isSharedCheck_4178_;
goto v_resetjp_4172_;
}
v_resetjp_4172_:
{
lean_object* v___x_4176_; 
if (v_isShared_4174_ == 0)
{
lean_ctor_set(v___x_4173_, 1, v_a_4149_);
lean_ctor_set(v___x_4173_, 0, v_decl_4020_);
v___x_4176_ = v___x_4173_;
goto v_reusejp_4175_;
}
else
{
lean_object* v_reuseFailAlloc_4177_; 
v_reuseFailAlloc_4177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4177_, 0, v_decl_4020_);
lean_ctor_set(v_reuseFailAlloc_4177_, 1, v_a_4149_);
v___x_4176_ = v_reuseFailAlloc_4177_;
goto v_reusejp_4175_;
}
v_reusejp_4175_:
{
v___y_4152_ = v___x_4176_;
goto v___jp_4151_;
}
}
}
else
{
lean_dec(v_a_4149_);
lean_dec_ref(v_decl_4020_);
v___y_4152_ = v_code_4019_;
goto v___jp_4151_;
}
}
}
else
{
lean_object* v___x_4181_; lean_object* v___x_4182_; 
lean_dec(v_a_4149_);
lean_dec_ref(v_decl_4020_);
lean_dec_ref(v_code_4019_);
v___x_4181_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4182_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4181_);
v___y_4152_ = v___x_4182_;
goto v___jp_4151_;
}
v___jp_4151_:
{
lean_object* v___x_4153_; 
v___x_4153_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_4150_, v___y_4152_, v_a_4022_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_);
if (lean_obj_tag(v___x_4153_) == 0)
{
lean_object* v_a_4154_; 
v_a_4154_ = lean_ctor_get(v___x_4153_, 0);
lean_inc(v_a_4154_);
lean_dec_ref_known(v___x_4153_, 1);
v_k_4032_ = v_a_4154_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
else
{
lean_dec_ref_known(v_value_4030_, 2);
lean_dec(v_fvarId_4029_);
return v___x_4153_;
}
}
}
case 6:
{
lean_object* v_a_4183_; lean_object* v_var_4184_; lean_object* v___x_4185_; lean_object* v_a_4186_; lean_object* v___x_4187_; lean_object* v_borrows_4188_; uint8_t v___x_4189_; 
v_a_4183_ = lean_ctor_get(v___x_4105_, 0);
lean_inc(v_a_4183_);
lean_dec_ref(v___x_4105_);
v_var_4184_ = lean_ctor_get(v_value_4030_, 1);
lean_inc(v_var_4184_);
v___x_4185_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_var_4184_, v_a_4183_, v_a_4022_, v_a_4023_);
v_a_4186_ = lean_ctor_get(v___x_4185_, 0);
lean_inc(v_a_4186_);
lean_dec_ref(v___x_4185_);
v___x_4187_ = lean_st_ref_get(v_a_4023_);
v_borrows_4188_ = lean_ctor_get(v___x_4187_, 1);
lean_inc_ref(v_borrows_4188_);
lean_dec(v___x_4187_);
v___x_4189_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4188_, v_fvarId_4029_);
lean_dec_ref(v_borrows_4188_);
if (v___x_4189_ == 0)
{
lean_object* v_varMap_4190_; lean_object* v___x_4191_; uint8_t v_isDefiniteRef_4192_; uint8_t v_persistent_4193_; lean_object* v___x_4194_; uint8_t v___y_4196_; 
v_varMap_4190_ = lean_ctor_get(v_a_4022_, 3);
v___x_4191_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_4190_, v_fvarId_4029_);
v_isDefiniteRef_4192_ = lean_ctor_get_uint8(v___x_4191_, sizeof(void*)*2 + 1);
v_persistent_4193_ = lean_ctor_get_uint8(v___x_4191_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_4191_);
v___x_4194_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_4192_ == 0)
{
uint8_t v___x_4198_; 
v___x_4198_ = 1;
v___y_4196_ = v___x_4198_;
goto v___jp_4195_;
}
else
{
v___y_4196_ = v___x_4189_;
goto v___jp_4195_;
}
v___jp_4195_:
{
lean_object* v___x_4197_; 
lean_inc(v_fvarId_4029_);
v___x_4197_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_4197_, 0, v_fvarId_4029_);
lean_ctor_set(v___x_4197_, 1, v___x_4194_);
lean_ctor_set(v___x_4197_, 2, v_a_4186_);
lean_ctor_set_uint8(v___x_4197_, sizeof(void*)*3, v___y_4196_);
lean_ctor_set_uint8(v___x_4197_, sizeof(void*)*3 + 1, v_persistent_4193_);
v_k_4070_ = v___x_4197_;
v___y_4071_ = v_a_4022_;
v___y_4072_ = v_a_4023_;
v___y_4073_ = v_a_4024_;
v___y_4074_ = v_a_4025_;
v___y_4075_ = v_a_4026_;
v___y_4076_ = v_a_4027_;
goto v___jp_4069_;
}
}
else
{
v_k_4070_ = v_a_4186_;
v___y_4071_ = v_a_4022_;
v___y_4072_ = v_a_4023_;
v___y_4073_ = v_a_4024_;
v___y_4074_ = v_a_4025_;
v___y_4075_ = v_a_4026_;
v___y_4076_ = v_a_4027_;
goto v___jp_4069_;
}
}
case 7:
{
lean_object* v_a_4199_; lean_object* v_var_4200_; lean_object* v___x_4201_; 
v_a_4199_ = lean_ctor_get(v___x_4105_, 0);
lean_inc(v_a_4199_);
lean_dec_ref(v___x_4105_);
v_var_4200_ = lean_ctor_get(v_value_4030_, 1);
lean_inc(v_var_4200_);
v___x_4201_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_var_4200_, v_a_4199_, v_a_4022_, v_a_4023_);
if (lean_obj_tag(v_code_4019_) == 0)
{
lean_object* v_a_4202_; lean_object* v_decl_4203_; lean_object* v_k_4204_; size_t v___x_4205_; size_t v___x_4206_; uint8_t v___x_4207_; 
v_a_4202_ = lean_ctor_get(v___x_4201_, 0);
lean_inc(v_a_4202_);
lean_dec_ref(v___x_4201_);
v_decl_4203_ = lean_ctor_get(v_code_4019_, 0);
v_k_4204_ = lean_ctor_get(v_code_4019_, 1);
v___x_4205_ = lean_ptr_addr(v_k_4204_);
v___x_4206_ = lean_ptr_addr(v_a_4202_);
v___x_4207_ = lean_usize_dec_eq(v___x_4205_, v___x_4206_);
if (v___x_4207_ == 0)
{
lean_object* v___x_4209_; uint8_t v_isShared_4210_; uint8_t v_isSharedCheck_4214_; 
v_isSharedCheck_4214_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4214_ == 0)
{
lean_object* v_unused_4215_; lean_object* v_unused_4216_; 
v_unused_4215_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4215_);
v_unused_4216_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4216_);
v___x_4209_ = v_code_4019_;
v_isShared_4210_ = v_isSharedCheck_4214_;
goto v_resetjp_4208_;
}
else
{
lean_dec(v_code_4019_);
v___x_4209_ = lean_box(0);
v_isShared_4210_ = v_isSharedCheck_4214_;
goto v_resetjp_4208_;
}
v_resetjp_4208_:
{
lean_object* v___x_4212_; 
if (v_isShared_4210_ == 0)
{
lean_ctor_set(v___x_4209_, 1, v_a_4202_);
lean_ctor_set(v___x_4209_, 0, v_decl_4020_);
v___x_4212_ = v___x_4209_;
goto v_reusejp_4211_;
}
else
{
lean_object* v_reuseFailAlloc_4213_; 
v_reuseFailAlloc_4213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4213_, 0, v_decl_4020_);
lean_ctor_set(v_reuseFailAlloc_4213_, 1, v_a_4202_);
v___x_4212_ = v_reuseFailAlloc_4213_;
goto v_reusejp_4211_;
}
v_reusejp_4211_:
{
v_k_4032_ = v___x_4212_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
}
}
else
{
size_t v___x_4217_; size_t v___x_4218_; uint8_t v___x_4219_; 
v___x_4217_ = lean_ptr_addr(v_decl_4203_);
v___x_4218_ = lean_ptr_addr(v_decl_4020_);
v___x_4219_ = lean_usize_dec_eq(v___x_4217_, v___x_4218_);
if (v___x_4219_ == 0)
{
lean_object* v___x_4221_; uint8_t v_isShared_4222_; uint8_t v_isSharedCheck_4226_; 
v_isSharedCheck_4226_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4226_ == 0)
{
lean_object* v_unused_4227_; lean_object* v_unused_4228_; 
v_unused_4227_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4227_);
v_unused_4228_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4228_);
v___x_4221_ = v_code_4019_;
v_isShared_4222_ = v_isSharedCheck_4226_;
goto v_resetjp_4220_;
}
else
{
lean_dec(v_code_4019_);
v___x_4221_ = lean_box(0);
v_isShared_4222_ = v_isSharedCheck_4226_;
goto v_resetjp_4220_;
}
v_resetjp_4220_:
{
lean_object* v___x_4224_; 
if (v_isShared_4222_ == 0)
{
lean_ctor_set(v___x_4221_, 1, v_a_4202_);
lean_ctor_set(v___x_4221_, 0, v_decl_4020_);
v___x_4224_ = v___x_4221_;
goto v_reusejp_4223_;
}
else
{
lean_object* v_reuseFailAlloc_4225_; 
v_reuseFailAlloc_4225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4225_, 0, v_decl_4020_);
lean_ctor_set(v_reuseFailAlloc_4225_, 1, v_a_4202_);
v___x_4224_ = v_reuseFailAlloc_4225_;
goto v_reusejp_4223_;
}
v_reusejp_4223_:
{
v_k_4032_ = v___x_4224_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
}
}
else
{
lean_dec(v_a_4202_);
lean_dec_ref(v_decl_4020_);
v_k_4032_ = v_code_4019_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
}
}
else
{
lean_object* v___x_4229_; lean_object* v___x_4230_; 
lean_dec_ref(v___x_4201_);
lean_dec_ref(v_decl_4020_);
lean_dec_ref(v_code_4019_);
v___x_4229_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4230_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4229_);
v_k_4032_ = v___x_4230_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
}
case 8:
{
lean_object* v_a_4231_; lean_object* v_var_4232_; lean_object* v___x_4233_; 
v_a_4231_ = lean_ctor_get(v___x_4105_, 0);
lean_inc(v_a_4231_);
lean_dec_ref(v___x_4105_);
v_var_4232_ = lean_ctor_get(v_value_4030_, 2);
lean_inc(v_var_4232_);
v___x_4233_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_var_4232_, v_a_4231_, v_a_4022_, v_a_4023_);
if (lean_obj_tag(v_code_4019_) == 0)
{
lean_object* v_a_4234_; lean_object* v_decl_4235_; lean_object* v_k_4236_; size_t v___x_4237_; size_t v___x_4238_; uint8_t v___x_4239_; 
v_a_4234_ = lean_ctor_get(v___x_4233_, 0);
lean_inc(v_a_4234_);
lean_dec_ref(v___x_4233_);
v_decl_4235_ = lean_ctor_get(v_code_4019_, 0);
v_k_4236_ = lean_ctor_get(v_code_4019_, 1);
v___x_4237_ = lean_ptr_addr(v_k_4236_);
v___x_4238_ = lean_ptr_addr(v_a_4234_);
v___x_4239_ = lean_usize_dec_eq(v___x_4237_, v___x_4238_);
if (v___x_4239_ == 0)
{
lean_object* v___x_4241_; uint8_t v_isShared_4242_; uint8_t v_isSharedCheck_4246_; 
v_isSharedCheck_4246_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4246_ == 0)
{
lean_object* v_unused_4247_; lean_object* v_unused_4248_; 
v_unused_4247_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4247_);
v_unused_4248_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4248_);
v___x_4241_ = v_code_4019_;
v_isShared_4242_ = v_isSharedCheck_4246_;
goto v_resetjp_4240_;
}
else
{
lean_dec(v_code_4019_);
v___x_4241_ = lean_box(0);
v_isShared_4242_ = v_isSharedCheck_4246_;
goto v_resetjp_4240_;
}
v_resetjp_4240_:
{
lean_object* v___x_4244_; 
if (v_isShared_4242_ == 0)
{
lean_ctor_set(v___x_4241_, 1, v_a_4234_);
lean_ctor_set(v___x_4241_, 0, v_decl_4020_);
v___x_4244_ = v___x_4241_;
goto v_reusejp_4243_;
}
else
{
lean_object* v_reuseFailAlloc_4245_; 
v_reuseFailAlloc_4245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4245_, 0, v_decl_4020_);
lean_ctor_set(v_reuseFailAlloc_4245_, 1, v_a_4234_);
v___x_4244_ = v_reuseFailAlloc_4245_;
goto v_reusejp_4243_;
}
v_reusejp_4243_:
{
v_k_4032_ = v___x_4244_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
}
}
else
{
size_t v___x_4249_; size_t v___x_4250_; uint8_t v___x_4251_; 
v___x_4249_ = lean_ptr_addr(v_decl_4235_);
v___x_4250_ = lean_ptr_addr(v_decl_4020_);
v___x_4251_ = lean_usize_dec_eq(v___x_4249_, v___x_4250_);
if (v___x_4251_ == 0)
{
lean_object* v___x_4253_; uint8_t v_isShared_4254_; uint8_t v_isSharedCheck_4258_; 
v_isSharedCheck_4258_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4258_ == 0)
{
lean_object* v_unused_4259_; lean_object* v_unused_4260_; 
v_unused_4259_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4259_);
v_unused_4260_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4260_);
v___x_4253_ = v_code_4019_;
v_isShared_4254_ = v_isSharedCheck_4258_;
goto v_resetjp_4252_;
}
else
{
lean_dec(v_code_4019_);
v___x_4253_ = lean_box(0);
v_isShared_4254_ = v_isSharedCheck_4258_;
goto v_resetjp_4252_;
}
v_resetjp_4252_:
{
lean_object* v___x_4256_; 
if (v_isShared_4254_ == 0)
{
lean_ctor_set(v___x_4253_, 1, v_a_4234_);
lean_ctor_set(v___x_4253_, 0, v_decl_4020_);
v___x_4256_ = v___x_4253_;
goto v_reusejp_4255_;
}
else
{
lean_object* v_reuseFailAlloc_4257_; 
v_reuseFailAlloc_4257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4257_, 0, v_decl_4020_);
lean_ctor_set(v_reuseFailAlloc_4257_, 1, v_a_4234_);
v___x_4256_ = v_reuseFailAlloc_4257_;
goto v_reusejp_4255_;
}
v_reusejp_4255_:
{
v_k_4032_ = v___x_4256_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
}
}
else
{
lean_dec(v_a_4234_);
lean_dec_ref(v_decl_4020_);
v_k_4032_ = v_code_4019_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
}
}
else
{
lean_object* v___x_4261_; lean_object* v___x_4262_; 
lean_dec_ref(v___x_4233_);
lean_dec_ref(v_decl_4020_);
lean_dec_ref(v_code_4019_);
v___x_4261_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4262_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4261_);
v_k_4032_ = v___x_4262_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
}
case 9:
{
lean_object* v_a_4263_; lean_object* v_fn_4264_; lean_object* v_args_4265_; lean_object* v___y_4267_; lean_object* v___y_4268_; lean_object* v___y_4269_; lean_object* v___y_4270_; lean_object* v___y_4271_; lean_object* v___y_4272_; lean_object* v___y_4273_; lean_object* v___y_4274_; lean_object* v___x_4277_; 
v_a_4263_ = lean_ctor_get(v___x_4105_, 0);
lean_inc(v_a_4263_);
lean_dec_ref(v___x_4105_);
v_fn_4264_ = lean_ctor_get(v_value_4030_, 0);
v_args_4265_ = lean_ctor_get(v_value_4030_, 1);
lean_inc(v_fn_4264_);
v___x_4277_ = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_4264_, v_a_4027_);
if (lean_obj_tag(v___x_4277_) == 0)
{
lean_object* v_a_4278_; uint8_t v___x_4279_; lean_object* v___y_4281_; lean_object* v___y_4282_; lean_object* v_value_4283_; lean_object* v___y_4284_; lean_object* v___y_4285_; lean_object* v___y_4286_; lean_object* v___y_4287_; lean_object* v___y_4288_; lean_object* v___y_4289_; uint8_t v___y_4329_; lean_object* v___y_4330_; lean_object* v___y_4331_; lean_object* v___y_4332_; uint8_t v___y_4340_; uint8_t v___y_4341_; lean_object* v___y_4342_; lean_object* v___y_4343_; lean_object* v___y_4344_; lean_object* v___y_4352_; 
v_a_4278_ = lean_ctor_get(v___x_4277_, 0);
lean_inc(v_a_4278_);
lean_dec_ref_known(v___x_4277_, 1);
v___x_4279_ = 1;
if (lean_obj_tag(v_a_4278_) == 0)
{
lean_object* v___x_4377_; lean_object* v___x_4378_; 
v___x_4377_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11);
v___x_4378_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1(v___x_4377_);
v___y_4352_ = v___x_4378_;
goto v___jp_4351_;
}
else
{
lean_object* v_val_4379_; 
v_val_4379_ = lean_ctor_get(v_a_4278_, 0);
lean_inc(v_val_4379_);
lean_dec_ref_known(v_a_4278_, 1);
v___y_4352_ = v_val_4379_;
goto v___jp_4351_;
}
v___jp_4280_:
{
lean_object* v___x_4290_; 
v___x_4290_ = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_4279_, v_decl_4020_, v_value_4283_, v___y_4287_);
if (lean_obj_tag(v___x_4290_) == 0)
{
if (lean_obj_tag(v_code_4019_) == 0)
{
lean_object* v_a_4291_; lean_object* v_decl_4292_; lean_object* v_k_4293_; size_t v___x_4294_; size_t v___x_4295_; uint8_t v___x_4296_; 
v_a_4291_ = lean_ctor_get(v___x_4290_, 0);
lean_inc(v_a_4291_);
lean_dec_ref_known(v___x_4290_, 1);
v_decl_4292_ = lean_ctor_get(v_code_4019_, 0);
v_k_4293_ = lean_ctor_get(v_code_4019_, 1);
v___x_4294_ = lean_ptr_addr(v_k_4293_);
v___x_4295_ = lean_ptr_addr(v___y_4281_);
v___x_4296_ = lean_usize_dec_eq(v___x_4294_, v___x_4295_);
if (v___x_4296_ == 0)
{
lean_object* v___x_4298_; uint8_t v_isShared_4299_; uint8_t v_isSharedCheck_4303_; 
v_isSharedCheck_4303_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4303_ == 0)
{
lean_object* v_unused_4304_; lean_object* v_unused_4305_; 
v_unused_4304_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4304_);
v_unused_4305_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4305_);
v___x_4298_ = v_code_4019_;
v_isShared_4299_ = v_isSharedCheck_4303_;
goto v_resetjp_4297_;
}
else
{
lean_dec(v_code_4019_);
v___x_4298_ = lean_box(0);
v_isShared_4299_ = v_isSharedCheck_4303_;
goto v_resetjp_4297_;
}
v_resetjp_4297_:
{
lean_object* v___x_4301_; 
if (v_isShared_4299_ == 0)
{
lean_ctor_set(v___x_4298_, 1, v___y_4281_);
lean_ctor_set(v___x_4298_, 0, v_a_4291_);
v___x_4301_ = v___x_4298_;
goto v_reusejp_4300_;
}
else
{
lean_object* v_reuseFailAlloc_4302_; 
v_reuseFailAlloc_4302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4302_, 0, v_a_4291_);
lean_ctor_set(v_reuseFailAlloc_4302_, 1, v___y_4281_);
v___x_4301_ = v_reuseFailAlloc_4302_;
goto v_reusejp_4300_;
}
v_reusejp_4300_:
{
v___y_4267_ = v___y_4285_;
v___y_4268_ = v___y_4287_;
v___y_4269_ = v___y_4284_;
v___y_4270_ = v___y_4288_;
v___y_4271_ = v___y_4286_;
v___y_4272_ = v___y_4282_;
v___y_4273_ = v___y_4289_;
v___y_4274_ = v___x_4301_;
goto v___jp_4266_;
}
}
}
else
{
size_t v___x_4306_; size_t v___x_4307_; uint8_t v___x_4308_; 
v___x_4306_ = lean_ptr_addr(v_decl_4292_);
v___x_4307_ = lean_ptr_addr(v_a_4291_);
v___x_4308_ = lean_usize_dec_eq(v___x_4306_, v___x_4307_);
if (v___x_4308_ == 0)
{
lean_object* v___x_4310_; uint8_t v_isShared_4311_; uint8_t v_isSharedCheck_4315_; 
v_isSharedCheck_4315_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4315_ == 0)
{
lean_object* v_unused_4316_; lean_object* v_unused_4317_; 
v_unused_4316_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4316_);
v_unused_4317_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4317_);
v___x_4310_ = v_code_4019_;
v_isShared_4311_ = v_isSharedCheck_4315_;
goto v_resetjp_4309_;
}
else
{
lean_dec(v_code_4019_);
v___x_4310_ = lean_box(0);
v_isShared_4311_ = v_isSharedCheck_4315_;
goto v_resetjp_4309_;
}
v_resetjp_4309_:
{
lean_object* v___x_4313_; 
if (v_isShared_4311_ == 0)
{
lean_ctor_set(v___x_4310_, 1, v___y_4281_);
lean_ctor_set(v___x_4310_, 0, v_a_4291_);
v___x_4313_ = v___x_4310_;
goto v_reusejp_4312_;
}
else
{
lean_object* v_reuseFailAlloc_4314_; 
v_reuseFailAlloc_4314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4314_, 0, v_a_4291_);
lean_ctor_set(v_reuseFailAlloc_4314_, 1, v___y_4281_);
v___x_4313_ = v_reuseFailAlloc_4314_;
goto v_reusejp_4312_;
}
v_reusejp_4312_:
{
v___y_4267_ = v___y_4285_;
v___y_4268_ = v___y_4287_;
v___y_4269_ = v___y_4284_;
v___y_4270_ = v___y_4288_;
v___y_4271_ = v___y_4286_;
v___y_4272_ = v___y_4282_;
v___y_4273_ = v___y_4289_;
v___y_4274_ = v___x_4313_;
goto v___jp_4266_;
}
}
}
else
{
lean_dec(v_a_4291_);
lean_dec_ref(v___y_4281_);
v___y_4267_ = v___y_4285_;
v___y_4268_ = v___y_4287_;
v___y_4269_ = v___y_4284_;
v___y_4270_ = v___y_4288_;
v___y_4271_ = v___y_4286_;
v___y_4272_ = v___y_4282_;
v___y_4273_ = v___y_4289_;
v___y_4274_ = v_code_4019_;
goto v___jp_4266_;
}
}
}
else
{
lean_object* v___x_4318_; lean_object* v___x_4319_; 
lean_dec_ref_known(v___x_4290_, 1);
lean_dec_ref(v___y_4281_);
lean_dec_ref(v_code_4019_);
v___x_4318_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4319_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4318_);
v___y_4267_ = v___y_4285_;
v___y_4268_ = v___y_4287_;
v___y_4269_ = v___y_4284_;
v___y_4270_ = v___y_4288_;
v___y_4271_ = v___y_4286_;
v___y_4272_ = v___y_4282_;
v___y_4273_ = v___y_4289_;
v___y_4274_ = v___x_4319_;
goto v___jp_4266_;
}
}
else
{
lean_object* v_a_4320_; lean_object* v___x_4322_; uint8_t v_isShared_4323_; uint8_t v_isSharedCheck_4327_; 
lean_dec_ref(v___y_4282_);
lean_dec_ref(v___y_4281_);
lean_dec_ref_known(v_value_4030_, 2);
lean_dec(v_fvarId_4029_);
lean_dec_ref(v_code_4019_);
v_a_4320_ = lean_ctor_get(v___x_4290_, 0);
v_isSharedCheck_4327_ = !lean_is_exclusive(v___x_4290_);
if (v_isSharedCheck_4327_ == 0)
{
v___x_4322_ = v___x_4290_;
v_isShared_4323_ = v_isSharedCheck_4327_;
goto v_resetjp_4321_;
}
else
{
lean_inc(v_a_4320_);
lean_dec(v___x_4290_);
v___x_4322_ = lean_box(0);
v_isShared_4323_ = v_isSharedCheck_4327_;
goto v_resetjp_4321_;
}
v_resetjp_4321_:
{
lean_object* v___x_4325_; 
if (v_isShared_4323_ == 0)
{
v___x_4325_ = v___x_4322_;
goto v_reusejp_4324_;
}
else
{
lean_object* v_reuseFailAlloc_4326_; 
v_reuseFailAlloc_4326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4326_, 0, v_a_4320_);
v___x_4325_ = v_reuseFailAlloc_4326_;
goto v_reusejp_4324_;
}
v_reusejp_4324_:
{
return v___x_4325_;
}
}
}
}
v___jp_4328_:
{
lean_object* v___x_4333_; lean_object* v___x_4334_; uint8_t v___x_4335_; 
v___x_4333_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__3));
lean_inc_ref(v___y_4330_);
v___x_4334_ = l_Lean_Name_mkStr2(v___y_4330_, v___x_4333_);
v___x_4335_ = lean_name_eq(v_fn_4264_, v___x_4334_);
lean_dec(v___x_4334_);
if (v___x_4335_ == 0)
{
lean_inc_ref(v_value_4030_);
v___y_4281_ = v___y_4331_;
v___y_4282_ = v___y_4332_;
v_value_4283_ = v_value_4030_;
v___y_4284_ = v_a_4022_;
v___y_4285_ = v_a_4023_;
v___y_4286_ = v_a_4024_;
v___y_4287_ = v_a_4025_;
v___y_4288_ = v_a_4026_;
v___y_4289_ = v_a_4027_;
goto v___jp_4280_;
}
else
{
if (v___y_4329_ == 0)
{
lean_inc_ref(v_value_4030_);
v___y_4281_ = v___y_4331_;
v___y_4282_ = v___y_4332_;
v_value_4283_ = v_value_4030_;
v___y_4284_ = v_a_4022_;
v___y_4285_ = v_a_4023_;
v___y_4286_ = v_a_4024_;
v___y_4287_ = v_a_4025_;
v___y_4288_ = v_a_4026_;
v___y_4289_ = v_a_4027_;
goto v___jp_4280_;
}
else
{
lean_object* v___x_4336_; lean_object* v___x_4337_; lean_object* v___x_4338_; 
v___x_4336_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__3));
lean_inc_ref(v___y_4330_);
v___x_4337_ = l_Lean_Name_mkStr2(v___y_4330_, v___x_4336_);
lean_inc_ref(v_args_4265_);
v___x_4338_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_4338_, 0, v___x_4337_);
lean_ctor_set(v___x_4338_, 1, v_args_4265_);
v___y_4281_ = v___y_4331_;
v___y_4282_ = v___y_4332_;
v_value_4283_ = v___x_4338_;
v___y_4284_ = v_a_4022_;
v___y_4285_ = v_a_4023_;
v___y_4286_ = v_a_4024_;
v___y_4287_ = v_a_4025_;
v___y_4288_ = v_a_4026_;
v___y_4289_ = v_a_4027_;
goto v___jp_4280_;
}
}
}
v___jp_4339_:
{
lean_object* v___x_4345_; lean_object* v___x_4346_; uint8_t v___x_4347_; 
v___x_4345_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__2));
lean_inc_ref(v___y_4342_);
v___x_4346_ = l_Lean_Name_mkStr2(v___y_4342_, v___x_4345_);
v___x_4347_ = lean_name_eq(v_fn_4264_, v___x_4346_);
lean_dec(v___x_4346_);
if (v___x_4347_ == 0)
{
v___y_4329_ = v___y_4341_;
v___y_4330_ = v___y_4342_;
v___y_4331_ = v___y_4343_;
v___y_4332_ = v___y_4344_;
goto v___jp_4328_;
}
else
{
if (v___y_4340_ == 0)
{
v___y_4329_ = v___y_4341_;
v___y_4330_ = v___y_4342_;
v___y_4331_ = v___y_4343_;
v___y_4332_ = v___y_4344_;
goto v___jp_4328_;
}
else
{
lean_object* v___x_4348_; lean_object* v___x_4349_; lean_object* v___x_4350_; 
v___x_4348_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__4));
lean_inc_ref(v___y_4342_);
v___x_4349_ = l_Lean_Name_mkStr2(v___y_4342_, v___x_4348_);
lean_inc_ref(v_args_4265_);
v___x_4350_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_4350_, 0, v___x_4349_);
lean_ctor_set(v___x_4350_, 1, v_args_4265_);
v___y_4281_ = v___y_4343_;
v___y_4282_ = v___y_4344_;
v_value_4283_ = v___x_4350_;
v___y_4284_ = v_a_4022_;
v___y_4285_ = v_a_4023_;
v___y_4286_ = v_a_4024_;
v___y_4287_ = v_a_4025_;
v___y_4288_ = v_a_4026_;
v___y_4289_ = v_a_4027_;
goto v___jp_4280_;
}
}
}
v___jp_4351_:
{
lean_object* v_params_4353_; lean_object* v___x_4354_; 
v_params_4353_ = lean_ctor_get(v___y_4352_, 3);
lean_inc_ref_n(v_params_4353_, 2);
lean_dec_ref(v___y_4352_);
v___x_4354_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(v_args_4265_, v_params_4353_, v_a_4263_, v_a_4022_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_);
if (lean_obj_tag(v___x_4354_) == 0)
{
lean_object* v_a_4355_; lean_object* v___x_4356_; lean_object* v_borrows_4357_; uint8_t v___x_4358_; lean_object* v___x_4359_; lean_object* v_borrows_4360_; uint8_t v___x_4361_; lean_object* v___x_4362_; lean_object* v_borrows_4363_; lean_object* v___x_4365_; uint8_t v_isShared_4366_; uint8_t v_isSharedCheck_4375_; 
v_a_4355_ = lean_ctor_get(v___x_4354_, 0);
lean_inc(v_a_4355_);
lean_dec_ref_known(v___x_4354_, 1);
v___x_4356_ = lean_st_ref_get(v_a_4023_);
v_borrows_4357_ = lean_ctor_get(v___x_4356_, 1);
lean_inc_ref(v_borrows_4357_);
lean_dec(v___x_4356_);
v___x_4358_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4357_, v_fvarId_4029_);
lean_dec_ref(v_borrows_4357_);
v___x_4359_ = lean_st_ref_get(v_a_4023_);
v_borrows_4360_ = lean_ctor_get(v___x_4359_, 1);
lean_inc_ref(v_borrows_4360_);
lean_dec(v___x_4359_);
v___x_4361_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4360_, v_fvarId_4029_);
lean_dec_ref(v_borrows_4360_);
v___x_4362_ = lean_st_ref_get(v_a_4023_);
v_borrows_4363_ = lean_ctor_get(v___x_4362_, 1);
v_isSharedCheck_4375_ = !lean_is_exclusive(v___x_4362_);
if (v_isSharedCheck_4375_ == 0)
{
lean_object* v_unused_4376_; 
v_unused_4376_ = lean_ctor_get(v___x_4362_, 0);
lean_dec(v_unused_4376_);
v___x_4365_ = v___x_4362_;
v_isShared_4366_ = v_isSharedCheck_4375_;
goto v_resetjp_4364_;
}
else
{
lean_inc(v_borrows_4363_);
lean_dec(v___x_4362_);
v___x_4365_ = lean_box(0);
v_isShared_4366_ = v_isSharedCheck_4375_;
goto v_resetjp_4364_;
}
v_resetjp_4364_:
{
uint8_t v___x_4367_; lean_object* v___x_4368_; lean_object* v___x_4369_; uint8_t v___x_4370_; 
v___x_4367_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4363_, v_fvarId_4029_);
lean_dec_ref(v_borrows_4363_);
v___x_4368_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__0));
v___x_4369_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__5));
v___x_4370_ = lean_name_eq(v_fn_4264_, v___x_4369_);
if (v___x_4370_ == 0)
{
lean_del_object(v___x_4365_);
v___y_4340_ = v___x_4361_;
v___y_4341_ = v___x_4367_;
v___y_4342_ = v___x_4368_;
v___y_4343_ = v_a_4355_;
v___y_4344_ = v_params_4353_;
goto v___jp_4339_;
}
else
{
if (v___x_4358_ == 0)
{
lean_del_object(v___x_4365_);
v___y_4340_ = v___x_4361_;
v___y_4341_ = v___x_4367_;
v___y_4342_ = v___x_4368_;
v___y_4343_ = v_a_4355_;
v___y_4344_ = v_params_4353_;
goto v___jp_4339_;
}
else
{
lean_object* v___x_4371_; lean_object* v___x_4373_; 
v___x_4371_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__7));
lean_inc_ref(v_args_4265_);
if (v_isShared_4366_ == 0)
{
lean_ctor_set_tag(v___x_4365_, 9);
lean_ctor_set(v___x_4365_, 1, v_args_4265_);
lean_ctor_set(v___x_4365_, 0, v___x_4371_);
v___x_4373_ = v___x_4365_;
goto v_reusejp_4372_;
}
else
{
lean_object* v_reuseFailAlloc_4374_; 
v_reuseFailAlloc_4374_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4374_, 0, v___x_4371_);
lean_ctor_set(v_reuseFailAlloc_4374_, 1, v_args_4265_);
v___x_4373_ = v_reuseFailAlloc_4374_;
goto v_reusejp_4372_;
}
v_reusejp_4372_:
{
v___y_4281_ = v_a_4355_;
v___y_4282_ = v_params_4353_;
v_value_4283_ = v___x_4373_;
v___y_4284_ = v_a_4022_;
v___y_4285_ = v_a_4023_;
v___y_4286_ = v_a_4024_;
v___y_4287_ = v_a_4025_;
v___y_4288_ = v_a_4026_;
v___y_4289_ = v_a_4027_;
goto v___jp_4280_;
}
}
}
}
}
else
{
lean_dec_ref(v_params_4353_);
lean_dec_ref_known(v_value_4030_, 2);
lean_dec(v_fvarId_4029_);
lean_dec_ref(v_decl_4020_);
lean_dec_ref(v_code_4019_);
return v___x_4354_;
}
}
}
else
{
lean_object* v_a_4380_; lean_object* v___x_4382_; uint8_t v_isShared_4383_; uint8_t v_isSharedCheck_4387_; 
lean_dec_ref_known(v_value_4030_, 2);
lean_dec(v_a_4263_);
lean_dec(v_fvarId_4029_);
lean_dec_ref(v_decl_4020_);
lean_dec_ref(v_code_4019_);
v_a_4380_ = lean_ctor_get(v___x_4277_, 0);
v_isSharedCheck_4387_ = !lean_is_exclusive(v___x_4277_);
if (v_isSharedCheck_4387_ == 0)
{
v___x_4382_ = v___x_4277_;
v_isShared_4383_ = v_isSharedCheck_4387_;
goto v_resetjp_4381_;
}
else
{
lean_inc(v_a_4380_);
lean_dec(v___x_4277_);
v___x_4382_ = lean_box(0);
v_isShared_4383_ = v_isSharedCheck_4387_;
goto v_resetjp_4381_;
}
v_resetjp_4381_:
{
lean_object* v___x_4385_; 
if (v_isShared_4383_ == 0)
{
v___x_4385_ = v___x_4382_;
goto v_reusejp_4384_;
}
else
{
lean_object* v_reuseFailAlloc_4386_; 
v_reuseFailAlloc_4386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4386_, 0, v_a_4380_);
v___x_4385_ = v_reuseFailAlloc_4386_;
goto v_reusejp_4384_;
}
v_reusejp_4384_:
{
return v___x_4385_;
}
}
}
v___jp_4266_:
{
lean_object* v___x_4275_; 
v___x_4275_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_4265_, v___y_4272_, v___y_4274_, v___y_4269_, v___y_4267_, v___y_4271_, v___y_4268_, v___y_4270_, v___y_4273_);
if (lean_obj_tag(v___x_4275_) == 0)
{
lean_object* v_a_4276_; 
v_a_4276_ = lean_ctor_get(v___x_4275_, 0);
lean_inc(v_a_4276_);
lean_dec_ref_known(v___x_4275_, 1);
v_k_4032_ = v_a_4276_;
v___y_4033_ = v___y_4269_;
v___y_4034_ = v___y_4267_;
v___y_4035_ = v___y_4271_;
v___y_4036_ = v___y_4268_;
v___y_4037_ = v___y_4270_;
v___y_4038_ = v___y_4273_;
goto v___jp_4031_;
}
else
{
lean_dec_ref_known(v_value_4030_, 2);
lean_dec(v_fvarId_4029_);
return v___x_4275_;
}
}
}
case 10:
{
lean_object* v_a_4388_; lean_object* v_args_4389_; lean_object* v___y_4391_; 
v_a_4388_ = lean_ctor_get(v___x_4105_, 0);
lean_inc(v_a_4388_);
lean_dec_ref(v___x_4105_);
v_args_4389_ = lean_ctor_get(v_value_4030_, 1);
if (lean_obj_tag(v_code_4019_) == 0)
{
lean_object* v_decl_4394_; lean_object* v_k_4395_; size_t v___x_4396_; size_t v___x_4397_; uint8_t v___x_4398_; 
v_decl_4394_ = lean_ctor_get(v_code_4019_, 0);
v_k_4395_ = lean_ctor_get(v_code_4019_, 1);
v___x_4396_ = lean_ptr_addr(v_k_4395_);
v___x_4397_ = lean_ptr_addr(v_a_4388_);
v___x_4398_ = lean_usize_dec_eq(v___x_4396_, v___x_4397_);
if (v___x_4398_ == 0)
{
lean_object* v___x_4400_; uint8_t v_isShared_4401_; uint8_t v_isSharedCheck_4405_; 
v_isSharedCheck_4405_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4405_ == 0)
{
lean_object* v_unused_4406_; lean_object* v_unused_4407_; 
v_unused_4406_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4406_);
v_unused_4407_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4407_);
v___x_4400_ = v_code_4019_;
v_isShared_4401_ = v_isSharedCheck_4405_;
goto v_resetjp_4399_;
}
else
{
lean_dec(v_code_4019_);
v___x_4400_ = lean_box(0);
v_isShared_4401_ = v_isSharedCheck_4405_;
goto v_resetjp_4399_;
}
v_resetjp_4399_:
{
lean_object* v___x_4403_; 
if (v_isShared_4401_ == 0)
{
lean_ctor_set(v___x_4400_, 1, v_a_4388_);
lean_ctor_set(v___x_4400_, 0, v_decl_4020_);
v___x_4403_ = v___x_4400_;
goto v_reusejp_4402_;
}
else
{
lean_object* v_reuseFailAlloc_4404_; 
v_reuseFailAlloc_4404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4404_, 0, v_decl_4020_);
lean_ctor_set(v_reuseFailAlloc_4404_, 1, v_a_4388_);
v___x_4403_ = v_reuseFailAlloc_4404_;
goto v_reusejp_4402_;
}
v_reusejp_4402_:
{
v___y_4391_ = v___x_4403_;
goto v___jp_4390_;
}
}
}
else
{
size_t v___x_4408_; size_t v___x_4409_; uint8_t v___x_4410_; 
v___x_4408_ = lean_ptr_addr(v_decl_4394_);
v___x_4409_ = lean_ptr_addr(v_decl_4020_);
v___x_4410_ = lean_usize_dec_eq(v___x_4408_, v___x_4409_);
if (v___x_4410_ == 0)
{
lean_object* v___x_4412_; uint8_t v_isShared_4413_; uint8_t v_isSharedCheck_4417_; 
v_isSharedCheck_4417_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4417_ == 0)
{
lean_object* v_unused_4418_; lean_object* v_unused_4419_; 
v_unused_4418_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4418_);
v_unused_4419_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4419_);
v___x_4412_ = v_code_4019_;
v_isShared_4413_ = v_isSharedCheck_4417_;
goto v_resetjp_4411_;
}
else
{
lean_dec(v_code_4019_);
v___x_4412_ = lean_box(0);
v_isShared_4413_ = v_isSharedCheck_4417_;
goto v_resetjp_4411_;
}
v_resetjp_4411_:
{
lean_object* v___x_4415_; 
if (v_isShared_4413_ == 0)
{
lean_ctor_set(v___x_4412_, 1, v_a_4388_);
lean_ctor_set(v___x_4412_, 0, v_decl_4020_);
v___x_4415_ = v___x_4412_;
goto v_reusejp_4414_;
}
else
{
lean_object* v_reuseFailAlloc_4416_; 
v_reuseFailAlloc_4416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4416_, 0, v_decl_4020_);
lean_ctor_set(v_reuseFailAlloc_4416_, 1, v_a_4388_);
v___x_4415_ = v_reuseFailAlloc_4416_;
goto v_reusejp_4414_;
}
v_reusejp_4414_:
{
v___y_4391_ = v___x_4415_;
goto v___jp_4390_;
}
}
}
else
{
lean_dec(v_a_4388_);
lean_dec_ref(v_decl_4020_);
v___y_4391_ = v_code_4019_;
goto v___jp_4390_;
}
}
}
else
{
lean_object* v___x_4420_; lean_object* v___x_4421_; 
lean_dec(v_a_4388_);
lean_dec_ref(v_decl_4020_);
lean_dec_ref(v_code_4019_);
v___x_4420_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4421_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4420_);
v___y_4391_ = v___x_4421_;
goto v___jp_4390_;
}
v___jp_4390_:
{
lean_object* v___x_4392_; 
v___x_4392_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_4389_, v___y_4391_, v_a_4022_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_);
if (lean_obj_tag(v___x_4392_) == 0)
{
lean_object* v_a_4393_; 
v_a_4393_ = lean_ctor_get(v___x_4392_, 0);
lean_inc(v_a_4393_);
lean_dec_ref_known(v___x_4392_, 1);
v_k_4032_ = v_a_4393_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
else
{
lean_dec_ref_known(v_value_4030_, 2);
lean_dec(v_fvarId_4029_);
return v___x_4392_;
}
}
}
case 12:
{
lean_object* v_a_4422_; lean_object* v_args_4423_; lean_object* v___y_4425_; 
v_a_4422_ = lean_ctor_get(v___x_4105_, 0);
lean_inc(v_a_4422_);
lean_dec_ref(v___x_4105_);
v_args_4423_ = lean_ctor_get(v_value_4030_, 2);
if (lean_obj_tag(v_code_4019_) == 0)
{
lean_object* v_decl_4428_; lean_object* v_k_4429_; size_t v___x_4430_; size_t v___x_4431_; uint8_t v___x_4432_; 
v_decl_4428_ = lean_ctor_get(v_code_4019_, 0);
v_k_4429_ = lean_ctor_get(v_code_4019_, 1);
v___x_4430_ = lean_ptr_addr(v_k_4429_);
v___x_4431_ = lean_ptr_addr(v_a_4422_);
v___x_4432_ = lean_usize_dec_eq(v___x_4430_, v___x_4431_);
if (v___x_4432_ == 0)
{
lean_object* v___x_4434_; uint8_t v_isShared_4435_; uint8_t v_isSharedCheck_4439_; 
v_isSharedCheck_4439_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4439_ == 0)
{
lean_object* v_unused_4440_; lean_object* v_unused_4441_; 
v_unused_4440_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4440_);
v_unused_4441_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4441_);
v___x_4434_ = v_code_4019_;
v_isShared_4435_ = v_isSharedCheck_4439_;
goto v_resetjp_4433_;
}
else
{
lean_dec(v_code_4019_);
v___x_4434_ = lean_box(0);
v_isShared_4435_ = v_isSharedCheck_4439_;
goto v_resetjp_4433_;
}
v_resetjp_4433_:
{
lean_object* v___x_4437_; 
if (v_isShared_4435_ == 0)
{
lean_ctor_set(v___x_4434_, 1, v_a_4422_);
lean_ctor_set(v___x_4434_, 0, v_decl_4020_);
v___x_4437_ = v___x_4434_;
goto v_reusejp_4436_;
}
else
{
lean_object* v_reuseFailAlloc_4438_; 
v_reuseFailAlloc_4438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4438_, 0, v_decl_4020_);
lean_ctor_set(v_reuseFailAlloc_4438_, 1, v_a_4422_);
v___x_4437_ = v_reuseFailAlloc_4438_;
goto v_reusejp_4436_;
}
v_reusejp_4436_:
{
v___y_4425_ = v___x_4437_;
goto v___jp_4424_;
}
}
}
else
{
size_t v___x_4442_; size_t v___x_4443_; uint8_t v___x_4444_; 
v___x_4442_ = lean_ptr_addr(v_decl_4428_);
v___x_4443_ = lean_ptr_addr(v_decl_4020_);
v___x_4444_ = lean_usize_dec_eq(v___x_4442_, v___x_4443_);
if (v___x_4444_ == 0)
{
lean_object* v___x_4446_; uint8_t v_isShared_4447_; uint8_t v_isSharedCheck_4451_; 
v_isSharedCheck_4451_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4451_ == 0)
{
lean_object* v_unused_4452_; lean_object* v_unused_4453_; 
v_unused_4452_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4452_);
v_unused_4453_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4453_);
v___x_4446_ = v_code_4019_;
v_isShared_4447_ = v_isSharedCheck_4451_;
goto v_resetjp_4445_;
}
else
{
lean_dec(v_code_4019_);
v___x_4446_ = lean_box(0);
v_isShared_4447_ = v_isSharedCheck_4451_;
goto v_resetjp_4445_;
}
v_resetjp_4445_:
{
lean_object* v___x_4449_; 
if (v_isShared_4447_ == 0)
{
lean_ctor_set(v___x_4446_, 1, v_a_4422_);
lean_ctor_set(v___x_4446_, 0, v_decl_4020_);
v___x_4449_ = v___x_4446_;
goto v_reusejp_4448_;
}
else
{
lean_object* v_reuseFailAlloc_4450_; 
v_reuseFailAlloc_4450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4450_, 0, v_decl_4020_);
lean_ctor_set(v_reuseFailAlloc_4450_, 1, v_a_4422_);
v___x_4449_ = v_reuseFailAlloc_4450_;
goto v_reusejp_4448_;
}
v_reusejp_4448_:
{
v___y_4425_ = v___x_4449_;
goto v___jp_4424_;
}
}
}
else
{
lean_dec(v_a_4422_);
lean_dec_ref(v_decl_4020_);
v___y_4425_ = v_code_4019_;
goto v___jp_4424_;
}
}
}
else
{
lean_object* v___x_4454_; lean_object* v___x_4455_; 
lean_dec(v_a_4422_);
lean_dec_ref(v_decl_4020_);
lean_dec_ref(v_code_4019_);
v___x_4454_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4455_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4454_);
v___y_4425_ = v___x_4455_;
goto v___jp_4424_;
}
v___jp_4424_:
{
lean_object* v___x_4426_; 
v___x_4426_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_4423_, v___y_4425_, v_a_4022_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_);
if (lean_obj_tag(v___x_4426_) == 0)
{
lean_object* v_a_4427_; 
v_a_4427_ = lean_ctor_get(v___x_4426_, 0);
lean_inc(v_a_4427_);
lean_dec_ref_known(v___x_4426_, 1);
v_k_4032_ = v_a_4427_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
else
{
lean_dec_ref_known(v_value_4030_, 3);
lean_dec(v_fvarId_4029_);
return v___x_4426_;
}
}
}
case 14:
{
lean_object* v_a_4456_; lean_object* v_fvarId_4457_; lean_object* v___x_4458_; 
v_a_4456_ = lean_ctor_get(v___x_4105_, 0);
lean_inc(v_a_4456_);
lean_dec_ref(v___x_4105_);
v_fvarId_4457_ = lean_ctor_get(v_value_4030_, 0);
lean_inc(v_fvarId_4457_);
v___x_4458_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_4457_, v_a_4456_, v_a_4022_, v_a_4023_);
if (lean_obj_tag(v_code_4019_) == 0)
{
lean_object* v_a_4459_; lean_object* v_decl_4460_; lean_object* v_k_4461_; size_t v___x_4462_; size_t v___x_4463_; uint8_t v___x_4464_; 
v_a_4459_ = lean_ctor_get(v___x_4458_, 0);
lean_inc(v_a_4459_);
lean_dec_ref(v___x_4458_);
v_decl_4460_ = lean_ctor_get(v_code_4019_, 0);
v_k_4461_ = lean_ctor_get(v_code_4019_, 1);
v___x_4462_ = lean_ptr_addr(v_k_4461_);
v___x_4463_ = lean_ptr_addr(v_a_4459_);
v___x_4464_ = lean_usize_dec_eq(v___x_4462_, v___x_4463_);
if (v___x_4464_ == 0)
{
lean_object* v___x_4466_; uint8_t v_isShared_4467_; uint8_t v_isSharedCheck_4471_; 
v_isSharedCheck_4471_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4471_ == 0)
{
lean_object* v_unused_4472_; lean_object* v_unused_4473_; 
v_unused_4472_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4472_);
v_unused_4473_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4473_);
v___x_4466_ = v_code_4019_;
v_isShared_4467_ = v_isSharedCheck_4471_;
goto v_resetjp_4465_;
}
else
{
lean_dec(v_code_4019_);
v___x_4466_ = lean_box(0);
v_isShared_4467_ = v_isSharedCheck_4471_;
goto v_resetjp_4465_;
}
v_resetjp_4465_:
{
lean_object* v___x_4469_; 
if (v_isShared_4467_ == 0)
{
lean_ctor_set(v___x_4466_, 1, v_a_4459_);
lean_ctor_set(v___x_4466_, 0, v_decl_4020_);
v___x_4469_ = v___x_4466_;
goto v_reusejp_4468_;
}
else
{
lean_object* v_reuseFailAlloc_4470_; 
v_reuseFailAlloc_4470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4470_, 0, v_decl_4020_);
lean_ctor_set(v_reuseFailAlloc_4470_, 1, v_a_4459_);
v___x_4469_ = v_reuseFailAlloc_4470_;
goto v_reusejp_4468_;
}
v_reusejp_4468_:
{
v_k_4032_ = v___x_4469_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
}
}
else
{
size_t v___x_4474_; size_t v___x_4475_; uint8_t v___x_4476_; 
v___x_4474_ = lean_ptr_addr(v_decl_4460_);
v___x_4475_ = lean_ptr_addr(v_decl_4020_);
v___x_4476_ = lean_usize_dec_eq(v___x_4474_, v___x_4475_);
if (v___x_4476_ == 0)
{
lean_object* v___x_4478_; uint8_t v_isShared_4479_; uint8_t v_isSharedCheck_4483_; 
v_isSharedCheck_4483_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4483_ == 0)
{
lean_object* v_unused_4484_; lean_object* v_unused_4485_; 
v_unused_4484_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4484_);
v_unused_4485_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4485_);
v___x_4478_ = v_code_4019_;
v_isShared_4479_ = v_isSharedCheck_4483_;
goto v_resetjp_4477_;
}
else
{
lean_dec(v_code_4019_);
v___x_4478_ = lean_box(0);
v_isShared_4479_ = v_isSharedCheck_4483_;
goto v_resetjp_4477_;
}
v_resetjp_4477_:
{
lean_object* v___x_4481_; 
if (v_isShared_4479_ == 0)
{
lean_ctor_set(v___x_4478_, 1, v_a_4459_);
lean_ctor_set(v___x_4478_, 0, v_decl_4020_);
v___x_4481_ = v___x_4478_;
goto v_reusejp_4480_;
}
else
{
lean_object* v_reuseFailAlloc_4482_; 
v_reuseFailAlloc_4482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4482_, 0, v_decl_4020_);
lean_ctor_set(v_reuseFailAlloc_4482_, 1, v_a_4459_);
v___x_4481_ = v_reuseFailAlloc_4482_;
goto v_reusejp_4480_;
}
v_reusejp_4480_:
{
v_k_4032_ = v___x_4481_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
}
}
else
{
lean_dec(v_a_4459_);
lean_dec_ref(v_decl_4020_);
v_k_4032_ = v_code_4019_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
}
}
else
{
lean_object* v___x_4486_; lean_object* v___x_4487_; 
lean_dec_ref(v___x_4458_);
lean_dec_ref(v_decl_4020_);
lean_dec_ref(v_code_4019_);
v___x_4486_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4487_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4486_);
v_k_4032_ = v___x_4487_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
}
case 15:
{
lean_object* v___x_4488_; lean_object* v___x_4489_; 
lean_dec_ref(v___x_4105_);
lean_dec_ref(v_decl_4020_);
lean_dec_ref(v_code_4019_);
v___x_4488_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13);
v___x_4489_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(v___x_4488_, v_a_4022_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_);
if (lean_obj_tag(v___x_4489_) == 0)
{
lean_object* v_a_4490_; 
v_a_4490_ = lean_ctor_get(v___x_4489_, 0);
lean_inc(v_a_4490_);
lean_dec_ref_known(v___x_4489_, 1);
v_k_4032_ = v_a_4490_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
else
{
lean_dec_ref_known(v_value_4030_, 1);
lean_dec(v_fvarId_4029_);
return v___x_4489_;
}
}
default: 
{
if (lean_obj_tag(v_code_4019_) == 0)
{
lean_object* v_a_4491_; lean_object* v_decl_4492_; lean_object* v_k_4493_; size_t v___x_4494_; size_t v___x_4495_; uint8_t v___x_4496_; 
v_a_4491_ = lean_ctor_get(v___x_4105_, 0);
lean_inc(v_a_4491_);
lean_dec_ref(v___x_4105_);
v_decl_4492_ = lean_ctor_get(v_code_4019_, 0);
v_k_4493_ = lean_ctor_get(v_code_4019_, 1);
v___x_4494_ = lean_ptr_addr(v_k_4493_);
v___x_4495_ = lean_ptr_addr(v_a_4491_);
v___x_4496_ = lean_usize_dec_eq(v___x_4494_, v___x_4495_);
if (v___x_4496_ == 0)
{
lean_object* v___x_4498_; uint8_t v_isShared_4499_; uint8_t v_isSharedCheck_4503_; 
v_isSharedCheck_4503_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4503_ == 0)
{
lean_object* v_unused_4504_; lean_object* v_unused_4505_; 
v_unused_4504_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4504_);
v_unused_4505_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4505_);
v___x_4498_ = v_code_4019_;
v_isShared_4499_ = v_isSharedCheck_4503_;
goto v_resetjp_4497_;
}
else
{
lean_dec(v_code_4019_);
v___x_4498_ = lean_box(0);
v_isShared_4499_ = v_isSharedCheck_4503_;
goto v_resetjp_4497_;
}
v_resetjp_4497_:
{
lean_object* v___x_4501_; 
if (v_isShared_4499_ == 0)
{
lean_ctor_set(v___x_4498_, 1, v_a_4491_);
lean_ctor_set(v___x_4498_, 0, v_decl_4020_);
v___x_4501_ = v___x_4498_;
goto v_reusejp_4500_;
}
else
{
lean_object* v_reuseFailAlloc_4502_; 
v_reuseFailAlloc_4502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4502_, 0, v_decl_4020_);
lean_ctor_set(v_reuseFailAlloc_4502_, 1, v_a_4491_);
v___x_4501_ = v_reuseFailAlloc_4502_;
goto v_reusejp_4500_;
}
v_reusejp_4500_:
{
v_k_4032_ = v___x_4501_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
}
}
else
{
size_t v___x_4506_; size_t v___x_4507_; uint8_t v___x_4508_; 
v___x_4506_ = lean_ptr_addr(v_decl_4492_);
v___x_4507_ = lean_ptr_addr(v_decl_4020_);
v___x_4508_ = lean_usize_dec_eq(v___x_4506_, v___x_4507_);
if (v___x_4508_ == 0)
{
lean_object* v___x_4510_; uint8_t v_isShared_4511_; uint8_t v_isSharedCheck_4515_; 
v_isSharedCheck_4515_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4515_ == 0)
{
lean_object* v_unused_4516_; lean_object* v_unused_4517_; 
v_unused_4516_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4516_);
v_unused_4517_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4517_);
v___x_4510_ = v_code_4019_;
v_isShared_4511_ = v_isSharedCheck_4515_;
goto v_resetjp_4509_;
}
else
{
lean_dec(v_code_4019_);
v___x_4510_ = lean_box(0);
v_isShared_4511_ = v_isSharedCheck_4515_;
goto v_resetjp_4509_;
}
v_resetjp_4509_:
{
lean_object* v___x_4513_; 
if (v_isShared_4511_ == 0)
{
lean_ctor_set(v___x_4510_, 1, v_a_4491_);
lean_ctor_set(v___x_4510_, 0, v_decl_4020_);
v___x_4513_ = v___x_4510_;
goto v_reusejp_4512_;
}
else
{
lean_object* v_reuseFailAlloc_4514_; 
v_reuseFailAlloc_4514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4514_, 0, v_decl_4020_);
lean_ctor_set(v_reuseFailAlloc_4514_, 1, v_a_4491_);
v___x_4513_ = v_reuseFailAlloc_4514_;
goto v_reusejp_4512_;
}
v_reusejp_4512_:
{
v_k_4032_ = v___x_4513_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
}
}
else
{
lean_dec(v_a_4491_);
lean_dec_ref(v_decl_4020_);
v_k_4032_ = v_code_4019_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
}
}
else
{
lean_object* v___x_4518_; lean_object* v___x_4519_; 
lean_dec_ref(v___x_4105_);
lean_dec_ref(v_decl_4020_);
lean_dec_ref(v_code_4019_);
v___x_4518_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4519_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4518_);
v_k_4032_ = v___x_4519_;
v___y_4033_ = v_a_4022_;
v___y_4034_ = v_a_4023_;
v___y_4035_ = v_a_4024_;
v___y_4036_ = v_a_4025_;
v___y_4037_ = v_a_4026_;
v___y_4038_ = v_a_4027_;
goto v___jp_4031_;
}
}
}
v___jp_4031_:
{
lean_object* v___x_4039_; 
v___x_4039_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue(v_value_4030_, v___y_4033_, v___y_4034_, v___y_4035_, v___y_4036_, v___y_4037_, v___y_4038_);
if (lean_obj_tag(v___x_4039_) == 0)
{
lean_object* v___x_4041_; uint8_t v_isShared_4042_; uint8_t v_isSharedCheck_4059_; 
v_isSharedCheck_4059_ = !lean_is_exclusive(v___x_4039_);
if (v_isSharedCheck_4059_ == 0)
{
lean_object* v_unused_4060_; 
v_unused_4060_ = lean_ctor_get(v___x_4039_, 0);
lean_dec(v_unused_4060_);
v___x_4041_ = v___x_4039_;
v_isShared_4042_ = v_isSharedCheck_4059_;
goto v_resetjp_4040_;
}
else
{
lean_dec(v___x_4039_);
v___x_4041_ = lean_box(0);
v_isShared_4042_ = v_isSharedCheck_4059_;
goto v_resetjp_4040_;
}
v_resetjp_4040_:
{
lean_object* v___x_4043_; lean_object* v_vars_4044_; lean_object* v_borrows_4045_; lean_object* v___x_4047_; uint8_t v_isShared_4048_; uint8_t v_isSharedCheck_4058_; 
v___x_4043_ = lean_st_ref_take(v___y_4034_);
v_vars_4044_ = lean_ctor_get(v___x_4043_, 0);
v_borrows_4045_ = lean_ctor_get(v___x_4043_, 1);
v_isSharedCheck_4058_ = !lean_is_exclusive(v___x_4043_);
if (v_isSharedCheck_4058_ == 0)
{
v___x_4047_ = v___x_4043_;
v_isShared_4048_ = v_isSharedCheck_4058_;
goto v_resetjp_4046_;
}
else
{
lean_inc(v_borrows_4045_);
lean_inc(v_vars_4044_);
lean_dec(v___x_4043_);
v___x_4047_ = lean_box(0);
v_isShared_4048_ = v_isSharedCheck_4058_;
goto v_resetjp_4046_;
}
v_resetjp_4046_:
{
lean_object* v_vars_4049_; lean_object* v_borrows_4050_; lean_object* v___x_4052_; 
v_vars_4049_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_vars_4044_, v_fvarId_4029_);
v_borrows_4050_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_borrows_4045_, v_fvarId_4029_);
lean_dec(v_fvarId_4029_);
if (v_isShared_4048_ == 0)
{
lean_ctor_set(v___x_4047_, 1, v_borrows_4050_);
lean_ctor_set(v___x_4047_, 0, v_vars_4049_);
v___x_4052_ = v___x_4047_;
goto v_reusejp_4051_;
}
else
{
lean_object* v_reuseFailAlloc_4057_; 
v_reuseFailAlloc_4057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4057_, 0, v_vars_4049_);
lean_ctor_set(v_reuseFailAlloc_4057_, 1, v_borrows_4050_);
v___x_4052_ = v_reuseFailAlloc_4057_;
goto v_reusejp_4051_;
}
v_reusejp_4051_:
{
lean_object* v___x_4053_; lean_object* v___x_4055_; 
v___x_4053_ = lean_st_ref_put(v___y_4034_, v___x_4052_);
if (v_isShared_4042_ == 0)
{
lean_ctor_set(v___x_4041_, 0, v_k_4032_);
v___x_4055_ = v___x_4041_;
goto v_reusejp_4054_;
}
else
{
lean_object* v_reuseFailAlloc_4056_; 
v_reuseFailAlloc_4056_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4056_, 0, v_k_4032_);
v___x_4055_ = v_reuseFailAlloc_4056_;
goto v_reusejp_4054_;
}
v_reusejp_4054_:
{
return v___x_4055_;
}
}
}
}
}
else
{
lean_object* v_a_4061_; lean_object* v___x_4063_; uint8_t v_isShared_4064_; uint8_t v_isSharedCheck_4068_; 
lean_dec_ref(v_k_4032_);
lean_dec(v_fvarId_4029_);
v_a_4061_ = lean_ctor_get(v___x_4039_, 0);
v_isSharedCheck_4068_ = !lean_is_exclusive(v___x_4039_);
if (v_isSharedCheck_4068_ == 0)
{
v___x_4063_ = v___x_4039_;
v_isShared_4064_ = v_isSharedCheck_4068_;
goto v_resetjp_4062_;
}
else
{
lean_inc(v_a_4061_);
lean_dec(v___x_4039_);
v___x_4063_ = lean_box(0);
v_isShared_4064_ = v_isSharedCheck_4068_;
goto v_resetjp_4062_;
}
v_resetjp_4062_:
{
lean_object* v___x_4066_; 
if (v_isShared_4064_ == 0)
{
v___x_4066_ = v___x_4063_;
goto v_reusejp_4065_;
}
else
{
lean_object* v_reuseFailAlloc_4067_; 
v_reuseFailAlloc_4067_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4067_, 0, v_a_4061_);
v___x_4066_ = v_reuseFailAlloc_4067_;
goto v_reusejp_4065_;
}
v_reusejp_4065_:
{
return v___x_4066_;
}
}
}
}
v___jp_4069_:
{
if (lean_obj_tag(v_code_4019_) == 0)
{
lean_object* v_decl_4077_; lean_object* v_k_4078_; size_t v___x_4079_; size_t v___x_4080_; uint8_t v___x_4081_; 
v_decl_4077_ = lean_ctor_get(v_code_4019_, 0);
v_k_4078_ = lean_ctor_get(v_code_4019_, 1);
v___x_4079_ = lean_ptr_addr(v_k_4078_);
v___x_4080_ = lean_ptr_addr(v_k_4070_);
v___x_4081_ = lean_usize_dec_eq(v___x_4079_, v___x_4080_);
if (v___x_4081_ == 0)
{
lean_object* v___x_4083_; uint8_t v_isShared_4084_; uint8_t v_isSharedCheck_4088_; 
v_isSharedCheck_4088_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4088_ == 0)
{
lean_object* v_unused_4089_; lean_object* v_unused_4090_; 
v_unused_4089_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4089_);
v_unused_4090_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4090_);
v___x_4083_ = v_code_4019_;
v_isShared_4084_ = v_isSharedCheck_4088_;
goto v_resetjp_4082_;
}
else
{
lean_dec(v_code_4019_);
v___x_4083_ = lean_box(0);
v_isShared_4084_ = v_isSharedCheck_4088_;
goto v_resetjp_4082_;
}
v_resetjp_4082_:
{
lean_object* v___x_4086_; 
if (v_isShared_4084_ == 0)
{
lean_ctor_set(v___x_4083_, 1, v_k_4070_);
lean_ctor_set(v___x_4083_, 0, v_decl_4020_);
v___x_4086_ = v___x_4083_;
goto v_reusejp_4085_;
}
else
{
lean_object* v_reuseFailAlloc_4087_; 
v_reuseFailAlloc_4087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4087_, 0, v_decl_4020_);
lean_ctor_set(v_reuseFailAlloc_4087_, 1, v_k_4070_);
v___x_4086_ = v_reuseFailAlloc_4087_;
goto v_reusejp_4085_;
}
v_reusejp_4085_:
{
v_k_4032_ = v___x_4086_;
v___y_4033_ = v___y_4071_;
v___y_4034_ = v___y_4072_;
v___y_4035_ = v___y_4073_;
v___y_4036_ = v___y_4074_;
v___y_4037_ = v___y_4075_;
v___y_4038_ = v___y_4076_;
goto v___jp_4031_;
}
}
}
else
{
size_t v___x_4091_; size_t v___x_4092_; uint8_t v___x_4093_; 
v___x_4091_ = lean_ptr_addr(v_decl_4077_);
v___x_4092_ = lean_ptr_addr(v_decl_4020_);
v___x_4093_ = lean_usize_dec_eq(v___x_4091_, v___x_4092_);
if (v___x_4093_ == 0)
{
lean_object* v___x_4095_; uint8_t v_isShared_4096_; uint8_t v_isSharedCheck_4100_; 
v_isSharedCheck_4100_ = !lean_is_exclusive(v_code_4019_);
if (v_isSharedCheck_4100_ == 0)
{
lean_object* v_unused_4101_; lean_object* v_unused_4102_; 
v_unused_4101_ = lean_ctor_get(v_code_4019_, 1);
lean_dec(v_unused_4101_);
v_unused_4102_ = lean_ctor_get(v_code_4019_, 0);
lean_dec(v_unused_4102_);
v___x_4095_ = v_code_4019_;
v_isShared_4096_ = v_isSharedCheck_4100_;
goto v_resetjp_4094_;
}
else
{
lean_dec(v_code_4019_);
v___x_4095_ = lean_box(0);
v_isShared_4096_ = v_isSharedCheck_4100_;
goto v_resetjp_4094_;
}
v_resetjp_4094_:
{
lean_object* v___x_4098_; 
if (v_isShared_4096_ == 0)
{
lean_ctor_set(v___x_4095_, 1, v_k_4070_);
lean_ctor_set(v___x_4095_, 0, v_decl_4020_);
v___x_4098_ = v___x_4095_;
goto v_reusejp_4097_;
}
else
{
lean_object* v_reuseFailAlloc_4099_; 
v_reuseFailAlloc_4099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4099_, 0, v_decl_4020_);
lean_ctor_set(v_reuseFailAlloc_4099_, 1, v_k_4070_);
v___x_4098_ = v_reuseFailAlloc_4099_;
goto v_reusejp_4097_;
}
v_reusejp_4097_:
{
v_k_4032_ = v___x_4098_;
v___y_4033_ = v___y_4071_;
v___y_4034_ = v___y_4072_;
v___y_4035_ = v___y_4073_;
v___y_4036_ = v___y_4074_;
v___y_4037_ = v___y_4075_;
v___y_4038_ = v___y_4076_;
goto v___jp_4031_;
}
}
}
else
{
lean_dec_ref(v_k_4070_);
lean_dec_ref(v_decl_4020_);
v_k_4032_ = v_code_4019_;
v___y_4033_ = v___y_4071_;
v___y_4034_ = v___y_4072_;
v___y_4035_ = v___y_4073_;
v___y_4036_ = v___y_4074_;
v___y_4037_ = v___y_4075_;
v___y_4038_ = v___y_4076_;
goto v___jp_4031_;
}
}
}
else
{
lean_object* v___x_4103_; lean_object* v___x_4104_; 
lean_dec_ref(v_k_4070_);
lean_dec_ref(v_decl_4020_);
lean_dec_ref(v_code_4019_);
v___x_4103_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4104_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4103_);
v_k_4032_ = v___x_4104_;
v___y_4033_ = v___y_4071_;
v___y_4034_ = v___y_4072_;
v___y_4035_ = v___y_4073_;
v___y_4036_ = v___y_4074_;
v___y_4037_ = v___y_4075_;
v___y_4038_ = v___y_4076_;
goto v___jp_4031_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___boxed(lean_object* v_code_4520_, lean_object* v_decl_4521_, lean_object* v_k_4522_, lean_object* v_a_4523_, lean_object* v_a_4524_, lean_object* v_a_4525_, lean_object* v_a_4526_, lean_object* v_a_4527_, lean_object* v_a_4528_, lean_object* v_a_4529_){
_start:
{
lean_object* v_res_4530_; 
v_res_4530_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(v_code_4520_, v_decl_4521_, v_k_4522_, v_a_4523_, v_a_4524_, v_a_4525_, v_a_4526_, v_a_4527_, v_a_4528_);
lean_dec(v_a_4528_);
lean_dec_ref(v_a_4527_);
lean_dec(v_a_4526_);
lean_dec_ref(v_a_4525_);
lean_dec(v_a_4524_);
lean_dec_ref(v_a_4523_);
return v_res_4530_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0(void){
_start:
{
lean_object* v___x_4531_; 
v___x_4531_ = l_Lean_Compiler_LCNF_instInhabitedFunDecl_default__1___redArg();
return v___x_4531_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5(lean_object* v_msg_4532_){
_start:
{
lean_object* v___x_4533_; lean_object* v___x_4534_; 
v___x_4533_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0);
v___x_4534_ = lean_panic_fn_borrowed(v___x_4533_, v_msg_4532_);
return v___x_4534_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(lean_object* v_a_4535_, lean_object* v_b_4536_, lean_object* v_x_4537_){
_start:
{
if (lean_obj_tag(v_x_4537_) == 0)
{
lean_dec(v_b_4536_);
lean_dec(v_a_4535_);
return v_x_4537_;
}
else
{
lean_object* v_key_4538_; lean_object* v_value_4539_; lean_object* v_tail_4540_; lean_object* v___x_4542_; uint8_t v_isShared_4543_; uint8_t v_isSharedCheck_4552_; 
v_key_4538_ = lean_ctor_get(v_x_4537_, 0);
v_value_4539_ = lean_ctor_get(v_x_4537_, 1);
v_tail_4540_ = lean_ctor_get(v_x_4537_, 2);
v_isSharedCheck_4552_ = !lean_is_exclusive(v_x_4537_);
if (v_isSharedCheck_4552_ == 0)
{
v___x_4542_ = v_x_4537_;
v_isShared_4543_ = v_isSharedCheck_4552_;
goto v_resetjp_4541_;
}
else
{
lean_inc(v_tail_4540_);
lean_inc(v_value_4539_);
lean_inc(v_key_4538_);
lean_dec(v_x_4537_);
v___x_4542_ = lean_box(0);
v_isShared_4543_ = v_isSharedCheck_4552_;
goto v_resetjp_4541_;
}
v_resetjp_4541_:
{
uint8_t v___x_4544_; 
v___x_4544_ = l_Lean_instBEqFVarId_beq(v_key_4538_, v_a_4535_);
if (v___x_4544_ == 0)
{
lean_object* v___x_4545_; lean_object* v___x_4547_; 
v___x_4545_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(v_a_4535_, v_b_4536_, v_tail_4540_);
if (v_isShared_4543_ == 0)
{
lean_ctor_set(v___x_4542_, 2, v___x_4545_);
v___x_4547_ = v___x_4542_;
goto v_reusejp_4546_;
}
else
{
lean_object* v_reuseFailAlloc_4548_; 
v_reuseFailAlloc_4548_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4548_, 0, v_key_4538_);
lean_ctor_set(v_reuseFailAlloc_4548_, 1, v_value_4539_);
lean_ctor_set(v_reuseFailAlloc_4548_, 2, v___x_4545_);
v___x_4547_ = v_reuseFailAlloc_4548_;
goto v_reusejp_4546_;
}
v_reusejp_4546_:
{
return v___x_4547_;
}
}
else
{
lean_object* v___x_4550_; 
lean_dec(v_value_4539_);
lean_dec(v_key_4538_);
if (v_isShared_4543_ == 0)
{
lean_ctor_set(v___x_4542_, 1, v_b_4536_);
lean_ctor_set(v___x_4542_, 0, v_a_4535_);
v___x_4550_ = v___x_4542_;
goto v_reusejp_4549_;
}
else
{
lean_object* v_reuseFailAlloc_4551_; 
v_reuseFailAlloc_4551_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4551_, 0, v_a_4535_);
lean_ctor_set(v_reuseFailAlloc_4551_, 1, v_b_4536_);
lean_ctor_set(v_reuseFailAlloc_4551_, 2, v_tail_4540_);
v___x_4550_ = v_reuseFailAlloc_4551_;
goto v_reusejp_4549_;
}
v_reusejp_4549_:
{
return v___x_4550_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(lean_object* v_m_4553_, lean_object* v_a_4554_, lean_object* v_b_4555_){
_start:
{
lean_object* v_size_4556_; lean_object* v_buckets_4557_; lean_object* v___x_4559_; uint8_t v_isShared_4560_; uint8_t v_isSharedCheck_4600_; 
v_size_4556_ = lean_ctor_get(v_m_4553_, 0);
v_buckets_4557_ = lean_ctor_get(v_m_4553_, 1);
v_isSharedCheck_4600_ = !lean_is_exclusive(v_m_4553_);
if (v_isSharedCheck_4600_ == 0)
{
v___x_4559_ = v_m_4553_;
v_isShared_4560_ = v_isSharedCheck_4600_;
goto v_resetjp_4558_;
}
else
{
lean_inc(v_buckets_4557_);
lean_inc(v_size_4556_);
lean_dec(v_m_4553_);
v___x_4559_ = lean_box(0);
v_isShared_4560_ = v_isSharedCheck_4600_;
goto v_resetjp_4558_;
}
v_resetjp_4558_:
{
lean_object* v___x_4561_; uint64_t v___x_4562_; uint64_t v___x_4563_; uint64_t v___x_4564_; uint64_t v_fold_4565_; uint64_t v___x_4566_; uint64_t v___x_4567_; uint64_t v___x_4568_; size_t v___x_4569_; size_t v___x_4570_; size_t v___x_4571_; size_t v___x_4572_; size_t v___x_4573_; lean_object* v_bkt_4574_; uint8_t v___x_4575_; 
v___x_4561_ = lean_array_get_size(v_buckets_4557_);
v___x_4562_ = l_Lean_instHashableFVarId_hash(v_a_4554_);
v___x_4563_ = 32ULL;
v___x_4564_ = lean_uint64_shift_right(v___x_4562_, v___x_4563_);
v_fold_4565_ = lean_uint64_xor(v___x_4562_, v___x_4564_);
v___x_4566_ = 16ULL;
v___x_4567_ = lean_uint64_shift_right(v_fold_4565_, v___x_4566_);
v___x_4568_ = lean_uint64_xor(v_fold_4565_, v___x_4567_);
v___x_4569_ = lean_uint64_to_usize(v___x_4568_);
v___x_4570_ = lean_usize_of_nat(v___x_4561_);
v___x_4571_ = ((size_t)1ULL);
v___x_4572_ = lean_usize_sub(v___x_4570_, v___x_4571_);
v___x_4573_ = lean_usize_land(v___x_4569_, v___x_4572_);
v_bkt_4574_ = lean_array_uget_borrowed(v_buckets_4557_, v___x_4573_);
v___x_4575_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_4554_, v_bkt_4574_);
if (v___x_4575_ == 0)
{
lean_object* v___x_4576_; lean_object* v_size_x27_4577_; lean_object* v___x_4578_; lean_object* v_buckets_x27_4579_; lean_object* v___x_4580_; lean_object* v___x_4581_; lean_object* v___x_4582_; lean_object* v___x_4583_; lean_object* v___x_4584_; uint8_t v___x_4585_; 
v___x_4576_ = lean_unsigned_to_nat(1u);
v_size_x27_4577_ = lean_nat_add(v_size_4556_, v___x_4576_);
lean_dec(v_size_4556_);
lean_inc(v_bkt_4574_);
v___x_4578_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4578_, 0, v_a_4554_);
lean_ctor_set(v___x_4578_, 1, v_b_4555_);
lean_ctor_set(v___x_4578_, 2, v_bkt_4574_);
v_buckets_x27_4579_ = lean_array_uset(v_buckets_4557_, v___x_4573_, v___x_4578_);
v___x_4580_ = lean_unsigned_to_nat(4u);
v___x_4581_ = lean_nat_mul(v_size_x27_4577_, v___x_4580_);
v___x_4582_ = lean_unsigned_to_nat(3u);
v___x_4583_ = lean_nat_div(v___x_4581_, v___x_4582_);
lean_dec(v___x_4581_);
v___x_4584_ = lean_array_get_size(v_buckets_x27_4579_);
v___x_4585_ = lean_nat_dec_le(v___x_4583_, v___x_4584_);
lean_dec(v___x_4583_);
if (v___x_4585_ == 0)
{
lean_object* v_val_4586_; lean_object* v___x_4588_; 
v_val_4586_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1___redArg(v_buckets_x27_4579_);
if (v_isShared_4560_ == 0)
{
lean_ctor_set(v___x_4559_, 1, v_val_4586_);
lean_ctor_set(v___x_4559_, 0, v_size_x27_4577_);
v___x_4588_ = v___x_4559_;
goto v_reusejp_4587_;
}
else
{
lean_object* v_reuseFailAlloc_4589_; 
v_reuseFailAlloc_4589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4589_, 0, v_size_x27_4577_);
lean_ctor_set(v_reuseFailAlloc_4589_, 1, v_val_4586_);
v___x_4588_ = v_reuseFailAlloc_4589_;
goto v_reusejp_4587_;
}
v_reusejp_4587_:
{
return v___x_4588_;
}
}
else
{
lean_object* v___x_4591_; 
if (v_isShared_4560_ == 0)
{
lean_ctor_set(v___x_4559_, 1, v_buckets_x27_4579_);
lean_ctor_set(v___x_4559_, 0, v_size_x27_4577_);
v___x_4591_ = v___x_4559_;
goto v_reusejp_4590_;
}
else
{
lean_object* v_reuseFailAlloc_4592_; 
v_reuseFailAlloc_4592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4592_, 0, v_size_x27_4577_);
lean_ctor_set(v_reuseFailAlloc_4592_, 1, v_buckets_x27_4579_);
v___x_4591_ = v_reuseFailAlloc_4592_;
goto v_reusejp_4590_;
}
v_reusejp_4590_:
{
return v___x_4591_;
}
}
}
else
{
lean_object* v___x_4593_; lean_object* v_buckets_x27_4594_; lean_object* v___x_4595_; lean_object* v___x_4596_; lean_object* v___x_4598_; 
lean_inc(v_bkt_4574_);
v___x_4593_ = lean_box(0);
v_buckets_x27_4594_ = lean_array_uset(v_buckets_4557_, v___x_4573_, v___x_4593_);
v___x_4595_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(v_a_4554_, v_b_4555_, v_bkt_4574_);
v___x_4596_ = lean_array_uset(v_buckets_x27_4594_, v___x_4573_, v___x_4595_);
if (v_isShared_4560_ == 0)
{
lean_ctor_set(v___x_4559_, 1, v___x_4596_);
v___x_4598_ = v___x_4559_;
goto v_reusejp_4597_;
}
else
{
lean_object* v_reuseFailAlloc_4599_; 
v_reuseFailAlloc_4599_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4599_, 0, v_size_4556_);
lean_ctor_set(v_reuseFailAlloc_4599_, 1, v___x_4596_);
v___x_4598_ = v_reuseFailAlloc_4599_;
goto v_reusejp_4597_;
}
v_reusejp_4597_:
{
return v___x_4598_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__2(lean_object* v_a_4601_, lean_object* v_a_4602_){
_start:
{
if (lean_obj_tag(v_a_4601_) == 0)
{
lean_object* v___x_4603_; 
v___x_4603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4603_, 0, v_a_4602_);
return v___x_4603_;
}
else
{
lean_object* v_key_4604_; lean_object* v_value_4605_; lean_object* v_tail_4606_; lean_object* v_r_4607_; 
v_key_4604_ = lean_ctor_get(v_a_4601_, 0);
lean_inc(v_key_4604_);
v_value_4605_ = lean_ctor_get(v_a_4601_, 1);
lean_inc(v_value_4605_);
v_tail_4606_ = lean_ctor_get(v_a_4601_, 2);
lean_inc(v_tail_4606_);
lean_dec_ref_known(v_a_4601_, 3);
v_r_4607_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(v_a_4602_, v_key_4604_, v_value_4605_);
v_a_4601_ = v_tail_4606_;
v_a_4602_ = v_r_4607_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(lean_object* v_as_4609_, size_t v_sz_4610_, size_t v_i_4611_, lean_object* v_b_4612_){
_start:
{
uint8_t v___x_4613_; 
v___x_4613_ = lean_usize_dec_lt(v_i_4611_, v_sz_4610_);
if (v___x_4613_ == 0)
{
return v_b_4612_;
}
else
{
lean_object* v_a_4614_; lean_object* v___x_4615_; 
v_a_4614_ = lean_array_uget_borrowed(v_as_4609_, v_i_4611_);
lean_inc(v_a_4614_);
v___x_4615_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__2(v_a_4614_, v_b_4612_);
if (lean_obj_tag(v___x_4615_) == 0)
{
lean_object* v_a_4616_; 
v_a_4616_ = lean_ctor_get(v___x_4615_, 0);
lean_inc(v_a_4616_);
lean_dec_ref_known(v___x_4615_, 1);
return v_a_4616_;
}
else
{
lean_object* v_a_4617_; size_t v___x_4618_; size_t v___x_4619_; 
v_a_4617_ = lean_ctor_get(v___x_4615_, 0);
lean_inc(v_a_4617_);
lean_dec_ref_known(v___x_4615_, 1);
v___x_4618_ = ((size_t)1ULL);
v___x_4619_ = lean_usize_add(v_i_4611_, v___x_4618_);
v_i_4611_ = v___x_4619_;
v_b_4612_ = v_a_4617_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3___boxed(lean_object* v_as_4621_, lean_object* v_sz_4622_, lean_object* v_i_4623_, lean_object* v_b_4624_){
_start:
{
size_t v_sz_boxed_4625_; size_t v_i_boxed_4626_; lean_object* v_res_4627_; 
v_sz_boxed_4625_ = lean_unbox_usize(v_sz_4622_);
lean_dec(v_sz_4622_);
v_i_boxed_4626_ = lean_unbox_usize(v_i_4623_);
lean_dec(v_i_4623_);
v_res_4627_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(v_as_4621_, v_sz_boxed_4625_, v_i_boxed_4626_, v_b_4624_);
lean_dec_ref(v_as_4621_);
return v_res_4627_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(lean_object* v_m_4628_, lean_object* v_l_4629_){
_start:
{
lean_object* v_buckets_4630_; size_t v_sz_4631_; size_t v___x_4632_; lean_object* v___x_4633_; 
v_buckets_4630_ = lean_ctor_get(v_l_4629_, 1);
v_sz_4631_ = lean_array_size(v_buckets_4630_);
v___x_4632_ = ((size_t)0ULL);
v___x_4633_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(v_buckets_4630_, v_sz_4631_, v___x_4632_, v_m_4628_);
return v___x_4633_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1___boxed(lean_object* v_m_4634_, lean_object* v_l_4635_){
_start:
{
lean_object* v_res_4636_; 
v_res_4636_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(v_m_4634_, v_l_4635_);
lean_dec_ref(v_l_4635_);
return v_res_4636_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__0(lean_object* v_a_4637_, lean_object* v_a_4638_){
_start:
{
if (lean_obj_tag(v_a_4637_) == 0)
{
lean_object* v___x_4639_; 
v___x_4639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4639_, 0, v_a_4638_);
return v___x_4639_;
}
else
{
lean_object* v_key_4640_; lean_object* v_value_4641_; lean_object* v_tail_4642_; lean_object* v_r_4643_; 
v_key_4640_ = lean_ctor_get(v_a_4637_, 0);
lean_inc(v_key_4640_);
v_value_4641_ = lean_ctor_get(v_a_4637_, 1);
lean_inc(v_value_4641_);
v_tail_4642_ = lean_ctor_get(v_a_4637_, 2);
lean_inc(v_tail_4642_);
lean_dec_ref_known(v_a_4637_, 3);
v_r_4643_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_a_4638_, v_key_4640_, v_value_4641_);
v_a_4637_ = v_tail_4642_;
v_a_4638_ = v_r_4643_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(lean_object* v_as_4645_, size_t v_sz_4646_, size_t v_i_4647_, lean_object* v_b_4648_){
_start:
{
uint8_t v___x_4649_; 
v___x_4649_ = lean_usize_dec_lt(v_i_4647_, v_sz_4646_);
if (v___x_4649_ == 0)
{
return v_b_4648_;
}
else
{
lean_object* v_a_4650_; lean_object* v___x_4651_; 
v_a_4650_ = lean_array_uget_borrowed(v_as_4645_, v_i_4647_);
lean_inc(v_a_4650_);
v___x_4651_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__0(v_a_4650_, v_b_4648_);
if (lean_obj_tag(v___x_4651_) == 0)
{
lean_object* v_a_4652_; 
v_a_4652_ = lean_ctor_get(v___x_4651_, 0);
lean_inc(v_a_4652_);
lean_dec_ref_known(v___x_4651_, 1);
return v_a_4652_;
}
else
{
lean_object* v_a_4653_; size_t v___x_4654_; size_t v___x_4655_; 
v_a_4653_ = lean_ctor_get(v___x_4651_, 0);
lean_inc(v_a_4653_);
lean_dec_ref_known(v___x_4651_, 1);
v___x_4654_ = ((size_t)1ULL);
v___x_4655_ = lean_usize_add(v_i_4647_, v___x_4654_);
v_i_4647_ = v___x_4655_;
v_b_4648_ = v_a_4653_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2___boxed(lean_object* v_as_4657_, lean_object* v_sz_4658_, lean_object* v_i_4659_, lean_object* v_b_4660_){
_start:
{
size_t v_sz_boxed_4661_; size_t v_i_boxed_4662_; lean_object* v_res_4663_; 
v_sz_boxed_4661_ = lean_unbox_usize(v_sz_4658_);
lean_dec(v_sz_4658_);
v_i_boxed_4662_ = lean_unbox_usize(v_i_4659_);
lean_dec(v_i_4659_);
v_res_4663_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(v_as_4657_, v_sz_boxed_4661_, v_i_boxed_4662_, v_b_4660_);
lean_dec_ref(v_as_4657_);
return v_res_4663_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(lean_object* v_as_4664_, size_t v_i_4665_, size_t v_stop_4666_, lean_object* v_b_4667_){
_start:
{
lean_object* v___y_4669_; lean_object* v___y_4670_; uint8_t v___x_4675_; 
v___x_4675_ = lean_usize_dec_eq(v_i_4665_, v_stop_4666_);
if (v___x_4675_ == 0)
{
lean_object* v___x_4676_; lean_object* v_snd_4677_; lean_object* v_vars_4678_; lean_object* v_borrows_4679_; lean_object* v_vars_4680_; lean_object* v_borrows_4681_; lean_object* v___y_4683_; lean_object* v_size_4696_; lean_object* v_buckets_4697_; lean_object* v_size_4698_; uint8_t v___x_4699_; 
v___x_4676_ = lean_array_uget_borrowed(v_as_4664_, v_i_4665_);
v_snd_4677_ = lean_ctor_get(v___x_4676_, 1);
v_vars_4678_ = lean_ctor_get(v_b_4667_, 0);
lean_inc_ref(v_vars_4678_);
v_borrows_4679_ = lean_ctor_get(v_b_4667_, 1);
lean_inc_ref(v_borrows_4679_);
lean_dec_ref(v_b_4667_);
v_vars_4680_ = lean_ctor_get(v_snd_4677_, 0);
v_borrows_4681_ = lean_ctor_get(v_snd_4677_, 1);
v_size_4696_ = lean_ctor_get(v_vars_4678_, 0);
v_buckets_4697_ = lean_ctor_get(v_vars_4678_, 1);
v_size_4698_ = lean_ctor_get(v_vars_4680_, 0);
v___x_4699_ = lean_nat_dec_le(v_size_4696_, v_size_4698_);
if (v___x_4699_ == 0)
{
lean_object* v___x_4700_; uint8_t v___x_4701_; 
v___x_4700_ = lean_unsigned_to_nat(0u);
v___x_4701_ = lean_nat_dec_eq(v_size_4698_, v___x_4700_);
if (v___x_4701_ == 0)
{
lean_object* v___x_4702_; 
v___x_4702_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(v_vars_4678_, v_vars_4680_);
v___y_4683_ = v___x_4702_;
goto v___jp_4682_;
}
else
{
v___y_4683_ = v_vars_4678_;
goto v___jp_4682_;
}
}
else
{
lean_object* v___x_4703_; uint8_t v___x_4704_; 
lean_inc_ref(v_buckets_4697_);
lean_inc(v_size_4696_);
lean_dec_ref(v_vars_4678_);
v___x_4703_ = lean_unsigned_to_nat(0u);
v___x_4704_ = lean_nat_dec_eq(v_size_4696_, v___x_4703_);
lean_dec(v_size_4696_);
if (v___x_4704_ == 0)
{
size_t v_sz_4705_; size_t v___x_4706_; lean_object* v___x_4707_; 
v_sz_4705_ = lean_array_size(v_buckets_4697_);
v___x_4706_ = ((size_t)0ULL);
lean_inc_ref(v_vars_4680_);
v___x_4707_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(v_buckets_4697_, v_sz_4705_, v___x_4706_, v_vars_4680_);
lean_dec_ref(v_buckets_4697_);
v___y_4683_ = v___x_4707_;
goto v___jp_4682_;
}
else
{
lean_dec_ref(v_buckets_4697_);
lean_inc_ref(v_vars_4680_);
v___y_4683_ = v_vars_4680_;
goto v___jp_4682_;
}
}
v___jp_4682_:
{
lean_object* v_size_4684_; lean_object* v_buckets_4685_; lean_object* v_size_4686_; uint8_t v___x_4687_; 
v_size_4684_ = lean_ctor_get(v_borrows_4679_, 0);
v_buckets_4685_ = lean_ctor_get(v_borrows_4679_, 1);
v_size_4686_ = lean_ctor_get(v_borrows_4681_, 0);
v___x_4687_ = lean_nat_dec_le(v_size_4684_, v_size_4686_);
if (v___x_4687_ == 0)
{
lean_object* v___x_4688_; uint8_t v___x_4689_; 
v___x_4688_ = lean_unsigned_to_nat(0u);
v___x_4689_ = lean_nat_dec_eq(v_size_4686_, v___x_4688_);
if (v___x_4689_ == 0)
{
lean_object* v___x_4690_; 
v___x_4690_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(v_borrows_4679_, v_borrows_4681_);
v___y_4669_ = v___y_4683_;
v___y_4670_ = v___x_4690_;
goto v___jp_4668_;
}
else
{
v___y_4669_ = v___y_4683_;
v___y_4670_ = v_borrows_4679_;
goto v___jp_4668_;
}
}
else
{
lean_object* v___x_4691_; uint8_t v___x_4692_; 
lean_inc_ref(v_buckets_4685_);
lean_inc(v_size_4684_);
lean_dec_ref(v_borrows_4679_);
v___x_4691_ = lean_unsigned_to_nat(0u);
v___x_4692_ = lean_nat_dec_eq(v_size_4684_, v___x_4691_);
lean_dec(v_size_4684_);
if (v___x_4692_ == 0)
{
size_t v_sz_4693_; size_t v___x_4694_; lean_object* v___x_4695_; 
v_sz_4693_ = lean_array_size(v_buckets_4685_);
v___x_4694_ = ((size_t)0ULL);
lean_inc_ref(v_borrows_4681_);
v___x_4695_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(v_buckets_4685_, v_sz_4693_, v___x_4694_, v_borrows_4681_);
lean_dec_ref(v_buckets_4685_);
v___y_4669_ = v___y_4683_;
v___y_4670_ = v___x_4695_;
goto v___jp_4668_;
}
else
{
lean_dec_ref(v_buckets_4685_);
lean_inc_ref(v_borrows_4681_);
v___y_4669_ = v___y_4683_;
v___y_4670_ = v_borrows_4681_;
goto v___jp_4668_;
}
}
}
}
else
{
return v_b_4667_;
}
v___jp_4668_:
{
lean_object* v___x_4671_; size_t v___x_4672_; size_t v___x_4673_; 
v___x_4671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4671_, 0, v___y_4669_);
lean_ctor_set(v___x_4671_, 1, v___y_4670_);
v___x_4672_ = ((size_t)1ULL);
v___x_4673_ = lean_usize_add(v_i_4665_, v___x_4672_);
v_i_4665_ = v___x_4673_;
v_b_4667_ = v___x_4671_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8___boxed(lean_object* v_as_4708_, lean_object* v_i_4709_, lean_object* v_stop_4710_, lean_object* v_b_4711_){
_start:
{
size_t v_i_boxed_4712_; size_t v_stop_boxed_4713_; lean_object* v_res_4714_; 
v_i_boxed_4712_ = lean_unbox_usize(v_i_4709_);
lean_dec(v_i_4709_);
v_stop_boxed_4713_ = lean_unbox_usize(v_stop_4710_);
lean_dec(v_stop_4710_);
v_res_4714_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(v_as_4708_, v_i_boxed_4712_, v_stop_boxed_4713_, v_b_4711_);
lean_dec_ref(v_as_4708_);
return v_res_4714_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(lean_object* v_as_4715_, size_t v_i_4716_, size_t v_stop_4717_, lean_object* v_b_4718_){
_start:
{
lean_object* v___y_4720_; uint8_t v___x_4724_; 
v___x_4724_ = lean_usize_dec_eq(v_i_4716_, v_stop_4717_);
if (v___x_4724_ == 0)
{
lean_object* v_resetTargets_4725_; lean_object* v_unconditionalBorrows_4726_; lean_object* v_derivedValMap_4727_; lean_object* v_varMap_4728_; lean_object* v_jpLiveVarMap_4729_; lean_object* v_idx_4730_; lean_object* v___x_4732_; uint8_t v_isShared_4733_; uint8_t v_isSharedCheck_4751_; 
v_resetTargets_4725_ = lean_ctor_get(v_b_4718_, 0);
v_unconditionalBorrows_4726_ = lean_ctor_get(v_b_4718_, 1);
v_derivedValMap_4727_ = lean_ctor_get(v_b_4718_, 2);
v_varMap_4728_ = lean_ctor_get(v_b_4718_, 3);
v_jpLiveVarMap_4729_ = lean_ctor_get(v_b_4718_, 4);
v_idx_4730_ = lean_ctor_get(v_b_4718_, 5);
v_isSharedCheck_4751_ = !lean_is_exclusive(v_b_4718_);
if (v_isSharedCheck_4751_ == 0)
{
v___x_4732_ = v_b_4718_;
v_isShared_4733_ = v_isSharedCheck_4751_;
goto v_resetjp_4731_;
}
else
{
lean_inc(v_idx_4730_);
lean_inc(v_jpLiveVarMap_4729_);
lean_inc(v_varMap_4728_);
lean_inc(v_derivedValMap_4727_);
lean_inc(v_unconditionalBorrows_4726_);
lean_inc(v_resetTargets_4725_);
lean_dec(v_b_4718_);
v___x_4732_ = lean_box(0);
v_isShared_4733_ = v_isSharedCheck_4751_;
goto v_resetjp_4731_;
}
v_resetjp_4731_:
{
lean_object* v___x_4734_; lean_object* v_fvarId_4735_; lean_object* v_type_4736_; uint8_t v_borrow_4737_; uint8_t v___x_4738_; uint8_t v___x_4739_; lean_object* v___x_4740_; lean_object* v___x_4741_; lean_object* v_varMap_4742_; lean_object* v___x_4743_; lean_object* v___x_4744_; lean_object* v_ctx_4746_; 
v___x_4734_ = lean_array_uget_borrowed(v_as_4715_, v_i_4716_);
v_fvarId_4735_ = lean_ctor_get(v___x_4734_, 0);
v_type_4736_ = lean_ctor_get(v___x_4734_, 2);
v_borrow_4737_ = lean_ctor_get_uint8(v___x_4734_, sizeof(void*)*3);
v___x_4738_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_4736_);
v___x_4739_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_4736_);
v___x_4740_ = lean_box(0);
lean_inc(v_idx_4730_);
v___x_4741_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_4741_, 0, v_idx_4730_);
lean_ctor_set(v___x_4741_, 1, v___x_4740_);
lean_ctor_set_uint8(v___x_4741_, sizeof(void*)*2, v___x_4738_);
lean_ctor_set_uint8(v___x_4741_, sizeof(void*)*2 + 1, v___x_4739_);
lean_ctor_set_uint8(v___x_4741_, sizeof(void*)*2 + 2, v___x_4724_);
lean_inc(v_fvarId_4735_);
v_varMap_4742_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_4735_, v___x_4741_, v_varMap_4728_);
v___x_4743_ = lean_unsigned_to_nat(1u);
v___x_4744_ = lean_nat_add(v_idx_4730_, v___x_4743_);
lean_dec(v_idx_4730_);
if (v_isShared_4733_ == 0)
{
lean_ctor_set(v___x_4732_, 5, v___x_4744_);
lean_ctor_set(v___x_4732_, 3, v_varMap_4742_);
v_ctx_4746_ = v___x_4732_;
goto v_reusejp_4745_;
}
else
{
lean_object* v_reuseFailAlloc_4750_; 
v_reuseFailAlloc_4750_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_4750_, 0, v_resetTargets_4725_);
lean_ctor_set(v_reuseFailAlloc_4750_, 1, v_unconditionalBorrows_4726_);
lean_ctor_set(v_reuseFailAlloc_4750_, 2, v_derivedValMap_4727_);
lean_ctor_set(v_reuseFailAlloc_4750_, 3, v_varMap_4742_);
lean_ctor_set(v_reuseFailAlloc_4750_, 4, v_jpLiveVarMap_4729_);
lean_ctor_set(v_reuseFailAlloc_4750_, 5, v___x_4744_);
v_ctx_4746_ = v_reuseFailAlloc_4750_;
goto v_reusejp_4745_;
}
v_reusejp_4745_:
{
lean_object* v___x_4747_; lean_object* v_ctx_4748_; 
v___x_4747_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
lean_inc(v_fvarId_4735_);
v_ctx_4748_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_4746_, v___x_4747_, v_fvarId_4735_);
if (v_borrow_4737_ == 0)
{
v___y_4720_ = v_ctx_4748_;
goto v___jp_4719_;
}
else
{
if (v___x_4738_ == 0)
{
v___y_4720_ = v_ctx_4748_;
goto v___jp_4719_;
}
else
{
lean_object* v___x_4749_; 
lean_inc(v_fvarId_4735_);
v___x_4749_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(v_ctx_4748_, v_fvarId_4735_);
v___y_4720_ = v___x_4749_;
goto v___jp_4719_;
}
}
}
}
}
else
{
return v_b_4718_;
}
v___jp_4719_:
{
size_t v___x_4721_; size_t v___x_4722_; 
v___x_4721_ = ((size_t)1ULL);
v___x_4722_ = lean_usize_add(v_i_4716_, v___x_4721_);
v_i_4716_ = v___x_4722_;
v_b_4718_ = v___y_4720_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3___boxed(lean_object* v_as_4752_, lean_object* v_i_4753_, lean_object* v_stop_4754_, lean_object* v_b_4755_){
_start:
{
size_t v_i_boxed_4756_; size_t v_stop_boxed_4757_; lean_object* v_res_4758_; 
v_i_boxed_4756_ = lean_unbox_usize(v_i_4753_);
lean_dec(v_i_4753_);
v_stop_boxed_4757_ = lean_unbox_usize(v_stop_4754_);
lean_dec(v_stop_4754_);
v_res_4758_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_as_4752_, v_i_boxed_4756_, v_stop_boxed_4757_, v_b_4755_);
lean_dec_ref(v_as_4752_);
return v_res_4758_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4_spec__7(lean_object* v_msg_4759_){
_start:
{
lean_object* v___x_4760_; lean_object* v___x_4761_; 
v___x_4760_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
v___x_4761_ = lean_panic_fn_borrowed(v___x_4760_, v_msg_4759_);
return v___x_4761_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(lean_object* v_t_4762_, lean_object* v_k_4763_){
_start:
{
if (lean_obj_tag(v_t_4762_) == 0)
{
lean_object* v_k_4764_; lean_object* v_v_4765_; lean_object* v_l_4766_; lean_object* v_r_4767_; uint8_t v___x_4768_; 
v_k_4764_ = lean_ctor_get(v_t_4762_, 1);
v_v_4765_ = lean_ctor_get(v_t_4762_, 2);
v_l_4766_ = lean_ctor_get(v_t_4762_, 3);
v_r_4767_ = lean_ctor_get(v_t_4762_, 4);
v___x_4768_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4763_, v_k_4764_);
switch(v___x_4768_)
{
case 0:
{
v_t_4762_ = v_l_4766_;
goto _start;
}
case 1:
{
lean_inc(v_v_4765_);
return v_v_4765_;
}
default: 
{
v_t_4762_ = v_r_4767_;
goto _start;
}
}
}
else
{
lean_object* v___x_4771_; lean_object* v___x_4772_; 
v___x_4771_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3);
v___x_4772_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4_spec__7(v___x_4771_);
return v___x_4772_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4___boxed(lean_object* v_t_4773_, lean_object* v_k_4774_){
_start:
{
lean_object* v_res_4775_; 
v_res_4775_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(v_t_4773_, v_k_4774_);
lean_dec(v_k_4774_);
lean_dec(v_t_4773_);
return v_res_4775_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(lean_object* v_discr_4776_, size_t v_sz_4777_, size_t v_i_4778_, lean_object* v_bs_4779_, lean_object* v___y_4780_, lean_object* v___y_4781_, lean_object* v___y_4782_, lean_object* v___y_4783_, lean_object* v___y_4784_, lean_object* v___y_4785_){
_start:
{
uint8_t v___x_4787_; 
v___x_4787_ = lean_usize_dec_lt(v_i_4778_, v_sz_4777_);
if (v___x_4787_ == 0)
{
lean_object* v___x_4788_; 
lean_dec(v_discr_4776_);
v___x_4788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4788_, 0, v_bs_4779_);
return v___x_4788_;
}
else
{
lean_object* v_v_4789_; lean_object* v_fst_4790_; lean_object* v_snd_4791_; lean_object* v___x_4792_; lean_object* v_bs_x27_4793_; lean_object* v_a_4795_; 
v_v_4789_ = lean_array_uget_borrowed(v_bs_4779_, v_i_4778_);
v_fst_4790_ = lean_ctor_get(v_v_4789_, 0);
lean_inc(v_fst_4790_);
v_snd_4791_ = lean_ctor_get(v_v_4789_, 1);
lean_inc(v_snd_4791_);
v___x_4792_ = lean_unsigned_to_nat(0u);
v_bs_x27_4793_ = lean_array_uset(v_bs_4779_, v_i_4778_, v___x_4792_);
if (lean_obj_tag(v_fst_4790_) == 1)
{
lean_object* v_info_4800_; lean_object* v_code_4801_; lean_object* v_resetTargets_4802_; lean_object* v_unconditionalBorrows_4803_; lean_object* v_derivedValMap_4804_; lean_object* v_varMap_4805_; lean_object* v_jpLiveVarMap_4806_; lean_object* v_idx_4807_; lean_object* v___y_4809_; lean_object* v___x_4824_; 
v_info_4800_ = lean_ctor_get(v_fst_4790_, 0);
v_code_4801_ = lean_ctor_get(v_fst_4790_, 1);
v_resetTargets_4802_ = lean_ctor_get(v___y_4780_, 0);
v_unconditionalBorrows_4803_ = lean_ctor_get(v___y_4780_, 1);
v_derivedValMap_4804_ = lean_ctor_get(v___y_4780_, 2);
v_varMap_4805_ = lean_ctor_get(v___y_4780_, 3);
v_jpLiveVarMap_4806_ = lean_ctor_get(v___y_4780_, 4);
v_idx_4807_ = lean_ctor_get(v___y_4780_, 5);
v___x_4824_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_varMap_4805_, v_discr_4776_);
if (lean_obj_tag(v___x_4824_) == 0)
{
lean_inc(v_varMap_4805_);
v___y_4809_ = v_varMap_4805_;
goto v___jp_4808_;
}
else
{
lean_object* v_val_4825_; lean_object* v___x_4827_; uint8_t v_isShared_4828_; uint8_t v_isSharedCheck_4846_; 
v_val_4825_ = lean_ctor_get(v___x_4824_, 0);
v_isSharedCheck_4846_ = !lean_is_exclusive(v___x_4824_);
if (v_isSharedCheck_4846_ == 0)
{
v___x_4827_ = v___x_4824_;
v_isShared_4828_ = v_isSharedCheck_4846_;
goto v_resetjp_4826_;
}
else
{
lean_inc(v_val_4825_);
lean_dec(v___x_4824_);
v___x_4827_ = lean_box(0);
v_isShared_4828_ = v_isSharedCheck_4846_;
goto v_resetjp_4826_;
}
v_resetjp_4826_:
{
uint8_t v_persistent_4829_; lean_object* v___x_4831_; uint8_t v_isShared_4832_; uint8_t v_isSharedCheck_4843_; 
v_persistent_4829_ = lean_ctor_get_uint8(v_val_4825_, sizeof(void*)*2 + 2);
v_isSharedCheck_4843_ = !lean_is_exclusive(v_val_4825_);
if (v_isSharedCheck_4843_ == 0)
{
lean_object* v_unused_4844_; lean_object* v_unused_4845_; 
v_unused_4844_ = lean_ctor_get(v_val_4825_, 1);
lean_dec(v_unused_4844_);
v_unused_4845_ = lean_ctor_get(v_val_4825_, 0);
lean_dec(v_unused_4845_);
v___x_4831_ = v_val_4825_;
v_isShared_4832_ = v_isSharedCheck_4843_;
goto v_resetjp_4830_;
}
else
{
lean_dec(v_val_4825_);
v___x_4831_ = lean_box(0);
v_isShared_4832_ = v_isSharedCheck_4843_;
goto v_resetjp_4830_;
}
v_resetjp_4830_:
{
uint8_t v___x_4833_; lean_object* v___x_4834_; lean_object* v___x_4835_; lean_object* v___x_4837_; 
v___x_4833_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_info_4800_);
v___x_4834_ = lean_unsigned_to_nat(1u);
v___x_4835_ = lean_nat_add(v_idx_4807_, v___x_4834_);
lean_inc_ref(v_info_4800_);
if (v_isShared_4828_ == 0)
{
lean_ctor_set(v___x_4827_, 0, v_info_4800_);
v___x_4837_ = v___x_4827_;
goto v_reusejp_4836_;
}
else
{
lean_object* v_reuseFailAlloc_4842_; 
v_reuseFailAlloc_4842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4842_, 0, v_info_4800_);
v___x_4837_ = v_reuseFailAlloc_4842_;
goto v_reusejp_4836_;
}
v_reusejp_4836_:
{
lean_object* v___x_4839_; 
if (v_isShared_4832_ == 0)
{
lean_ctor_set(v___x_4831_, 1, v___x_4837_);
lean_ctor_set(v___x_4831_, 0, v___x_4835_);
v___x_4839_ = v___x_4831_;
goto v_reusejp_4838_;
}
else
{
lean_object* v_reuseFailAlloc_4841_; 
v_reuseFailAlloc_4841_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_4841_, 0, v___x_4835_);
lean_ctor_set(v_reuseFailAlloc_4841_, 1, v___x_4837_);
lean_ctor_set_uint8(v_reuseFailAlloc_4841_, sizeof(void*)*2 + 2, v_persistent_4829_);
v___x_4839_ = v_reuseFailAlloc_4841_;
goto v_reusejp_4838_;
}
v_reusejp_4838_:
{
lean_object* v___x_4840_; 
lean_ctor_set_uint8(v___x_4839_, sizeof(void*)*2, v___x_4833_);
lean_ctor_set_uint8(v___x_4839_, sizeof(void*)*2 + 1, v___x_4833_);
lean_inc(v_varMap_4805_);
lean_inc(v_discr_4776_);
v___x_4840_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_4776_, v___x_4839_, v_varMap_4805_);
v___y_4809_ = v___x_4840_;
goto v___jp_4808_;
}
}
}
}
}
v___jp_4808_:
{
lean_object* v___x_4810_; lean_object* v___x_4811_; lean_object* v___x_4812_; lean_object* v___x_4813_; 
v___x_4810_ = lean_unsigned_to_nat(1u);
v___x_4811_ = lean_nat_add(v_idx_4807_, v___x_4810_);
lean_inc(v_jpLiveVarMap_4806_);
lean_inc(v_derivedValMap_4804_);
lean_inc(v_unconditionalBorrows_4803_);
lean_inc_ref(v_resetTargets_4802_);
v___x_4812_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4812_, 0, v_resetTargets_4802_);
lean_ctor_set(v___x_4812_, 1, v_unconditionalBorrows_4803_);
lean_ctor_set(v___x_4812_, 2, v_derivedValMap_4804_);
lean_ctor_set(v___x_4812_, 3, v___y_4809_);
lean_ctor_set(v___x_4812_, 4, v_jpLiveVarMap_4806_);
lean_ctor_set(v___x_4812_, 5, v___x_4811_);
lean_inc_ref(v_code_4801_);
v___x_4813_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(v_snd_4791_, v_code_4801_, v___x_4812_, v___y_4781_, v___y_4782_, v___y_4783_, v___y_4784_, v___y_4785_);
lean_dec_ref_known(v___x_4812_, 6);
lean_dec(v_snd_4791_);
if (lean_obj_tag(v___x_4813_) == 0)
{
lean_object* v_a_4814_; lean_object* v___x_4815_; 
v_a_4814_ = lean_ctor_get(v___x_4813_, 0);
lean_inc(v_a_4814_);
lean_dec_ref_known(v___x_4813_, 1);
v___x_4815_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_fst_4790_, v_a_4814_);
v_a_4795_ = v___x_4815_;
goto v___jp_4794_;
}
else
{
lean_object* v_a_4816_; lean_object* v___x_4818_; uint8_t v_isShared_4819_; uint8_t v_isSharedCheck_4823_; 
lean_dec_ref_known(v_fst_4790_, 2);
lean_dec_ref(v_bs_x27_4793_);
lean_dec(v_discr_4776_);
v_a_4816_ = lean_ctor_get(v___x_4813_, 0);
v_isSharedCheck_4823_ = !lean_is_exclusive(v___x_4813_);
if (v_isSharedCheck_4823_ == 0)
{
v___x_4818_ = v___x_4813_;
v_isShared_4819_ = v_isSharedCheck_4823_;
goto v_resetjp_4817_;
}
else
{
lean_inc(v_a_4816_);
lean_dec(v___x_4813_);
v___x_4818_ = lean_box(0);
v_isShared_4819_ = v_isSharedCheck_4823_;
goto v_resetjp_4817_;
}
v_resetjp_4817_:
{
lean_object* v___x_4821_; 
if (v_isShared_4819_ == 0)
{
v___x_4821_ = v___x_4818_;
goto v_reusejp_4820_;
}
else
{
lean_object* v_reuseFailAlloc_4822_; 
v_reuseFailAlloc_4822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4822_, 0, v_a_4816_);
v___x_4821_ = v_reuseFailAlloc_4822_;
goto v_reusejp_4820_;
}
v_reusejp_4820_:
{
return v___x_4821_;
}
}
}
}
}
else
{
lean_object* v_code_4847_; lean_object* v___x_4848_; 
v_code_4847_ = lean_ctor_get(v_fst_4790_, 0);
lean_inc_ref(v_code_4847_);
v___x_4848_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(v_snd_4791_, v_code_4847_, v___y_4780_, v___y_4781_, v___y_4782_, v___y_4783_, v___y_4784_, v___y_4785_);
lean_dec(v_snd_4791_);
if (lean_obj_tag(v___x_4848_) == 0)
{
lean_object* v_a_4849_; lean_object* v___x_4850_; 
v_a_4849_ = lean_ctor_get(v___x_4848_, 0);
lean_inc(v_a_4849_);
lean_dec_ref_known(v___x_4848_, 1);
v___x_4850_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_fst_4790_, v_a_4849_);
v_a_4795_ = v___x_4850_;
goto v___jp_4794_;
}
else
{
lean_object* v_a_4851_; lean_object* v___x_4853_; uint8_t v_isShared_4854_; uint8_t v_isSharedCheck_4858_; 
lean_dec_ref_known(v_fst_4790_, 1);
lean_dec_ref(v_bs_x27_4793_);
lean_dec(v_discr_4776_);
v_a_4851_ = lean_ctor_get(v___x_4848_, 0);
v_isSharedCheck_4858_ = !lean_is_exclusive(v___x_4848_);
if (v_isSharedCheck_4858_ == 0)
{
v___x_4853_ = v___x_4848_;
v_isShared_4854_ = v_isSharedCheck_4858_;
goto v_resetjp_4852_;
}
else
{
lean_inc(v_a_4851_);
lean_dec(v___x_4848_);
v___x_4853_ = lean_box(0);
v_isShared_4854_ = v_isSharedCheck_4858_;
goto v_resetjp_4852_;
}
v_resetjp_4852_:
{
lean_object* v___x_4856_; 
if (v_isShared_4854_ == 0)
{
v___x_4856_ = v___x_4853_;
goto v_reusejp_4855_;
}
else
{
lean_object* v_reuseFailAlloc_4857_; 
v_reuseFailAlloc_4857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4857_, 0, v_a_4851_);
v___x_4856_ = v_reuseFailAlloc_4857_;
goto v_reusejp_4855_;
}
v_reusejp_4855_:
{
return v___x_4856_;
}
}
}
}
v___jp_4794_:
{
size_t v___x_4796_; size_t v___x_4797_; lean_object* v___x_4798_; 
v___x_4796_ = ((size_t)1ULL);
v___x_4797_ = lean_usize_add(v_i_4778_, v___x_4796_);
v___x_4798_ = lean_array_uset(v_bs_x27_4793_, v_i_4778_, v_a_4795_);
v_i_4778_ = v___x_4797_;
v_bs_4779_ = v___x_4798_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7___boxed(lean_object* v_discr_4859_, lean_object* v_sz_4860_, lean_object* v_i_4861_, lean_object* v_bs_4862_, lean_object* v___y_4863_, lean_object* v___y_4864_, lean_object* v___y_4865_, lean_object* v___y_4866_, lean_object* v___y_4867_, lean_object* v___y_4868_, lean_object* v___y_4869_){
_start:
{
size_t v_sz_boxed_4870_; size_t v_i_boxed_4871_; lean_object* v_res_4872_; 
v_sz_boxed_4870_ = lean_unbox_usize(v_sz_4860_);
lean_dec(v_sz_4860_);
v_i_boxed_4871_ = lean_unbox_usize(v_i_4861_);
lean_dec(v_i_4861_);
v_res_4872_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(v_discr_4859_, v_sz_boxed_4870_, v_i_boxed_4871_, v_bs_4862_, v___y_4863_, v___y_4864_, v___y_4865_, v___y_4866_, v___y_4867_, v___y_4868_);
lean_dec(v___y_4868_);
lean_dec_ref(v___y_4867_);
lean_dec(v___y_4866_);
lean_dec_ref(v___y_4865_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4863_);
return v_res_4872_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1(void){
_start:
{
lean_object* v___x_4874_; lean_object* v___x_4875_; lean_object* v___x_4876_; lean_object* v___x_4877_; lean_object* v___x_4878_; lean_object* v___x_4879_; 
v___x_4874_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_4875_ = lean_unsigned_to_nat(59u);
v___x_4876_ = lean_unsigned_to_nat(655u);
v___x_4877_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__0));
v___x_4878_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_4879_ = l_mkPanicMessageWithDecl(v___x_4878_, v___x_4877_, v___x_4876_, v___x_4875_, v___x_4874_);
return v___x_4879_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(lean_object* v_code_4880_, lean_object* v_a_4881_, lean_object* v_a_4882_, lean_object* v_a_4883_, lean_object* v_a_4884_, lean_object* v_a_4885_, lean_object* v_a_4886_){
_start:
{
switch(lean_obj_tag(v_code_4880_))
{
case 0:
{
lean_object* v_decl_4888_; lean_object* v_k_4889_; lean_object* v_fvarId_4890_; lean_object* v_type_4891_; lean_object* v_value_4892_; lean_object* v___y_4894_; 
v_decl_4888_ = lean_ctor_get(v_code_4880_, 0);
lean_inc_ref(v_decl_4888_);
v_k_4889_ = lean_ctor_get(v_code_4880_, 1);
v_fvarId_4890_ = lean_ctor_get(v_decl_4888_, 0);
v_type_4891_ = lean_ctor_get(v_decl_4888_, 2);
v_value_4892_ = lean_ctor_get(v_decl_4888_, 3);
if (lean_obj_tag(v_value_4892_) == 5)
{
lean_object* v_i_4913_; lean_object* v___x_4914_; 
v_i_4913_ = lean_ctor_get(v_value_4892_, 0);
lean_inc_ref(v_i_4913_);
v___x_4914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4914_, 0, v_i_4913_);
v___y_4894_ = v___x_4914_;
goto v___jp_4893_;
}
else
{
lean_object* v___x_4915_; 
v___x_4915_ = lean_box(0);
v___y_4894_ = v___x_4915_;
goto v___jp_4893_;
}
v___jp_4893_:
{
lean_object* v_resetTargets_4895_; lean_object* v_unconditionalBorrows_4896_; lean_object* v_derivedValMap_4897_; lean_object* v_varMap_4898_; lean_object* v_jpLiveVarMap_4899_; lean_object* v_idx_4900_; uint8_t v___x_4901_; uint8_t v___x_4902_; uint8_t v___x_4903_; lean_object* v_varInfo_4904_; lean_object* v___x_4905_; lean_object* v___x_4906_; lean_object* v___x_4907_; lean_object* v_ctx_4908_; lean_object* v___x_4909_; lean_object* v___x_4910_; 
v_resetTargets_4895_ = lean_ctor_get(v_a_4881_, 0);
v_unconditionalBorrows_4896_ = lean_ctor_get(v_a_4881_, 1);
v_derivedValMap_4897_ = lean_ctor_get(v_a_4881_, 2);
v_varMap_4898_ = lean_ctor_get(v_a_4881_, 3);
v_jpLiveVarMap_4899_ = lean_ctor_get(v_a_4881_, 4);
v_idx_4900_ = lean_ctor_get(v_a_4881_, 5);
v___x_4901_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_4891_);
v___x_4902_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_4891_);
v___x_4903_ = l_Lean_Compiler_LCNF_LetValue_isPersistent(v_value_4892_);
lean_inc(v_idx_4900_);
v_varInfo_4904_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_varInfo_4904_, 0, v_idx_4900_);
lean_ctor_set(v_varInfo_4904_, 1, v___y_4894_);
lean_ctor_set_uint8(v_varInfo_4904_, sizeof(void*)*2, v___x_4901_);
lean_ctor_set_uint8(v_varInfo_4904_, sizeof(void*)*2 + 1, v___x_4902_);
lean_ctor_set_uint8(v_varInfo_4904_, sizeof(void*)*2 + 2, v___x_4903_);
lean_inc(v_varMap_4898_);
lean_inc(v_fvarId_4890_);
v___x_4905_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_4890_, v_varInfo_4904_, v_varMap_4898_);
v___x_4906_ = lean_unsigned_to_nat(1u);
v___x_4907_ = lean_nat_add(v_idx_4900_, v___x_4906_);
lean_inc(v_jpLiveVarMap_4899_);
lean_inc(v_derivedValMap_4897_);
lean_inc(v_unconditionalBorrows_4896_);
lean_inc_ref(v_resetTargets_4895_);
v_ctx_4908_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_ctx_4908_, 0, v_resetTargets_4895_);
lean_ctor_set(v_ctx_4908_, 1, v_unconditionalBorrows_4896_);
lean_ctor_set(v_ctx_4908_, 2, v_derivedValMap_4897_);
lean_ctor_set(v_ctx_4908_, 3, v___x_4905_);
lean_ctor_set(v_ctx_4908_, 4, v_jpLiveVarMap_4899_);
lean_ctor_set(v_ctx_4908_, 5, v___x_4907_);
lean_inc_ref(v_decl_4888_);
v___x_4909_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(v_ctx_4908_, v_decl_4888_);
lean_inc_ref(v_k_4889_);
v___x_4910_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_4889_, v___x_4909_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_);
if (lean_obj_tag(v___x_4910_) == 0)
{
lean_object* v_a_4911_; lean_object* v___x_4912_; 
v_a_4911_ = lean_ctor_get(v___x_4910_, 0);
lean_inc(v_a_4911_);
lean_dec_ref_known(v___x_4910_, 1);
v___x_4912_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(v_code_4880_, v_decl_4888_, v_a_4911_, v___x_4909_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_);
lean_dec_ref(v___x_4909_);
return v___x_4912_;
}
else
{
lean_dec_ref(v___x_4909_);
lean_dec_ref_known(v_code_4880_, 2);
lean_dec_ref(v_decl_4888_);
return v___x_4910_;
}
}
}
case 2:
{
lean_object* v_decl_4916_; lean_object* v_k_4917_; lean_object* v_fst_4919_; lean_object* v_snd_4920_; lean_object* v_params_4969_; lean_object* v_type_4970_; lean_object* v_value_4971_; uint8_t v___x_4972_; lean_object* v___x_4973_; lean_object* v___x_4974_; uint8_t v___x_4975_; 
v_decl_4916_ = lean_ctor_get(v_code_4880_, 0);
v_k_4917_ = lean_ctor_get(v_code_4880_, 1);
v_params_4969_ = lean_ctor_get(v_decl_4916_, 2);
v_type_4970_ = lean_ctor_get(v_decl_4916_, 3);
v_value_4971_ = lean_ctor_get(v_decl_4916_, 4);
v___x_4972_ = 1;
v___x_4973_ = lean_unsigned_to_nat(0u);
v___x_4974_ = lean_array_get_size(v_params_4969_);
v___x_4975_ = lean_nat_dec_lt(v___x_4973_, v___x_4974_);
if (v___x_4975_ == 0)
{
lean_object* v___x_4976_; lean_object* v___x_4977_; lean_object* v___x_4978_; lean_object* v___x_4979_; lean_object* v___x_4980_; 
v___x_4976_ = lean_st_ref_get(v_a_4882_);
v___x_4977_ = lean_st_ref_take(v_a_4882_);
lean_dec(v___x_4977_);
v___x_4978_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_4979_ = lean_st_ref_put(v_a_4882_, v___x_4978_);
lean_inc_ref(v_value_4971_);
v___x_4980_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_value_4971_, v_a_4881_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_);
if (lean_obj_tag(v___x_4980_) == 0)
{
lean_object* v_a_4981_; lean_object* v___x_4982_; 
v_a_4981_ = lean_ctor_get(v___x_4980_, 0);
lean_inc(v_a_4981_);
lean_dec_ref_known(v___x_4980_, 1);
v___x_4982_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_4969_, v_a_4981_, v_a_4881_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_);
if (lean_obj_tag(v___x_4982_) == 0)
{
lean_object* v_a_4983_; lean_object* v___x_4984_; 
v_a_4983_ = lean_ctor_get(v___x_4982_, 0);
lean_inc(v_a_4983_);
lean_dec_ref_known(v___x_4982_, 1);
lean_inc_ref(v_params_4969_);
lean_inc_ref(v_type_4970_);
lean_inc_ref(v_decl_4916_);
v___x_4984_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_4972_, v_decl_4916_, v_type_4970_, v_params_4969_, v_a_4983_, v_a_4884_);
if (lean_obj_tag(v___x_4984_) == 0)
{
lean_object* v_a_4985_; lean_object* v___x_4986_; lean_object* v___x_4987_; lean_object* v___x_4988_; 
v_a_4985_ = lean_ctor_get(v___x_4984_, 0);
lean_inc(v_a_4985_);
lean_dec_ref_known(v___x_4984_, 1);
v___x_4986_ = lean_st_ref_get(v_a_4882_);
v___x_4987_ = lean_st_ref_take(v_a_4882_);
lean_dec(v___x_4987_);
v___x_4988_ = lean_st_ref_put(v_a_4882_, v___x_4976_);
v_fst_4919_ = v_a_4985_;
v_snd_4920_ = v___x_4986_;
goto v___jp_4918_;
}
else
{
lean_object* v_a_4989_; lean_object* v___x_4991_; uint8_t v_isShared_4992_; uint8_t v_isSharedCheck_4996_; 
lean_dec(v___x_4976_);
lean_dec_ref_known(v_code_4880_, 2);
v_a_4989_ = lean_ctor_get(v___x_4984_, 0);
v_isSharedCheck_4996_ = !lean_is_exclusive(v___x_4984_);
if (v_isSharedCheck_4996_ == 0)
{
v___x_4991_ = v___x_4984_;
v_isShared_4992_ = v_isSharedCheck_4996_;
goto v_resetjp_4990_;
}
else
{
lean_inc(v_a_4989_);
lean_dec(v___x_4984_);
v___x_4991_ = lean_box(0);
v_isShared_4992_ = v_isSharedCheck_4996_;
goto v_resetjp_4990_;
}
v_resetjp_4990_:
{
lean_object* v___x_4994_; 
if (v_isShared_4992_ == 0)
{
v___x_4994_ = v___x_4991_;
goto v_reusejp_4993_;
}
else
{
lean_object* v_reuseFailAlloc_4995_; 
v_reuseFailAlloc_4995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4995_, 0, v_a_4989_);
v___x_4994_ = v_reuseFailAlloc_4995_;
goto v_reusejp_4993_;
}
v_reusejp_4993_:
{
return v___x_4994_;
}
}
}
}
else
{
lean_dec(v___x_4976_);
lean_dec_ref_known(v_code_4880_, 2);
return v___x_4982_;
}
}
else
{
lean_dec(v___x_4976_);
lean_dec_ref_known(v_code_4880_, 2);
return v___x_4980_;
}
}
else
{
size_t v___x_4997_; size_t v___x_4998_; lean_object* v___x_4999_; lean_object* v___x_5000_; lean_object* v___x_5001_; lean_object* v___x_5002_; lean_object* v___x_5003_; lean_object* v___x_5004_; 
v___x_4997_ = ((size_t)0ULL);
v___x_4998_ = lean_usize_of_nat(v___x_4974_);
lean_inc_ref(v_a_4881_);
v___x_4999_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_params_4969_, v___x_4997_, v___x_4998_, v_a_4881_);
v___x_5000_ = lean_st_ref_get(v_a_4882_);
v___x_5001_ = lean_st_ref_take(v_a_4882_);
lean_dec(v___x_5001_);
v___x_5002_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5003_ = lean_st_ref_put(v_a_4882_, v___x_5002_);
lean_inc_ref(v_value_4971_);
v___x_5004_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_value_4971_, v___x_4999_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_);
if (lean_obj_tag(v___x_5004_) == 0)
{
lean_object* v_a_5005_; lean_object* v___x_5006_; 
v_a_5005_ = lean_ctor_get(v___x_5004_, 0);
lean_inc(v_a_5005_);
lean_dec_ref_known(v___x_5004_, 1);
v___x_5006_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_4969_, v_a_5005_, v___x_4999_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_);
lean_dec_ref(v___x_4999_);
if (lean_obj_tag(v___x_5006_) == 0)
{
lean_object* v_a_5007_; lean_object* v___x_5008_; 
v_a_5007_ = lean_ctor_get(v___x_5006_, 0);
lean_inc(v_a_5007_);
lean_dec_ref_known(v___x_5006_, 1);
lean_inc_ref(v_params_4969_);
lean_inc_ref(v_type_4970_);
lean_inc_ref(v_decl_4916_);
v___x_5008_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_4972_, v_decl_4916_, v_type_4970_, v_params_4969_, v_a_5007_, v_a_4884_);
if (lean_obj_tag(v___x_5008_) == 0)
{
lean_object* v_a_5009_; lean_object* v___x_5010_; lean_object* v___x_5011_; lean_object* v___x_5012_; 
v_a_5009_ = lean_ctor_get(v___x_5008_, 0);
lean_inc(v_a_5009_);
lean_dec_ref_known(v___x_5008_, 1);
v___x_5010_ = lean_st_ref_get(v_a_4882_);
v___x_5011_ = lean_st_ref_take(v_a_4882_);
lean_dec(v___x_5011_);
v___x_5012_ = lean_st_ref_put(v_a_4882_, v___x_5000_);
v_fst_4919_ = v_a_5009_;
v_snd_4920_ = v___x_5010_;
goto v___jp_4918_;
}
else
{
lean_object* v_a_5013_; lean_object* v___x_5015_; uint8_t v_isShared_5016_; uint8_t v_isSharedCheck_5020_; 
lean_dec(v___x_5000_);
lean_dec_ref_known(v_code_4880_, 2);
v_a_5013_ = lean_ctor_get(v___x_5008_, 0);
v_isSharedCheck_5020_ = !lean_is_exclusive(v___x_5008_);
if (v_isSharedCheck_5020_ == 0)
{
v___x_5015_ = v___x_5008_;
v_isShared_5016_ = v_isSharedCheck_5020_;
goto v_resetjp_5014_;
}
else
{
lean_inc(v_a_5013_);
lean_dec(v___x_5008_);
v___x_5015_ = lean_box(0);
v_isShared_5016_ = v_isSharedCheck_5020_;
goto v_resetjp_5014_;
}
v_resetjp_5014_:
{
lean_object* v___x_5018_; 
if (v_isShared_5016_ == 0)
{
v___x_5018_ = v___x_5015_;
goto v_reusejp_5017_;
}
else
{
lean_object* v_reuseFailAlloc_5019_; 
v_reuseFailAlloc_5019_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5019_, 0, v_a_5013_);
v___x_5018_ = v_reuseFailAlloc_5019_;
goto v_reusejp_5017_;
}
v_reusejp_5017_:
{
return v___x_5018_;
}
}
}
}
else
{
lean_dec(v___x_5000_);
lean_dec_ref_known(v_code_4880_, 2);
return v___x_5006_;
}
}
else
{
lean_dec(v___x_5000_);
lean_dec_ref(v___x_4999_);
lean_dec_ref_known(v_code_4880_, 2);
return v___x_5004_;
}
}
v___jp_4918_:
{
lean_object* v_fvarId_4921_; lean_object* v_resetTargets_4922_; lean_object* v_unconditionalBorrows_4923_; lean_object* v_derivedValMap_4924_; lean_object* v_varMap_4925_; lean_object* v_jpLiveVarMap_4926_; lean_object* v_idx_4927_; lean_object* v___x_4928_; lean_object* v___x_4929_; lean_object* v___x_4930_; 
v_fvarId_4921_ = lean_ctor_get(v_fst_4919_, 0);
v_resetTargets_4922_ = lean_ctor_get(v_a_4881_, 0);
v_unconditionalBorrows_4923_ = lean_ctor_get(v_a_4881_, 1);
v_derivedValMap_4924_ = lean_ctor_get(v_a_4881_, 2);
v_varMap_4925_ = lean_ctor_get(v_a_4881_, 3);
v_jpLiveVarMap_4926_ = lean_ctor_get(v_a_4881_, 4);
v_idx_4927_ = lean_ctor_get(v_a_4881_, 5);
lean_inc(v_jpLiveVarMap_4926_);
lean_inc(v_fvarId_4921_);
v___x_4928_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_4921_, v_snd_4920_, v_jpLiveVarMap_4926_);
lean_inc(v_idx_4927_);
lean_inc(v_varMap_4925_);
lean_inc(v_derivedValMap_4924_);
lean_inc(v_unconditionalBorrows_4923_);
lean_inc_ref(v_resetTargets_4922_);
v___x_4929_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4929_, 0, v_resetTargets_4922_);
lean_ctor_set(v___x_4929_, 1, v_unconditionalBorrows_4923_);
lean_ctor_set(v___x_4929_, 2, v_derivedValMap_4924_);
lean_ctor_set(v___x_4929_, 3, v_varMap_4925_);
lean_ctor_set(v___x_4929_, 4, v___x_4928_);
lean_ctor_set(v___x_4929_, 5, v_idx_4927_);
lean_inc_ref(v_k_4917_);
v___x_4930_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_4917_, v___x_4929_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_);
lean_dec_ref_known(v___x_4929_, 6);
if (lean_obj_tag(v___x_4930_) == 0)
{
lean_object* v_a_4931_; lean_object* v___x_4933_; uint8_t v_isShared_4934_; uint8_t v_isSharedCheck_4968_; 
v_a_4931_ = lean_ctor_get(v___x_4930_, 0);
v_isSharedCheck_4968_ = !lean_is_exclusive(v___x_4930_);
if (v_isSharedCheck_4968_ == 0)
{
v___x_4933_ = v___x_4930_;
v_isShared_4934_ = v_isSharedCheck_4968_;
goto v_resetjp_4932_;
}
else
{
lean_inc(v_a_4931_);
lean_dec(v___x_4930_);
v___x_4933_ = lean_box(0);
v_isShared_4934_ = v_isSharedCheck_4968_;
goto v_resetjp_4932_;
}
v_resetjp_4932_:
{
size_t v___x_4935_; size_t v___x_4936_; uint8_t v___x_4937_; 
v___x_4935_ = lean_ptr_addr(v_k_4917_);
v___x_4936_ = lean_ptr_addr(v_a_4931_);
v___x_4937_ = lean_usize_dec_eq(v___x_4935_, v___x_4936_);
if (v___x_4937_ == 0)
{
lean_object* v___x_4939_; uint8_t v_isShared_4940_; uint8_t v_isSharedCheck_4947_; 
v_isSharedCheck_4947_ = !lean_is_exclusive(v_code_4880_);
if (v_isSharedCheck_4947_ == 0)
{
lean_object* v_unused_4948_; lean_object* v_unused_4949_; 
v_unused_4948_ = lean_ctor_get(v_code_4880_, 1);
lean_dec(v_unused_4948_);
v_unused_4949_ = lean_ctor_get(v_code_4880_, 0);
lean_dec(v_unused_4949_);
v___x_4939_ = v_code_4880_;
v_isShared_4940_ = v_isSharedCheck_4947_;
goto v_resetjp_4938_;
}
else
{
lean_dec(v_code_4880_);
v___x_4939_ = lean_box(0);
v_isShared_4940_ = v_isSharedCheck_4947_;
goto v_resetjp_4938_;
}
v_resetjp_4938_:
{
lean_object* v___x_4942_; 
if (v_isShared_4940_ == 0)
{
lean_ctor_set(v___x_4939_, 1, v_a_4931_);
lean_ctor_set(v___x_4939_, 0, v_fst_4919_);
v___x_4942_ = v___x_4939_;
goto v_reusejp_4941_;
}
else
{
lean_object* v_reuseFailAlloc_4946_; 
v_reuseFailAlloc_4946_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4946_, 0, v_fst_4919_);
lean_ctor_set(v_reuseFailAlloc_4946_, 1, v_a_4931_);
v___x_4942_ = v_reuseFailAlloc_4946_;
goto v_reusejp_4941_;
}
v_reusejp_4941_:
{
lean_object* v___x_4944_; 
if (v_isShared_4934_ == 0)
{
lean_ctor_set(v___x_4933_, 0, v___x_4942_);
v___x_4944_ = v___x_4933_;
goto v_reusejp_4943_;
}
else
{
lean_object* v_reuseFailAlloc_4945_; 
v_reuseFailAlloc_4945_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4945_, 0, v___x_4942_);
v___x_4944_ = v_reuseFailAlloc_4945_;
goto v_reusejp_4943_;
}
v_reusejp_4943_:
{
return v___x_4944_;
}
}
}
}
else
{
size_t v___x_4950_; size_t v___x_4951_; uint8_t v___x_4952_; 
v___x_4950_ = lean_ptr_addr(v_decl_4916_);
v___x_4951_ = lean_ptr_addr(v_fst_4919_);
v___x_4952_ = lean_usize_dec_eq(v___x_4950_, v___x_4951_);
if (v___x_4952_ == 0)
{
lean_object* v___x_4954_; uint8_t v_isShared_4955_; uint8_t v_isSharedCheck_4962_; 
v_isSharedCheck_4962_ = !lean_is_exclusive(v_code_4880_);
if (v_isSharedCheck_4962_ == 0)
{
lean_object* v_unused_4963_; lean_object* v_unused_4964_; 
v_unused_4963_ = lean_ctor_get(v_code_4880_, 1);
lean_dec(v_unused_4963_);
v_unused_4964_ = lean_ctor_get(v_code_4880_, 0);
lean_dec(v_unused_4964_);
v___x_4954_ = v_code_4880_;
v_isShared_4955_ = v_isSharedCheck_4962_;
goto v_resetjp_4953_;
}
else
{
lean_dec(v_code_4880_);
v___x_4954_ = lean_box(0);
v_isShared_4955_ = v_isSharedCheck_4962_;
goto v_resetjp_4953_;
}
v_resetjp_4953_:
{
lean_object* v___x_4957_; 
if (v_isShared_4955_ == 0)
{
lean_ctor_set(v___x_4954_, 1, v_a_4931_);
lean_ctor_set(v___x_4954_, 0, v_fst_4919_);
v___x_4957_ = v___x_4954_;
goto v_reusejp_4956_;
}
else
{
lean_object* v_reuseFailAlloc_4961_; 
v_reuseFailAlloc_4961_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4961_, 0, v_fst_4919_);
lean_ctor_set(v_reuseFailAlloc_4961_, 1, v_a_4931_);
v___x_4957_ = v_reuseFailAlloc_4961_;
goto v_reusejp_4956_;
}
v_reusejp_4956_:
{
lean_object* v___x_4959_; 
if (v_isShared_4934_ == 0)
{
lean_ctor_set(v___x_4933_, 0, v___x_4957_);
v___x_4959_ = v___x_4933_;
goto v_reusejp_4958_;
}
else
{
lean_object* v_reuseFailAlloc_4960_; 
v_reuseFailAlloc_4960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4960_, 0, v___x_4957_);
v___x_4959_ = v_reuseFailAlloc_4960_;
goto v_reusejp_4958_;
}
v_reusejp_4958_:
{
return v___x_4959_;
}
}
}
}
else
{
lean_object* v___x_4966_; 
lean_dec(v_a_4931_);
lean_dec_ref(v_fst_4919_);
if (v_isShared_4934_ == 0)
{
lean_ctor_set(v___x_4933_, 0, v_code_4880_);
v___x_4966_ = v___x_4933_;
goto v_reusejp_4965_;
}
else
{
lean_object* v_reuseFailAlloc_4967_; 
v_reuseFailAlloc_4967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4967_, 0, v_code_4880_);
v___x_4966_ = v_reuseFailAlloc_4967_;
goto v_reusejp_4965_;
}
v_reusejp_4965_:
{
return v___x_4966_;
}
}
}
}
}
else
{
lean_dec_ref(v_fst_4919_);
lean_dec_ref_known(v_code_4880_, 2);
return v___x_4930_;
}
}
}
case 3:
{
lean_object* v_fvarId_5021_; lean_object* v_args_5022_; lean_object* v_jpLiveVarMap_5023_; lean_object* v___x_5024_; lean_object* v___x_5025_; 
v_fvarId_5021_ = lean_ctor_get(v_code_4880_, 0);
v_args_5022_ = lean_ctor_get(v_code_4880_, 1);
lean_inc_ref(v_args_5022_);
v_jpLiveVarMap_5023_ = lean_ctor_get(v_a_4881_, 4);
v___x_5024_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(v_jpLiveVarMap_5023_, v_fvarId_5021_);
v___x_5025_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_5024_, v_a_4881_);
if (lean_obj_tag(v___x_5025_) == 0)
{
lean_object* v_a_5026_; lean_object* v___x_5027_; lean_object* v___x_5028_; uint8_t v___x_5029_; lean_object* v___x_5030_; 
v_a_5026_ = lean_ctor_get(v___x_5025_, 0);
lean_inc(v_a_5026_);
lean_dec_ref_known(v___x_5025_, 1);
v___x_5027_ = lean_st_ref_take(v_a_4882_);
lean_dec(v___x_5027_);
v___x_5028_ = lean_st_ref_put(v_a_4882_, v_a_5026_);
v___x_5029_ = 1;
v___x_5030_ = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_5029_, v_fvarId_5021_, v_a_4884_);
if (lean_obj_tag(v___x_5030_) == 0)
{
lean_object* v_a_5031_; lean_object* v___y_5033_; 
v_a_5031_ = lean_ctor_get(v___x_5030_, 0);
lean_inc(v_a_5031_);
lean_dec_ref_known(v___x_5030_, 1);
if (lean_obj_tag(v_a_5031_) == 0)
{
lean_object* v___x_5054_; lean_object* v___x_5055_; 
v___x_5054_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11);
v___x_5055_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5(v___x_5054_);
v___y_5033_ = v___x_5055_;
goto v___jp_5032_;
}
else
{
lean_object* v_val_5056_; 
v_val_5056_ = lean_ctor_get(v_a_5031_, 0);
lean_inc(v_val_5056_);
lean_dec_ref_known(v_a_5031_, 1);
v___y_5033_ = v_val_5056_;
goto v___jp_5032_;
}
v___jp_5032_:
{
lean_object* v_params_5034_; lean_object* v___x_5035_; 
v_params_5034_ = lean_ctor_get(v___y_5033_, 2);
lean_inc_ref(v_params_5034_);
lean_dec_ref(v___y_5033_);
v___x_5035_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_5022_, v_params_5034_, v_code_4880_, v_a_4881_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_);
if (lean_obj_tag(v___x_5035_) == 0)
{
lean_object* v_a_5036_; lean_object* v___x_5037_; 
v_a_5036_ = lean_ctor_get(v___x_5035_, 0);
lean_inc(v_a_5036_);
lean_dec_ref_known(v___x_5035_, 1);
v___x_5037_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_5022_, v_a_4881_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_);
lean_dec_ref(v_args_5022_);
if (lean_obj_tag(v___x_5037_) == 0)
{
lean_object* v___x_5039_; uint8_t v_isShared_5040_; uint8_t v_isSharedCheck_5044_; 
v_isSharedCheck_5044_ = !lean_is_exclusive(v___x_5037_);
if (v_isSharedCheck_5044_ == 0)
{
lean_object* v_unused_5045_; 
v_unused_5045_ = lean_ctor_get(v___x_5037_, 0);
lean_dec(v_unused_5045_);
v___x_5039_ = v___x_5037_;
v_isShared_5040_ = v_isSharedCheck_5044_;
goto v_resetjp_5038_;
}
else
{
lean_dec(v___x_5037_);
v___x_5039_ = lean_box(0);
v_isShared_5040_ = v_isSharedCheck_5044_;
goto v_resetjp_5038_;
}
v_resetjp_5038_:
{
lean_object* v___x_5042_; 
if (v_isShared_5040_ == 0)
{
lean_ctor_set(v___x_5039_, 0, v_a_5036_);
v___x_5042_ = v___x_5039_;
goto v_reusejp_5041_;
}
else
{
lean_object* v_reuseFailAlloc_5043_; 
v_reuseFailAlloc_5043_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5043_, 0, v_a_5036_);
v___x_5042_ = v_reuseFailAlloc_5043_;
goto v_reusejp_5041_;
}
v_reusejp_5041_:
{
return v___x_5042_;
}
}
}
else
{
lean_object* v_a_5046_; lean_object* v___x_5048_; uint8_t v_isShared_5049_; uint8_t v_isSharedCheck_5053_; 
lean_dec(v_a_5036_);
v_a_5046_ = lean_ctor_get(v___x_5037_, 0);
v_isSharedCheck_5053_ = !lean_is_exclusive(v___x_5037_);
if (v_isSharedCheck_5053_ == 0)
{
v___x_5048_ = v___x_5037_;
v_isShared_5049_ = v_isSharedCheck_5053_;
goto v_resetjp_5047_;
}
else
{
lean_inc(v_a_5046_);
lean_dec(v___x_5037_);
v___x_5048_ = lean_box(0);
v_isShared_5049_ = v_isSharedCheck_5053_;
goto v_resetjp_5047_;
}
v_resetjp_5047_:
{
lean_object* v___x_5051_; 
if (v_isShared_5049_ == 0)
{
v___x_5051_ = v___x_5048_;
goto v_reusejp_5050_;
}
else
{
lean_object* v_reuseFailAlloc_5052_; 
v_reuseFailAlloc_5052_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5052_, 0, v_a_5046_);
v___x_5051_ = v_reuseFailAlloc_5052_;
goto v_reusejp_5050_;
}
v_reusejp_5050_:
{
return v___x_5051_;
}
}
}
}
else
{
lean_dec_ref(v_args_5022_);
return v___x_5035_;
}
}
}
else
{
lean_object* v_a_5057_; lean_object* v___x_5059_; uint8_t v_isShared_5060_; uint8_t v_isSharedCheck_5064_; 
lean_dec_ref(v_args_5022_);
lean_dec_ref_known(v_code_4880_, 2);
v_a_5057_ = lean_ctor_get(v___x_5030_, 0);
v_isSharedCheck_5064_ = !lean_is_exclusive(v___x_5030_);
if (v_isSharedCheck_5064_ == 0)
{
v___x_5059_ = v___x_5030_;
v_isShared_5060_ = v_isSharedCheck_5064_;
goto v_resetjp_5058_;
}
else
{
lean_inc(v_a_5057_);
lean_dec(v___x_5030_);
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
else
{
lean_object* v_a_5065_; lean_object* v___x_5067_; uint8_t v_isShared_5068_; uint8_t v_isSharedCheck_5072_; 
lean_dec_ref(v_args_5022_);
lean_dec_ref_known(v_code_4880_, 2);
v_a_5065_ = lean_ctor_get(v___x_5025_, 0);
v_isSharedCheck_5072_ = !lean_is_exclusive(v___x_5025_);
if (v_isSharedCheck_5072_ == 0)
{
v___x_5067_ = v___x_5025_;
v_isShared_5068_ = v_isSharedCheck_5072_;
goto v_resetjp_5066_;
}
else
{
lean_inc(v_a_5065_);
lean_dec(v___x_5025_);
v___x_5067_ = lean_box(0);
v_isShared_5068_ = v_isSharedCheck_5072_;
goto v_resetjp_5066_;
}
v_resetjp_5066_:
{
lean_object* v___x_5070_; 
if (v_isShared_5068_ == 0)
{
v___x_5070_ = v___x_5067_;
goto v_reusejp_5069_;
}
else
{
lean_object* v_reuseFailAlloc_5071_; 
v_reuseFailAlloc_5071_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5071_, 0, v_a_5065_);
v___x_5070_ = v_reuseFailAlloc_5071_;
goto v_reusejp_5069_;
}
v_reusejp_5069_:
{
return v___x_5070_;
}
}
}
}
case 4:
{
lean_object* v_cases_5073_; lean_object* v_typeName_5074_; lean_object* v_resultType_5075_; lean_object* v_discr_5076_; lean_object* v_alts_5077_; size_t v_sz_5078_; size_t v___x_5079_; lean_object* v___x_5080_; 
v_cases_5073_ = lean_ctor_get(v_code_4880_, 0);
v_typeName_5074_ = lean_ctor_get(v_cases_5073_, 0);
v_resultType_5075_ = lean_ctor_get(v_cases_5073_, 1);
v_discr_5076_ = lean_ctor_get(v_cases_5073_, 2);
v_alts_5077_ = lean_ctor_get(v_cases_5073_, 3);
v_sz_5078_ = lean_array_size(v_alts_5077_);
v___x_5079_ = ((size_t)0ULL);
lean_inc_ref(v_alts_5077_);
lean_inc_ref(v_cases_5073_);
v___x_5080_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(v_cases_5073_, v_sz_5078_, v___x_5079_, v_alts_5077_, v_a_4881_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_);
if (lean_obj_tag(v___x_5080_) == 0)
{
lean_object* v_a_5081_; lean_object* v___y_5083_; lean_object* v___x_5128_; lean_object* v___x_5129_; lean_object* v___x_5130_; uint8_t v___x_5131_; 
v_a_5081_ = lean_ctor_get(v___x_5080_, 0);
lean_inc(v_a_5081_);
lean_dec_ref_known(v___x_5080_, 1);
v___x_5128_ = lean_unsigned_to_nat(0u);
v___x_5129_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5130_ = lean_array_get_size(v_a_5081_);
v___x_5131_ = lean_nat_dec_lt(v___x_5128_, v___x_5130_);
if (v___x_5131_ == 0)
{
v___y_5083_ = v___x_5129_;
goto v___jp_5082_;
}
else
{
size_t v___x_5132_; lean_object* v___x_5133_; 
v___x_5132_ = lean_usize_of_nat(v___x_5130_);
v___x_5133_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(v_a_5081_, v___x_5079_, v___x_5132_, v___x_5129_);
v___y_5083_ = v___x_5133_;
goto v___jp_5082_;
}
v___jp_5082_:
{
lean_object* v___x_5084_; lean_object* v___x_5085_; lean_object* v___x_5086_; 
v___x_5084_ = lean_st_ref_take(v_a_4882_);
lean_dec(v___x_5084_);
v___x_5085_ = lean_st_ref_put(v_a_4882_, v___y_5083_);
lean_inc(v_discr_5076_);
v___x_5086_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_discr_5076_, v_a_4881_, v_a_4882_);
if (lean_obj_tag(v___x_5086_) == 0)
{
size_t v_sz_5087_; lean_object* v___x_5088_; 
lean_dec_ref_known(v___x_5086_, 1);
v_sz_5087_ = lean_array_size(v_a_5081_);
lean_inc(v_discr_5076_);
v___x_5088_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(v_discr_5076_, v_sz_5087_, v___x_5079_, v_a_5081_, v_a_4881_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_);
if (lean_obj_tag(v___x_5088_) == 0)
{
lean_object* v_a_5089_; lean_object* v___x_5091_; uint8_t v_isShared_5092_; uint8_t v_isSharedCheck_5111_; 
v_a_5089_ = lean_ctor_get(v___x_5088_, 0);
v_isSharedCheck_5111_ = !lean_is_exclusive(v___x_5088_);
if (v_isSharedCheck_5111_ == 0)
{
v___x_5091_ = v___x_5088_;
v_isShared_5092_ = v_isSharedCheck_5111_;
goto v_resetjp_5090_;
}
else
{
lean_inc(v_a_5089_);
lean_dec(v___x_5088_);
v___x_5091_ = lean_box(0);
v_isShared_5092_ = v_isSharedCheck_5111_;
goto v_resetjp_5090_;
}
v_resetjp_5090_:
{
size_t v___x_5093_; size_t v___x_5094_; uint8_t v___x_5095_; 
v___x_5093_ = lean_ptr_addr(v_alts_5077_);
v___x_5094_ = lean_ptr_addr(v_a_5089_);
v___x_5095_ = lean_usize_dec_eq(v___x_5093_, v___x_5094_);
if (v___x_5095_ == 0)
{
lean_object* v___x_5097_; uint8_t v_isShared_5098_; uint8_t v_isSharedCheck_5106_; 
lean_inc(v_discr_5076_);
lean_inc_ref(v_resultType_5075_);
lean_inc(v_typeName_5074_);
v_isSharedCheck_5106_ = !lean_is_exclusive(v_code_4880_);
if (v_isSharedCheck_5106_ == 0)
{
lean_object* v_unused_5107_; 
v_unused_5107_ = lean_ctor_get(v_code_4880_, 0);
lean_dec(v_unused_5107_);
v___x_5097_ = v_code_4880_;
v_isShared_5098_ = v_isSharedCheck_5106_;
goto v_resetjp_5096_;
}
else
{
lean_dec(v_code_4880_);
v___x_5097_ = lean_box(0);
v_isShared_5098_ = v_isSharedCheck_5106_;
goto v_resetjp_5096_;
}
v_resetjp_5096_:
{
lean_object* v___x_5099_; lean_object* v___x_5101_; 
v___x_5099_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5099_, 0, v_typeName_5074_);
lean_ctor_set(v___x_5099_, 1, v_resultType_5075_);
lean_ctor_set(v___x_5099_, 2, v_discr_5076_);
lean_ctor_set(v___x_5099_, 3, v_a_5089_);
if (v_isShared_5098_ == 0)
{
lean_ctor_set(v___x_5097_, 0, v___x_5099_);
v___x_5101_ = v___x_5097_;
goto v_reusejp_5100_;
}
else
{
lean_object* v_reuseFailAlloc_5105_; 
v_reuseFailAlloc_5105_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5105_, 0, v___x_5099_);
v___x_5101_ = v_reuseFailAlloc_5105_;
goto v_reusejp_5100_;
}
v_reusejp_5100_:
{
lean_object* v___x_5103_; 
if (v_isShared_5092_ == 0)
{
lean_ctor_set(v___x_5091_, 0, v___x_5101_);
v___x_5103_ = v___x_5091_;
goto v_reusejp_5102_;
}
else
{
lean_object* v_reuseFailAlloc_5104_; 
v_reuseFailAlloc_5104_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5104_, 0, v___x_5101_);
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
lean_object* v___x_5109_; 
lean_dec(v_a_5089_);
if (v_isShared_5092_ == 0)
{
lean_ctor_set(v___x_5091_, 0, v_code_4880_);
v___x_5109_ = v___x_5091_;
goto v_reusejp_5108_;
}
else
{
lean_object* v_reuseFailAlloc_5110_; 
v_reuseFailAlloc_5110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5110_, 0, v_code_4880_);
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
lean_dec_ref_known(v_code_4880_, 1);
v_a_5112_ = lean_ctor_get(v___x_5088_, 0);
v_isSharedCheck_5119_ = !lean_is_exclusive(v___x_5088_);
if (v_isSharedCheck_5119_ == 0)
{
v___x_5114_ = v___x_5088_;
v_isShared_5115_ = v_isSharedCheck_5119_;
goto v_resetjp_5113_;
}
else
{
lean_inc(v_a_5112_);
lean_dec(v___x_5088_);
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
else
{
lean_object* v_a_5120_; lean_object* v___x_5122_; uint8_t v_isShared_5123_; uint8_t v_isSharedCheck_5127_; 
lean_dec(v_a_5081_);
lean_dec_ref_known(v_code_4880_, 1);
v_a_5120_ = lean_ctor_get(v___x_5086_, 0);
v_isSharedCheck_5127_ = !lean_is_exclusive(v___x_5086_);
if (v_isSharedCheck_5127_ == 0)
{
v___x_5122_ = v___x_5086_;
v_isShared_5123_ = v_isSharedCheck_5127_;
goto v_resetjp_5121_;
}
else
{
lean_inc(v_a_5120_);
lean_dec(v___x_5086_);
v___x_5122_ = lean_box(0);
v_isShared_5123_ = v_isSharedCheck_5127_;
goto v_resetjp_5121_;
}
v_resetjp_5121_:
{
lean_object* v___x_5125_; 
if (v_isShared_5123_ == 0)
{
v___x_5125_ = v___x_5122_;
goto v_reusejp_5124_;
}
else
{
lean_object* v_reuseFailAlloc_5126_; 
v_reuseFailAlloc_5126_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5126_, 0, v_a_5120_);
v___x_5125_ = v_reuseFailAlloc_5126_;
goto v_reusejp_5124_;
}
v_reusejp_5124_:
{
return v___x_5125_;
}
}
}
}
}
else
{
lean_object* v_a_5134_; lean_object* v___x_5136_; uint8_t v_isShared_5137_; uint8_t v_isSharedCheck_5141_; 
lean_dec_ref_known(v_code_4880_, 1);
v_a_5134_ = lean_ctor_get(v___x_5080_, 0);
v_isSharedCheck_5141_ = !lean_is_exclusive(v___x_5080_);
if (v_isSharedCheck_5141_ == 0)
{
v___x_5136_ = v___x_5080_;
v_isShared_5137_ = v_isSharedCheck_5141_;
goto v_resetjp_5135_;
}
else
{
lean_inc(v_a_5134_);
lean_dec(v___x_5080_);
v___x_5136_ = lean_box(0);
v_isShared_5137_ = v_isSharedCheck_5141_;
goto v_resetjp_5135_;
}
v_resetjp_5135_:
{
lean_object* v___x_5139_; 
if (v_isShared_5137_ == 0)
{
v___x_5139_ = v___x_5136_;
goto v_reusejp_5138_;
}
else
{
lean_object* v_reuseFailAlloc_5140_; 
v_reuseFailAlloc_5140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5140_, 0, v_a_5134_);
v___x_5139_ = v_reuseFailAlloc_5140_;
goto v_reusejp_5138_;
}
v_reusejp_5138_:
{
return v___x_5139_;
}
}
}
}
case 5:
{
lean_object* v_fvarId_5142_; lean_object* v___x_5143_; lean_object* v___x_5144_; 
v_fvarId_5142_ = lean_ctor_get(v_code_4880_, 0);
v___x_5143_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5144_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_5143_, v_a_4881_);
if (lean_obj_tag(v___x_5144_) == 0)
{
lean_object* v_a_5145_; lean_object* v___x_5146_; lean_object* v___x_5147_; lean_object* v_varMap_5148_; lean_object* v___x_5149_; lean_object* v___x_5150_; 
v_a_5145_ = lean_ctor_get(v___x_5144_, 0);
lean_inc(v_a_5145_);
lean_dec_ref_known(v___x_5144_, 1);
v___x_5146_ = lean_st_ref_take(v_a_4882_);
lean_dec(v___x_5146_);
v___x_5147_ = lean_st_ref_put(v_a_4882_, v_a_5145_);
v_varMap_5148_ = lean_ctor_get(v_a_4881_, 3);
v___x_5149_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_5148_, v_fvarId_5142_);
lean_inc(v_fvarId_5142_);
v___x_5150_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_5142_, v_a_4881_, v_a_4882_);
if (lean_obj_tag(v___x_5150_) == 0)
{
lean_object* v___x_5152_; uint8_t v_isShared_5153_; uint8_t v_isSharedCheck_5174_; 
v_isSharedCheck_5174_ = !lean_is_exclusive(v___x_5150_);
if (v_isSharedCheck_5174_ == 0)
{
lean_object* v_unused_5175_; 
v_unused_5175_ = lean_ctor_get(v___x_5150_, 0);
lean_dec(v_unused_5175_);
v___x_5152_ = v___x_5150_;
v_isShared_5153_ = v_isSharedCheck_5174_;
goto v_resetjp_5151_;
}
else
{
lean_dec(v___x_5150_);
v___x_5152_ = lean_box(0);
v_isShared_5153_ = v_isSharedCheck_5174_;
goto v_resetjp_5151_;
}
v_resetjp_5151_:
{
lean_object* v___x_5154_; uint8_t v_isPossibleRef_5155_; 
v___x_5154_ = lean_st_ref_get(v_a_4882_);
v_isPossibleRef_5155_ = lean_ctor_get_uint8(v___x_5149_, sizeof(void*)*2);
if (v_isPossibleRef_5155_ == 0)
{
lean_object* v___x_5157_; 
lean_dec(v___x_5154_);
lean_dec_ref(v___x_5149_);
if (v_isShared_5153_ == 0)
{
lean_ctor_set(v___x_5152_, 0, v_code_4880_);
v___x_5157_ = v___x_5152_;
goto v_reusejp_5156_;
}
else
{
lean_object* v_reuseFailAlloc_5158_; 
v_reuseFailAlloc_5158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5158_, 0, v_code_4880_);
v___x_5157_ = v_reuseFailAlloc_5158_;
goto v_reusejp_5156_;
}
v_reusejp_5156_:
{
return v___x_5157_;
}
}
else
{
uint8_t v_isDefiniteRef_5159_; uint8_t v_persistent_5160_; lean_object* v_borrows_5161_; uint8_t v___x_5162_; 
v_isDefiniteRef_5159_ = lean_ctor_get_uint8(v___x_5149_, sizeof(void*)*2 + 1);
v_persistent_5160_ = lean_ctor_get_uint8(v___x_5149_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_5149_);
v_borrows_5161_ = lean_ctor_get(v___x_5154_, 1);
lean_inc_ref(v_borrows_5161_);
lean_dec(v___x_5154_);
v___x_5162_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_5161_, v_fvarId_5142_);
lean_dec_ref(v_borrows_5161_);
if (v___x_5162_ == 0)
{
lean_object* v___x_5164_; 
if (v_isShared_5153_ == 0)
{
lean_ctor_set(v___x_5152_, 0, v_code_4880_);
v___x_5164_ = v___x_5152_;
goto v_reusejp_5163_;
}
else
{
lean_object* v_reuseFailAlloc_5165_; 
v_reuseFailAlloc_5165_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5165_, 0, v_code_4880_);
v___x_5164_ = v_reuseFailAlloc_5165_;
goto v_reusejp_5163_;
}
v_reusejp_5163_:
{
return v___x_5164_;
}
}
else
{
lean_object* v___x_5166_; uint8_t v___y_5168_; 
lean_inc(v_fvarId_5142_);
v___x_5166_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_5159_ == 0)
{
v___y_5168_ = v___x_5162_;
goto v___jp_5167_;
}
else
{
uint8_t v___x_5173_; 
v___x_5173_ = 0;
v___y_5168_ = v___x_5173_;
goto v___jp_5167_;
}
v___jp_5167_:
{
lean_object* v___x_5169_; lean_object* v___x_5171_; 
v___x_5169_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_5169_, 0, v_fvarId_5142_);
lean_ctor_set(v___x_5169_, 1, v___x_5166_);
lean_ctor_set(v___x_5169_, 2, v_code_4880_);
lean_ctor_set_uint8(v___x_5169_, sizeof(void*)*3, v___y_5168_);
lean_ctor_set_uint8(v___x_5169_, sizeof(void*)*3 + 1, v_persistent_5160_);
if (v_isShared_5153_ == 0)
{
lean_ctor_set(v___x_5152_, 0, v___x_5169_);
v___x_5171_ = v___x_5152_;
goto v_reusejp_5170_;
}
else
{
lean_object* v_reuseFailAlloc_5172_; 
v_reuseFailAlloc_5172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5172_, 0, v___x_5169_);
v___x_5171_ = v_reuseFailAlloc_5172_;
goto v_reusejp_5170_;
}
v_reusejp_5170_:
{
return v___x_5171_;
}
}
}
}
}
}
else
{
lean_object* v_a_5176_; lean_object* v___x_5178_; uint8_t v_isShared_5179_; uint8_t v_isSharedCheck_5183_; 
lean_dec_ref(v___x_5149_);
lean_dec_ref_known(v_code_4880_, 1);
v_a_5176_ = lean_ctor_get(v___x_5150_, 0);
v_isSharedCheck_5183_ = !lean_is_exclusive(v___x_5150_);
if (v_isSharedCheck_5183_ == 0)
{
v___x_5178_ = v___x_5150_;
v_isShared_5179_ = v_isSharedCheck_5183_;
goto v_resetjp_5177_;
}
else
{
lean_inc(v_a_5176_);
lean_dec(v___x_5150_);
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
else
{
lean_object* v_a_5184_; lean_object* v___x_5186_; uint8_t v_isShared_5187_; uint8_t v_isSharedCheck_5191_; 
lean_dec_ref_known(v_code_4880_, 1);
v_a_5184_ = lean_ctor_get(v___x_5144_, 0);
v_isSharedCheck_5191_ = !lean_is_exclusive(v___x_5144_);
if (v_isSharedCheck_5191_ == 0)
{
v___x_5186_ = v___x_5144_;
v_isShared_5187_ = v_isSharedCheck_5191_;
goto v_resetjp_5185_;
}
else
{
lean_inc(v_a_5184_);
lean_dec(v___x_5144_);
v___x_5186_ = lean_box(0);
v_isShared_5187_ = v_isSharedCheck_5191_;
goto v_resetjp_5185_;
}
v_resetjp_5185_:
{
lean_object* v___x_5189_; 
if (v_isShared_5187_ == 0)
{
v___x_5189_ = v___x_5186_;
goto v_reusejp_5188_;
}
else
{
lean_object* v_reuseFailAlloc_5190_; 
v_reuseFailAlloc_5190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5190_, 0, v_a_5184_);
v___x_5189_ = v_reuseFailAlloc_5190_;
goto v_reusejp_5188_;
}
v_reusejp_5188_:
{
return v___x_5189_;
}
}
}
}
case 6:
{
lean_object* v___x_5192_; lean_object* v___x_5193_; 
v___x_5192_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5193_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_5192_, v_a_4881_);
if (lean_obj_tag(v___x_5193_) == 0)
{
lean_object* v_a_5194_; lean_object* v___x_5196_; uint8_t v_isShared_5197_; uint8_t v_isSharedCheck_5203_; 
v_a_5194_ = lean_ctor_get(v___x_5193_, 0);
v_isSharedCheck_5203_ = !lean_is_exclusive(v___x_5193_);
if (v_isSharedCheck_5203_ == 0)
{
v___x_5196_ = v___x_5193_;
v_isShared_5197_ = v_isSharedCheck_5203_;
goto v_resetjp_5195_;
}
else
{
lean_inc(v_a_5194_);
lean_dec(v___x_5193_);
v___x_5196_ = lean_box(0);
v_isShared_5197_ = v_isSharedCheck_5203_;
goto v_resetjp_5195_;
}
v_resetjp_5195_:
{
lean_object* v___x_5198_; lean_object* v___x_5199_; lean_object* v___x_5201_; 
v___x_5198_ = lean_st_ref_take(v_a_4882_);
lean_dec(v___x_5198_);
v___x_5199_ = lean_st_ref_put(v_a_4882_, v_a_5194_);
if (v_isShared_5197_ == 0)
{
lean_ctor_set(v___x_5196_, 0, v_code_4880_);
v___x_5201_ = v___x_5196_;
goto v_reusejp_5200_;
}
else
{
lean_object* v_reuseFailAlloc_5202_; 
v_reuseFailAlloc_5202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5202_, 0, v_code_4880_);
v___x_5201_ = v_reuseFailAlloc_5202_;
goto v_reusejp_5200_;
}
v_reusejp_5200_:
{
return v___x_5201_;
}
}
}
else
{
lean_object* v_a_5204_; lean_object* v___x_5206_; uint8_t v_isShared_5207_; uint8_t v_isSharedCheck_5211_; 
lean_dec_ref_known(v_code_4880_, 1);
v_a_5204_ = lean_ctor_get(v___x_5193_, 0);
v_isSharedCheck_5211_ = !lean_is_exclusive(v___x_5193_);
if (v_isSharedCheck_5211_ == 0)
{
v___x_5206_ = v___x_5193_;
v_isShared_5207_ = v_isSharedCheck_5211_;
goto v_resetjp_5205_;
}
else
{
lean_inc(v_a_5204_);
lean_dec(v___x_5193_);
v___x_5206_ = lean_box(0);
v_isShared_5207_ = v_isSharedCheck_5211_;
goto v_resetjp_5205_;
}
v_resetjp_5205_:
{
lean_object* v___x_5209_; 
if (v_isShared_5207_ == 0)
{
v___x_5209_ = v___x_5206_;
goto v_reusejp_5208_;
}
else
{
lean_object* v_reuseFailAlloc_5210_; 
v_reuseFailAlloc_5210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5210_, 0, v_a_5204_);
v___x_5209_ = v_reuseFailAlloc_5210_;
goto v_reusejp_5208_;
}
v_reusejp_5208_:
{
return v___x_5209_;
}
}
}
}
case 8:
{
lean_object* v_fvarId_5212_; lean_object* v_i_5213_; lean_object* v_y_5214_; lean_object* v_k_5215_; lean_object* v___x_5216_; 
v_fvarId_5212_ = lean_ctor_get(v_code_4880_, 0);
v_i_5213_ = lean_ctor_get(v_code_4880_, 1);
v_y_5214_ = lean_ctor_get(v_code_4880_, 2);
v_k_5215_ = lean_ctor_get(v_code_4880_, 3);
lean_inc_ref(v_k_5215_);
v___x_5216_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_5215_, v_a_4881_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_);
if (lean_obj_tag(v___x_5216_) == 0)
{
lean_object* v_a_5217_; lean_object* v___x_5218_; 
v_a_5217_ = lean_ctor_get(v___x_5216_, 0);
lean_inc(v_a_5217_);
lean_dec_ref_known(v___x_5216_, 1);
lean_inc(v_fvarId_5212_);
v___x_5218_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_5212_, v_a_4881_, v_a_4882_);
if (lean_obj_tag(v___x_5218_) == 0)
{
lean_object* v___x_5220_; uint8_t v_isShared_5221_; uint8_t v_isSharedCheck_5242_; 
v_isSharedCheck_5242_ = !lean_is_exclusive(v___x_5218_);
if (v_isSharedCheck_5242_ == 0)
{
lean_object* v_unused_5243_; 
v_unused_5243_ = lean_ctor_get(v___x_5218_, 0);
lean_dec(v_unused_5243_);
v___x_5220_ = v___x_5218_;
v_isShared_5221_ = v_isSharedCheck_5242_;
goto v_resetjp_5219_;
}
else
{
lean_dec(v___x_5218_);
v___x_5220_ = lean_box(0);
v_isShared_5221_ = v_isSharedCheck_5242_;
goto v_resetjp_5219_;
}
v_resetjp_5219_:
{
size_t v___x_5222_; size_t v___x_5223_; uint8_t v___x_5224_; 
v___x_5222_ = lean_ptr_addr(v_k_5215_);
v___x_5223_ = lean_ptr_addr(v_a_5217_);
v___x_5224_ = lean_usize_dec_eq(v___x_5222_, v___x_5223_);
if (v___x_5224_ == 0)
{
lean_object* v___x_5226_; uint8_t v_isShared_5227_; uint8_t v_isSharedCheck_5234_; 
lean_inc(v_y_5214_);
lean_inc(v_i_5213_);
lean_inc(v_fvarId_5212_);
v_isSharedCheck_5234_ = !lean_is_exclusive(v_code_4880_);
if (v_isSharedCheck_5234_ == 0)
{
lean_object* v_unused_5235_; lean_object* v_unused_5236_; lean_object* v_unused_5237_; lean_object* v_unused_5238_; 
v_unused_5235_ = lean_ctor_get(v_code_4880_, 3);
lean_dec(v_unused_5235_);
v_unused_5236_ = lean_ctor_get(v_code_4880_, 2);
lean_dec(v_unused_5236_);
v_unused_5237_ = lean_ctor_get(v_code_4880_, 1);
lean_dec(v_unused_5237_);
v_unused_5238_ = lean_ctor_get(v_code_4880_, 0);
lean_dec(v_unused_5238_);
v___x_5226_ = v_code_4880_;
v_isShared_5227_ = v_isSharedCheck_5234_;
goto v_resetjp_5225_;
}
else
{
lean_dec(v_code_4880_);
v___x_5226_ = lean_box(0);
v_isShared_5227_ = v_isSharedCheck_5234_;
goto v_resetjp_5225_;
}
v_resetjp_5225_:
{
lean_object* v___x_5229_; 
if (v_isShared_5227_ == 0)
{
lean_ctor_set(v___x_5226_, 3, v_a_5217_);
v___x_5229_ = v___x_5226_;
goto v_reusejp_5228_;
}
else
{
lean_object* v_reuseFailAlloc_5233_; 
v_reuseFailAlloc_5233_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5233_, 0, v_fvarId_5212_);
lean_ctor_set(v_reuseFailAlloc_5233_, 1, v_i_5213_);
lean_ctor_set(v_reuseFailAlloc_5233_, 2, v_y_5214_);
lean_ctor_set(v_reuseFailAlloc_5233_, 3, v_a_5217_);
v___x_5229_ = v_reuseFailAlloc_5233_;
goto v_reusejp_5228_;
}
v_reusejp_5228_:
{
lean_object* v___x_5231_; 
if (v_isShared_5221_ == 0)
{
lean_ctor_set(v___x_5220_, 0, v___x_5229_);
v___x_5231_ = v___x_5220_;
goto v_reusejp_5230_;
}
else
{
lean_object* v_reuseFailAlloc_5232_; 
v_reuseFailAlloc_5232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5232_, 0, v___x_5229_);
v___x_5231_ = v_reuseFailAlloc_5232_;
goto v_reusejp_5230_;
}
v_reusejp_5230_:
{
return v___x_5231_;
}
}
}
}
else
{
lean_object* v___x_5240_; 
lean_dec(v_a_5217_);
if (v_isShared_5221_ == 0)
{
lean_ctor_set(v___x_5220_, 0, v_code_4880_);
v___x_5240_ = v___x_5220_;
goto v_reusejp_5239_;
}
else
{
lean_object* v_reuseFailAlloc_5241_; 
v_reuseFailAlloc_5241_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5241_, 0, v_code_4880_);
v___x_5240_ = v_reuseFailAlloc_5241_;
goto v_reusejp_5239_;
}
v_reusejp_5239_:
{
return v___x_5240_;
}
}
}
}
else
{
lean_object* v_a_5244_; lean_object* v___x_5246_; uint8_t v_isShared_5247_; uint8_t v_isSharedCheck_5251_; 
lean_dec(v_a_5217_);
lean_dec_ref_known(v_code_4880_, 4);
v_a_5244_ = lean_ctor_get(v___x_5218_, 0);
v_isSharedCheck_5251_ = !lean_is_exclusive(v___x_5218_);
if (v_isSharedCheck_5251_ == 0)
{
v___x_5246_ = v___x_5218_;
v_isShared_5247_ = v_isSharedCheck_5251_;
goto v_resetjp_5245_;
}
else
{
lean_inc(v_a_5244_);
lean_dec(v___x_5218_);
v___x_5246_ = lean_box(0);
v_isShared_5247_ = v_isSharedCheck_5251_;
goto v_resetjp_5245_;
}
v_resetjp_5245_:
{
lean_object* v___x_5249_; 
if (v_isShared_5247_ == 0)
{
v___x_5249_ = v___x_5246_;
goto v_reusejp_5248_;
}
else
{
lean_object* v_reuseFailAlloc_5250_; 
v_reuseFailAlloc_5250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5250_, 0, v_a_5244_);
v___x_5249_ = v_reuseFailAlloc_5250_;
goto v_reusejp_5248_;
}
v_reusejp_5248_:
{
return v___x_5249_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_4880_, 4);
return v___x_5216_;
}
}
case 9:
{
lean_object* v_fvarId_5252_; lean_object* v_i_5253_; lean_object* v_offset_5254_; lean_object* v_y_5255_; lean_object* v_ty_5256_; lean_object* v_k_5257_; lean_object* v___x_5258_; 
v_fvarId_5252_ = lean_ctor_get(v_code_4880_, 0);
v_i_5253_ = lean_ctor_get(v_code_4880_, 1);
v_offset_5254_ = lean_ctor_get(v_code_4880_, 2);
v_y_5255_ = lean_ctor_get(v_code_4880_, 3);
v_ty_5256_ = lean_ctor_get(v_code_4880_, 4);
v_k_5257_ = lean_ctor_get(v_code_4880_, 5);
lean_inc_ref(v_k_5257_);
v___x_5258_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_5257_, v_a_4881_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_);
if (lean_obj_tag(v___x_5258_) == 0)
{
lean_object* v_a_5259_; lean_object* v___x_5260_; 
v_a_5259_ = lean_ctor_get(v___x_5258_, 0);
lean_inc(v_a_5259_);
lean_dec_ref_known(v___x_5258_, 1);
lean_inc(v_fvarId_5252_);
v___x_5260_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_5252_, v_a_4881_, v_a_4882_);
if (lean_obj_tag(v___x_5260_) == 0)
{
lean_object* v___x_5262_; uint8_t v_isShared_5263_; uint8_t v_isSharedCheck_5286_; 
v_isSharedCheck_5286_ = !lean_is_exclusive(v___x_5260_);
if (v_isSharedCheck_5286_ == 0)
{
lean_object* v_unused_5287_; 
v_unused_5287_ = lean_ctor_get(v___x_5260_, 0);
lean_dec(v_unused_5287_);
v___x_5262_ = v___x_5260_;
v_isShared_5263_ = v_isSharedCheck_5286_;
goto v_resetjp_5261_;
}
else
{
lean_dec(v___x_5260_);
v___x_5262_ = lean_box(0);
v_isShared_5263_ = v_isSharedCheck_5286_;
goto v_resetjp_5261_;
}
v_resetjp_5261_:
{
size_t v___x_5264_; size_t v___x_5265_; uint8_t v___x_5266_; 
v___x_5264_ = lean_ptr_addr(v_k_5257_);
v___x_5265_ = lean_ptr_addr(v_a_5259_);
v___x_5266_ = lean_usize_dec_eq(v___x_5264_, v___x_5265_);
if (v___x_5266_ == 0)
{
lean_object* v___x_5268_; uint8_t v_isShared_5269_; uint8_t v_isSharedCheck_5276_; 
lean_inc_ref(v_ty_5256_);
lean_inc(v_y_5255_);
lean_inc(v_offset_5254_);
lean_inc(v_i_5253_);
lean_inc(v_fvarId_5252_);
v_isSharedCheck_5276_ = !lean_is_exclusive(v_code_4880_);
if (v_isSharedCheck_5276_ == 0)
{
lean_object* v_unused_5277_; lean_object* v_unused_5278_; lean_object* v_unused_5279_; lean_object* v_unused_5280_; lean_object* v_unused_5281_; lean_object* v_unused_5282_; 
v_unused_5277_ = lean_ctor_get(v_code_4880_, 5);
lean_dec(v_unused_5277_);
v_unused_5278_ = lean_ctor_get(v_code_4880_, 4);
lean_dec(v_unused_5278_);
v_unused_5279_ = lean_ctor_get(v_code_4880_, 3);
lean_dec(v_unused_5279_);
v_unused_5280_ = lean_ctor_get(v_code_4880_, 2);
lean_dec(v_unused_5280_);
v_unused_5281_ = lean_ctor_get(v_code_4880_, 1);
lean_dec(v_unused_5281_);
v_unused_5282_ = lean_ctor_get(v_code_4880_, 0);
lean_dec(v_unused_5282_);
v___x_5268_ = v_code_4880_;
v_isShared_5269_ = v_isSharedCheck_5276_;
goto v_resetjp_5267_;
}
else
{
lean_dec(v_code_4880_);
v___x_5268_ = lean_box(0);
v_isShared_5269_ = v_isSharedCheck_5276_;
goto v_resetjp_5267_;
}
v_resetjp_5267_:
{
lean_object* v___x_5271_; 
if (v_isShared_5269_ == 0)
{
lean_ctor_set(v___x_5268_, 5, v_a_5259_);
v___x_5271_ = v___x_5268_;
goto v_reusejp_5270_;
}
else
{
lean_object* v_reuseFailAlloc_5275_; 
v_reuseFailAlloc_5275_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5275_, 0, v_fvarId_5252_);
lean_ctor_set(v_reuseFailAlloc_5275_, 1, v_i_5253_);
lean_ctor_set(v_reuseFailAlloc_5275_, 2, v_offset_5254_);
lean_ctor_set(v_reuseFailAlloc_5275_, 3, v_y_5255_);
lean_ctor_set(v_reuseFailAlloc_5275_, 4, v_ty_5256_);
lean_ctor_set(v_reuseFailAlloc_5275_, 5, v_a_5259_);
v___x_5271_ = v_reuseFailAlloc_5275_;
goto v_reusejp_5270_;
}
v_reusejp_5270_:
{
lean_object* v___x_5273_; 
if (v_isShared_5263_ == 0)
{
lean_ctor_set(v___x_5262_, 0, v___x_5271_);
v___x_5273_ = v___x_5262_;
goto v_reusejp_5272_;
}
else
{
lean_object* v_reuseFailAlloc_5274_; 
v_reuseFailAlloc_5274_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5274_, 0, v___x_5271_);
v___x_5273_ = v_reuseFailAlloc_5274_;
goto v_reusejp_5272_;
}
v_reusejp_5272_:
{
return v___x_5273_;
}
}
}
}
else
{
lean_object* v___x_5284_; 
lean_dec(v_a_5259_);
if (v_isShared_5263_ == 0)
{
lean_ctor_set(v___x_5262_, 0, v_code_4880_);
v___x_5284_ = v___x_5262_;
goto v_reusejp_5283_;
}
else
{
lean_object* v_reuseFailAlloc_5285_; 
v_reuseFailAlloc_5285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5285_, 0, v_code_4880_);
v___x_5284_ = v_reuseFailAlloc_5285_;
goto v_reusejp_5283_;
}
v_reusejp_5283_:
{
return v___x_5284_;
}
}
}
}
else
{
lean_object* v_a_5288_; lean_object* v___x_5290_; uint8_t v_isShared_5291_; uint8_t v_isSharedCheck_5295_; 
lean_dec(v_a_5259_);
lean_dec_ref_known(v_code_4880_, 6);
v_a_5288_ = lean_ctor_get(v___x_5260_, 0);
v_isSharedCheck_5295_ = !lean_is_exclusive(v___x_5260_);
if (v_isSharedCheck_5295_ == 0)
{
v___x_5290_ = v___x_5260_;
v_isShared_5291_ = v_isSharedCheck_5295_;
goto v_resetjp_5289_;
}
else
{
lean_inc(v_a_5288_);
lean_dec(v___x_5260_);
v___x_5290_ = lean_box(0);
v_isShared_5291_ = v_isSharedCheck_5295_;
goto v_resetjp_5289_;
}
v_resetjp_5289_:
{
lean_object* v___x_5293_; 
if (v_isShared_5291_ == 0)
{
v___x_5293_ = v___x_5290_;
goto v_reusejp_5292_;
}
else
{
lean_object* v_reuseFailAlloc_5294_; 
v_reuseFailAlloc_5294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5294_, 0, v_a_5288_);
v___x_5293_ = v_reuseFailAlloc_5294_;
goto v_reusejp_5292_;
}
v_reusejp_5292_:
{
return v___x_5293_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_4880_, 6);
return v___x_5258_;
}
}
default: 
{
lean_object* v___x_5296_; lean_object* v___x_5297_; 
lean_dec_ref(v_code_4880_);
v___x_5296_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1);
v___x_5297_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(v___x_5296_, v_a_4881_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_);
return v___x_5297_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(lean_object* v_cases_5298_, size_t v_sz_5299_, size_t v_i_5300_, lean_object* v_bs_5301_, lean_object* v___y_5302_, lean_object* v___y_5303_, lean_object* v___y_5304_, lean_object* v___y_5305_, lean_object* v___y_5306_, lean_object* v___y_5307_){
_start:
{
uint8_t v___x_5309_; 
v___x_5309_ = lean_usize_dec_lt(v_i_5300_, v_sz_5299_);
if (v___x_5309_ == 0)
{
lean_object* v___x_5310_; 
lean_dec_ref(v_cases_5298_);
v___x_5310_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5310_, 0, v_bs_5301_);
return v___x_5310_;
}
else
{
lean_object* v_v_5311_; lean_object* v___x_5312_; lean_object* v_bs_x27_5313_; lean_object* v___x_5314_; lean_object* v_a_5316_; lean_object* v___x_5325_; lean_object* v___x_5326_; lean_object* v___x_5327_; 
v_v_5311_ = lean_array_uget(v_bs_5301_, v_i_5300_);
v___x_5312_ = lean_unsigned_to_nat(0u);
v_bs_x27_5313_ = lean_array_uset(v_bs_5301_, v_i_5300_, v___x_5312_);
v___x_5314_ = lean_st_ref_get(v___y_5303_);
v___x_5325_ = lean_st_ref_take(v___y_5303_);
lean_dec(v___x_5325_);
v___x_5326_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5327_ = lean_st_ref_put(v___y_5303_, v___x_5326_);
if (lean_obj_tag(v_v_5311_) == 1)
{
lean_object* v_info_5328_; lean_object* v_code_5329_; lean_object* v_discr_5330_; lean_object* v_resetTargets_5331_; lean_object* v_unconditionalBorrows_5332_; lean_object* v_derivedValMap_5333_; lean_object* v_varMap_5334_; lean_object* v_jpLiveVarMap_5335_; lean_object* v_idx_5336_; lean_object* v___y_5338_; lean_object* v___x_5353_; 
v_info_5328_ = lean_ctor_get(v_v_5311_, 0);
v_code_5329_ = lean_ctor_get(v_v_5311_, 1);
v_discr_5330_ = lean_ctor_get(v_cases_5298_, 2);
v_resetTargets_5331_ = lean_ctor_get(v___y_5302_, 0);
v_unconditionalBorrows_5332_ = lean_ctor_get(v___y_5302_, 1);
v_derivedValMap_5333_ = lean_ctor_get(v___y_5302_, 2);
v_varMap_5334_ = lean_ctor_get(v___y_5302_, 3);
v_jpLiveVarMap_5335_ = lean_ctor_get(v___y_5302_, 4);
v_idx_5336_ = lean_ctor_get(v___y_5302_, 5);
v___x_5353_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_varMap_5334_, v_discr_5330_);
if (lean_obj_tag(v___x_5353_) == 0)
{
lean_inc(v_varMap_5334_);
v___y_5338_ = v_varMap_5334_;
goto v___jp_5337_;
}
else
{
lean_object* v_val_5354_; lean_object* v___x_5356_; uint8_t v_isShared_5357_; uint8_t v_isSharedCheck_5375_; 
v_val_5354_ = lean_ctor_get(v___x_5353_, 0);
v_isSharedCheck_5375_ = !lean_is_exclusive(v___x_5353_);
if (v_isSharedCheck_5375_ == 0)
{
v___x_5356_ = v___x_5353_;
v_isShared_5357_ = v_isSharedCheck_5375_;
goto v_resetjp_5355_;
}
else
{
lean_inc(v_val_5354_);
lean_dec(v___x_5353_);
v___x_5356_ = lean_box(0);
v_isShared_5357_ = v_isSharedCheck_5375_;
goto v_resetjp_5355_;
}
v_resetjp_5355_:
{
uint8_t v_persistent_5358_; lean_object* v___x_5360_; uint8_t v_isShared_5361_; uint8_t v_isSharedCheck_5372_; 
v_persistent_5358_ = lean_ctor_get_uint8(v_val_5354_, sizeof(void*)*2 + 2);
v_isSharedCheck_5372_ = !lean_is_exclusive(v_val_5354_);
if (v_isSharedCheck_5372_ == 0)
{
lean_object* v_unused_5373_; lean_object* v_unused_5374_; 
v_unused_5373_ = lean_ctor_get(v_val_5354_, 1);
lean_dec(v_unused_5373_);
v_unused_5374_ = lean_ctor_get(v_val_5354_, 0);
lean_dec(v_unused_5374_);
v___x_5360_ = v_val_5354_;
v_isShared_5361_ = v_isSharedCheck_5372_;
goto v_resetjp_5359_;
}
else
{
lean_dec(v_val_5354_);
v___x_5360_ = lean_box(0);
v_isShared_5361_ = v_isSharedCheck_5372_;
goto v_resetjp_5359_;
}
v_resetjp_5359_:
{
uint8_t v___x_5362_; lean_object* v___x_5363_; lean_object* v___x_5364_; lean_object* v___x_5366_; 
v___x_5362_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_info_5328_);
v___x_5363_ = lean_unsigned_to_nat(1u);
v___x_5364_ = lean_nat_add(v_idx_5336_, v___x_5363_);
lean_inc_ref(v_info_5328_);
if (v_isShared_5357_ == 0)
{
lean_ctor_set(v___x_5356_, 0, v_info_5328_);
v___x_5366_ = v___x_5356_;
goto v_reusejp_5365_;
}
else
{
lean_object* v_reuseFailAlloc_5371_; 
v_reuseFailAlloc_5371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5371_, 0, v_info_5328_);
v___x_5366_ = v_reuseFailAlloc_5371_;
goto v_reusejp_5365_;
}
v_reusejp_5365_:
{
lean_object* v___x_5368_; 
if (v_isShared_5361_ == 0)
{
lean_ctor_set(v___x_5360_, 1, v___x_5366_);
lean_ctor_set(v___x_5360_, 0, v___x_5364_);
v___x_5368_ = v___x_5360_;
goto v_reusejp_5367_;
}
else
{
lean_object* v_reuseFailAlloc_5370_; 
v_reuseFailAlloc_5370_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_5370_, 0, v___x_5364_);
lean_ctor_set(v_reuseFailAlloc_5370_, 1, v___x_5366_);
lean_ctor_set_uint8(v_reuseFailAlloc_5370_, sizeof(void*)*2 + 2, v_persistent_5358_);
v___x_5368_ = v_reuseFailAlloc_5370_;
goto v_reusejp_5367_;
}
v_reusejp_5367_:
{
lean_object* v___x_5369_; 
lean_ctor_set_uint8(v___x_5368_, sizeof(void*)*2, v___x_5362_);
lean_ctor_set_uint8(v___x_5368_, sizeof(void*)*2 + 1, v___x_5362_);
lean_inc(v_varMap_5334_);
lean_inc(v_discr_5330_);
v___x_5369_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_5330_, v___x_5368_, v_varMap_5334_);
v___y_5338_ = v___x_5369_;
goto v___jp_5337_;
}
}
}
}
}
v___jp_5337_:
{
lean_object* v___x_5339_; lean_object* v___x_5340_; lean_object* v___x_5341_; lean_object* v___x_5342_; 
v___x_5339_ = lean_unsigned_to_nat(1u);
v___x_5340_ = lean_nat_add(v_idx_5336_, v___x_5339_);
lean_inc(v_jpLiveVarMap_5335_);
lean_inc(v_derivedValMap_5333_);
lean_inc(v_unconditionalBorrows_5332_);
lean_inc_ref(v_resetTargets_5331_);
v___x_5341_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5341_, 0, v_resetTargets_5331_);
lean_ctor_set(v___x_5341_, 1, v_unconditionalBorrows_5332_);
lean_ctor_set(v___x_5341_, 2, v_derivedValMap_5333_);
lean_ctor_set(v___x_5341_, 3, v___y_5338_);
lean_ctor_set(v___x_5341_, 4, v_jpLiveVarMap_5335_);
lean_ctor_set(v___x_5341_, 5, v___x_5340_);
lean_inc_ref(v_code_5329_);
v___x_5342_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5329_, v___x_5341_, v___y_5303_, v___y_5304_, v___y_5305_, v___y_5306_, v___y_5307_);
lean_dec_ref_known(v___x_5341_, 6);
if (lean_obj_tag(v___x_5342_) == 0)
{
lean_object* v_a_5343_; lean_object* v___x_5344_; 
v_a_5343_ = lean_ctor_get(v___x_5342_, 0);
lean_inc(v_a_5343_);
lean_dec_ref_known(v___x_5342_, 1);
v___x_5344_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_5311_, v_a_5343_);
v_a_5316_ = v___x_5344_;
goto v___jp_5315_;
}
else
{
lean_object* v_a_5345_; lean_object* v___x_5347_; uint8_t v_isShared_5348_; uint8_t v_isSharedCheck_5352_; 
lean_dec_ref_known(v_v_5311_, 2);
lean_dec(v___x_5314_);
lean_dec_ref(v_bs_x27_5313_);
lean_dec_ref(v_cases_5298_);
v_a_5345_ = lean_ctor_get(v___x_5342_, 0);
v_isSharedCheck_5352_ = !lean_is_exclusive(v___x_5342_);
if (v_isSharedCheck_5352_ == 0)
{
v___x_5347_ = v___x_5342_;
v_isShared_5348_ = v_isSharedCheck_5352_;
goto v_resetjp_5346_;
}
else
{
lean_inc(v_a_5345_);
lean_dec(v___x_5342_);
v___x_5347_ = lean_box(0);
v_isShared_5348_ = v_isSharedCheck_5352_;
goto v_resetjp_5346_;
}
v_resetjp_5346_:
{
lean_object* v___x_5350_; 
if (v_isShared_5348_ == 0)
{
v___x_5350_ = v___x_5347_;
goto v_reusejp_5349_;
}
else
{
lean_object* v_reuseFailAlloc_5351_; 
v_reuseFailAlloc_5351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5351_, 0, v_a_5345_);
v___x_5350_ = v_reuseFailAlloc_5351_;
goto v_reusejp_5349_;
}
v_reusejp_5349_:
{
return v___x_5350_;
}
}
}
}
}
else
{
lean_object* v_code_5376_; lean_object* v___x_5377_; 
v_code_5376_ = lean_ctor_get(v_v_5311_, 0);
lean_inc_ref(v_code_5376_);
v___x_5377_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5376_, v___y_5302_, v___y_5303_, v___y_5304_, v___y_5305_, v___y_5306_, v___y_5307_);
if (lean_obj_tag(v___x_5377_) == 0)
{
lean_object* v_a_5378_; lean_object* v___x_5379_; 
v_a_5378_ = lean_ctor_get(v___x_5377_, 0);
lean_inc(v_a_5378_);
lean_dec_ref_known(v___x_5377_, 1);
v___x_5379_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_5311_, v_a_5378_);
v_a_5316_ = v___x_5379_;
goto v___jp_5315_;
}
else
{
lean_object* v_a_5380_; lean_object* v___x_5382_; uint8_t v_isShared_5383_; uint8_t v_isSharedCheck_5387_; 
lean_dec_ref_known(v_v_5311_, 1);
lean_dec(v___x_5314_);
lean_dec_ref(v_bs_x27_5313_);
lean_dec_ref(v_cases_5298_);
v_a_5380_ = lean_ctor_get(v___x_5377_, 0);
v_isSharedCheck_5387_ = !lean_is_exclusive(v___x_5377_);
if (v_isSharedCheck_5387_ == 0)
{
v___x_5382_ = v___x_5377_;
v_isShared_5383_ = v_isSharedCheck_5387_;
goto v_resetjp_5381_;
}
else
{
lean_inc(v_a_5380_);
lean_dec(v___x_5377_);
v___x_5382_ = lean_box(0);
v_isShared_5383_ = v_isSharedCheck_5387_;
goto v_resetjp_5381_;
}
v_resetjp_5381_:
{
lean_object* v___x_5385_; 
if (v_isShared_5383_ == 0)
{
v___x_5385_ = v___x_5382_;
goto v_reusejp_5384_;
}
else
{
lean_object* v_reuseFailAlloc_5386_; 
v_reuseFailAlloc_5386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5386_, 0, v_a_5380_);
v___x_5385_ = v_reuseFailAlloc_5386_;
goto v_reusejp_5384_;
}
v_reusejp_5384_:
{
return v___x_5385_;
}
}
}
}
v___jp_5315_:
{
lean_object* v___x_5317_; lean_object* v___x_5318_; lean_object* v___x_5319_; lean_object* v___x_5320_; size_t v___x_5321_; size_t v___x_5322_; lean_object* v___x_5323_; 
v___x_5317_ = lean_st_ref_get(v___y_5303_);
v___x_5318_ = lean_st_ref_take(v___y_5303_);
lean_dec(v___x_5318_);
v___x_5319_ = lean_st_ref_put(v___y_5303_, v___x_5314_);
v___x_5320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5320_, 0, v_a_5316_);
lean_ctor_set(v___x_5320_, 1, v___x_5317_);
v___x_5321_ = ((size_t)1ULL);
v___x_5322_ = lean_usize_add(v_i_5300_, v___x_5321_);
v___x_5323_ = lean_array_uset(v_bs_x27_5313_, v_i_5300_, v___x_5320_);
v_i_5300_ = v___x_5322_;
v_bs_5301_ = v___x_5323_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6___boxed(lean_object* v_cases_5388_, lean_object* v_sz_5389_, lean_object* v_i_5390_, lean_object* v_bs_5391_, lean_object* v___y_5392_, lean_object* v___y_5393_, lean_object* v___y_5394_, lean_object* v___y_5395_, lean_object* v___y_5396_, lean_object* v___y_5397_, lean_object* v___y_5398_){
_start:
{
size_t v_sz_boxed_5399_; size_t v_i_boxed_5400_; lean_object* v_res_5401_; 
v_sz_boxed_5399_ = lean_unbox_usize(v_sz_5389_);
lean_dec(v_sz_5389_);
v_i_boxed_5400_ = lean_unbox_usize(v_i_5390_);
lean_dec(v_i_5390_);
v_res_5401_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(v_cases_5388_, v_sz_boxed_5399_, v_i_boxed_5400_, v_bs_5391_, v___y_5392_, v___y_5393_, v___y_5394_, v___y_5395_, v___y_5396_, v___y_5397_);
lean_dec(v___y_5397_);
lean_dec_ref(v___y_5396_);
lean_dec(v___y_5395_);
lean_dec_ref(v___y_5394_);
lean_dec(v___y_5393_);
lean_dec_ref(v___y_5392_);
return v_res_5401_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___boxed(lean_object* v_code_5402_, lean_object* v_a_5403_, lean_object* v_a_5404_, lean_object* v_a_5405_, lean_object* v_a_5406_, lean_object* v_a_5407_, lean_object* v_a_5408_, lean_object* v_a_5409_){
_start:
{
lean_object* v_res_5410_; 
v_res_5410_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5402_, v_a_5403_, v_a_5404_, v_a_5405_, v_a_5406_, v_a_5407_, v_a_5408_);
lean_dec(v_a_5408_);
lean_dec_ref(v_a_5407_);
lean_dec(v_a_5406_);
lean_dec_ref(v_a_5405_);
lean_dec(v_a_5404_);
lean_dec_ref(v_a_5403_);
return v_res_5410_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1(lean_object* v_00_u03b2_5411_, lean_object* v_m_5412_, lean_object* v_a_5413_, lean_object* v_b_5414_){
_start:
{
lean_object* v___x_5415_; 
v___x_5415_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(v_m_5412_, v_a_5413_, v_b_5414_);
return v___x_5415_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_5416_, lean_object* v_a_5417_, lean_object* v_b_5418_, lean_object* v_x_5419_){
_start:
{
lean_object* v___x_5420_; 
v___x_5420_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(v_a_5417_, v_b_5418_, v_x_5419_);
return v___x_5420_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(lean_object* v_decl_5421_, lean_object* v_code_5422_, lean_object* v_a_5423_, lean_object* v_a_5424_, lean_object* v_a_5425_, lean_object* v_a_5426_, lean_object* v_a_5427_, lean_object* v_a_5428_){
_start:
{
lean_object* v_toSignature_5430_; lean_object* v_params_5431_; lean_object* v___x_5432_; lean_object* v___x_5433_; uint8_t v___x_5434_; 
v_toSignature_5430_ = lean_ctor_get(v_decl_5421_, 0);
v_params_5431_ = lean_ctor_get(v_toSignature_5430_, 3);
v___x_5432_ = lean_unsigned_to_nat(0u);
v___x_5433_ = lean_array_get_size(v_params_5431_);
v___x_5434_ = lean_nat_dec_lt(v___x_5432_, v___x_5433_);
if (v___x_5434_ == 0)
{
lean_object* v___x_5435_; 
v___x_5435_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5422_, v_a_5423_, v_a_5424_, v_a_5425_, v_a_5426_, v_a_5427_, v_a_5428_);
if (lean_obj_tag(v___x_5435_) == 0)
{
lean_object* v_a_5436_; lean_object* v___x_5437_; 
v_a_5436_ = lean_ctor_get(v___x_5435_, 0);
lean_inc(v_a_5436_);
lean_dec_ref_known(v___x_5435_, 1);
v___x_5437_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_5431_, v_a_5436_, v_a_5423_, v_a_5424_, v_a_5425_, v_a_5426_, v_a_5427_, v_a_5428_);
return v___x_5437_;
}
else
{
return v___x_5435_;
}
}
else
{
size_t v___x_5438_; size_t v___x_5439_; lean_object* v___x_5440_; lean_object* v___x_5441_; 
v___x_5438_ = ((size_t)0ULL);
v___x_5439_ = lean_usize_of_nat(v___x_5433_);
lean_inc_ref(v_a_5423_);
v___x_5440_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_params_5431_, v___x_5438_, v___x_5439_, v_a_5423_);
v___x_5441_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5422_, v___x_5440_, v_a_5424_, v_a_5425_, v_a_5426_, v_a_5427_, v_a_5428_);
if (lean_obj_tag(v___x_5441_) == 0)
{
lean_object* v_a_5442_; lean_object* v___x_5443_; 
v_a_5442_ = lean_ctor_get(v___x_5441_, 0);
lean_inc(v_a_5442_);
lean_dec_ref_known(v___x_5441_, 1);
v___x_5443_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_5431_, v_a_5442_, v___x_5440_, v_a_5424_, v_a_5425_, v_a_5426_, v_a_5427_, v_a_5428_);
lean_dec_ref(v___x_5440_);
return v___x_5443_;
}
else
{
lean_dec_ref(v___x_5440_);
return v___x_5441_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go___boxed(lean_object* v_decl_5444_, lean_object* v_code_5445_, lean_object* v_a_5446_, lean_object* v_a_5447_, lean_object* v_a_5448_, lean_object* v_a_5449_, lean_object* v_a_5450_, lean_object* v_a_5451_, lean_object* v_a_5452_){
_start:
{
lean_object* v_res_5453_; 
v_res_5453_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(v_decl_5444_, v_code_5445_, v_a_5446_, v_a_5447_, v_a_5448_, v_a_5449_, v_a_5450_, v_a_5451_);
lean_dec(v_a_5451_);
lean_dec_ref(v_a_5450_);
lean_dec(v_a_5449_);
lean_dec_ref(v_a_5448_);
lean_dec(v_a_5447_);
lean_dec_ref(v_a_5446_);
lean_dec_ref(v_decl_5444_);
return v_res_5453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(lean_object* v_f_5454_, lean_object* v_v_5455_, lean_object* v___y_5456_, lean_object* v___y_5457_, lean_object* v___y_5458_, lean_object* v___y_5459_){
_start:
{
if (lean_obj_tag(v_v_5455_) == 0)
{
lean_object* v_code_5461_; lean_object* v___x_5463_; uint8_t v_isShared_5464_; uint8_t v_isSharedCheck_5485_; 
v_code_5461_ = lean_ctor_get(v_v_5455_, 0);
v_isSharedCheck_5485_ = !lean_is_exclusive(v_v_5455_);
if (v_isSharedCheck_5485_ == 0)
{
v___x_5463_ = v_v_5455_;
v_isShared_5464_ = v_isSharedCheck_5485_;
goto v_resetjp_5462_;
}
else
{
lean_inc(v_code_5461_);
lean_dec(v_v_5455_);
v___x_5463_ = lean_box(0);
v_isShared_5464_ = v_isSharedCheck_5485_;
goto v_resetjp_5462_;
}
v_resetjp_5462_:
{
lean_object* v___x_5465_; 
lean_inc(v___y_5459_);
lean_inc_ref(v___y_5458_);
lean_inc(v___y_5457_);
lean_inc_ref(v___y_5456_);
v___x_5465_ = lean_apply_6(v_f_5454_, v_code_5461_, v___y_5456_, v___y_5457_, v___y_5458_, v___y_5459_, lean_box(0));
if (lean_obj_tag(v___x_5465_) == 0)
{
lean_object* v_a_5466_; lean_object* v___x_5468_; uint8_t v_isShared_5469_; uint8_t v_isSharedCheck_5476_; 
v_a_5466_ = lean_ctor_get(v___x_5465_, 0);
v_isSharedCheck_5476_ = !lean_is_exclusive(v___x_5465_);
if (v_isSharedCheck_5476_ == 0)
{
v___x_5468_ = v___x_5465_;
v_isShared_5469_ = v_isSharedCheck_5476_;
goto v_resetjp_5467_;
}
else
{
lean_inc(v_a_5466_);
lean_dec(v___x_5465_);
v___x_5468_ = lean_box(0);
v_isShared_5469_ = v_isSharedCheck_5476_;
goto v_resetjp_5467_;
}
v_resetjp_5467_:
{
lean_object* v___x_5471_; 
if (v_isShared_5464_ == 0)
{
lean_ctor_set(v___x_5463_, 0, v_a_5466_);
v___x_5471_ = v___x_5463_;
goto v_reusejp_5470_;
}
else
{
lean_object* v_reuseFailAlloc_5475_; 
v_reuseFailAlloc_5475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5475_, 0, v_a_5466_);
v___x_5471_ = v_reuseFailAlloc_5475_;
goto v_reusejp_5470_;
}
v_reusejp_5470_:
{
lean_object* v___x_5473_; 
if (v_isShared_5469_ == 0)
{
lean_ctor_set(v___x_5468_, 0, v___x_5471_);
v___x_5473_ = v___x_5468_;
goto v_reusejp_5472_;
}
else
{
lean_object* v_reuseFailAlloc_5474_; 
v_reuseFailAlloc_5474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5474_, 0, v___x_5471_);
v___x_5473_ = v_reuseFailAlloc_5474_;
goto v_reusejp_5472_;
}
v_reusejp_5472_:
{
return v___x_5473_;
}
}
}
}
else
{
lean_object* v_a_5477_; lean_object* v___x_5479_; uint8_t v_isShared_5480_; uint8_t v_isSharedCheck_5484_; 
lean_del_object(v___x_5463_);
v_a_5477_ = lean_ctor_get(v___x_5465_, 0);
v_isSharedCheck_5484_ = !lean_is_exclusive(v___x_5465_);
if (v_isSharedCheck_5484_ == 0)
{
v___x_5479_ = v___x_5465_;
v_isShared_5480_ = v_isSharedCheck_5484_;
goto v_resetjp_5478_;
}
else
{
lean_inc(v_a_5477_);
lean_dec(v___x_5465_);
v___x_5479_ = lean_box(0);
v_isShared_5480_ = v_isSharedCheck_5484_;
goto v_resetjp_5478_;
}
v_resetjp_5478_:
{
lean_object* v___x_5482_; 
if (v_isShared_5480_ == 0)
{
v___x_5482_ = v___x_5479_;
goto v_reusejp_5481_;
}
else
{
lean_object* v_reuseFailAlloc_5483_; 
v_reuseFailAlloc_5483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5483_, 0, v_a_5477_);
v___x_5482_ = v_reuseFailAlloc_5483_;
goto v_reusejp_5481_;
}
v_reusejp_5481_:
{
return v___x_5482_;
}
}
}
}
}
else
{
lean_object* v___x_5486_; 
lean_dec_ref(v_f_5454_);
v___x_5486_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5486_, 0, v_v_5455_);
return v___x_5486_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg___boxed(lean_object* v_f_5487_, lean_object* v_v_5488_, lean_object* v___y_5489_, lean_object* v___y_5490_, lean_object* v___y_5491_, lean_object* v___y_5492_, lean_object* v___y_5493_){
_start:
{
lean_object* v_res_5494_; 
v_res_5494_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(v_f_5487_, v_v_5488_, v___y_5489_, v___y_5490_, v___y_5491_, v___y_5492_);
lean_dec(v___y_5492_);
lean_dec_ref(v___y_5491_);
lean_dec(v___y_5490_);
lean_dec_ref(v___y_5489_);
return v_res_5494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0(uint8_t v_pu_5495_, lean_object* v_f_5496_, lean_object* v_v_5497_, lean_object* v___y_5498_, lean_object* v___y_5499_, lean_object* v___y_5500_, lean_object* v___y_5501_){
_start:
{
lean_object* v___x_5503_; 
v___x_5503_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(v_f_5496_, v_v_5497_, v___y_5498_, v___y_5499_, v___y_5500_, v___y_5501_);
return v___x_5503_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___boxed(lean_object* v_pu_5504_, lean_object* v_f_5505_, lean_object* v_v_5506_, lean_object* v___y_5507_, lean_object* v___y_5508_, lean_object* v___y_5509_, lean_object* v___y_5510_, lean_object* v___y_5511_){
_start:
{
uint8_t v_pu_boxed_5512_; lean_object* v_res_5513_; 
v_pu_boxed_5512_ = lean_unbox(v_pu_5504_);
v_res_5513_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0(v_pu_boxed_5512_, v_f_5505_, v_v_5506_, v___y_5507_, v___y_5508_, v___y_5509_, v___y_5510_);
lean_dec(v___y_5510_);
lean_dec_ref(v___y_5509_);
lean_dec(v___y_5508_);
lean_dec_ref(v___y_5507_);
return v_res_5513_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0(lean_object* v_decl_5514_, lean_object* v_code_5515_, lean_object* v___y_5516_, lean_object* v___y_5517_, lean_object* v___y_5518_, lean_object* v___y_5519_){
_start:
{
lean_object* v___x_5521_; lean_object* v___x_5522_; lean_object* v___x_5523_; lean_object* v___x_5524_; lean_object* v___x_5525_; lean_object* v___x_5526_; lean_object* v___x_5527_; lean_object* v___x_5528_; 
lean_inc_ref(v_code_5515_);
v___x_5521_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets(v_code_5515_);
v___x_5522_ = lean_box(0);
v___x_5523_ = lean_box(1);
v___x_5524_ = lean_unsigned_to_nat(0u);
v___x_5525_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5525_, 0, v___x_5521_);
lean_ctor_set(v___x_5525_, 1, v___x_5522_);
lean_ctor_set(v___x_5525_, 2, v___x_5523_);
lean_ctor_set(v___x_5525_, 3, v___x_5523_);
lean_ctor_set(v___x_5525_, 4, v___x_5523_);
lean_ctor_set(v___x_5525_, 5, v___x_5524_);
v___x_5526_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5527_ = lean_st_mk_ref(v___x_5526_);
v___x_5528_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(v_decl_5514_, v_code_5515_, v___x_5525_, v___x_5527_, v___y_5516_, v___y_5517_, v___y_5518_, v___y_5519_);
lean_dec_ref_known(v___x_5525_, 6);
if (lean_obj_tag(v___x_5528_) == 0)
{
lean_object* v_a_5529_; lean_object* v___x_5531_; uint8_t v_isShared_5532_; uint8_t v_isSharedCheck_5537_; 
v_a_5529_ = lean_ctor_get(v___x_5528_, 0);
v_isSharedCheck_5537_ = !lean_is_exclusive(v___x_5528_);
if (v_isSharedCheck_5537_ == 0)
{
v___x_5531_ = v___x_5528_;
v_isShared_5532_ = v_isSharedCheck_5537_;
goto v_resetjp_5530_;
}
else
{
lean_inc(v_a_5529_);
lean_dec(v___x_5528_);
v___x_5531_ = lean_box(0);
v_isShared_5532_ = v_isSharedCheck_5537_;
goto v_resetjp_5530_;
}
v_resetjp_5530_:
{
lean_object* v___x_5533_; lean_object* v___x_5535_; 
v___x_5533_ = lean_st_ref_get(v___x_5527_);
lean_dec(v___x_5527_);
lean_dec(v___x_5533_);
if (v_isShared_5532_ == 0)
{
v___x_5535_ = v___x_5531_;
goto v_reusejp_5534_;
}
else
{
lean_object* v_reuseFailAlloc_5536_; 
v_reuseFailAlloc_5536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5536_, 0, v_a_5529_);
v___x_5535_ = v_reuseFailAlloc_5536_;
goto v_reusejp_5534_;
}
v_reusejp_5534_:
{
return v___x_5535_;
}
}
}
else
{
lean_dec(v___x_5527_);
return v___x_5528_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0___boxed(lean_object* v_decl_5538_, lean_object* v_code_5539_, lean_object* v___y_5540_, lean_object* v___y_5541_, lean_object* v___y_5542_, lean_object* v___y_5543_, lean_object* v___y_5544_){
_start:
{
lean_object* v_res_5545_; 
v_res_5545_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0(v_decl_5538_, v_code_5539_, v___y_5540_, v___y_5541_, v___y_5542_, v___y_5543_);
lean_dec(v___y_5543_);
lean_dec_ref(v___y_5542_);
lean_dec(v___y_5541_);
lean_dec_ref(v___y_5540_);
lean_dec_ref(v_decl_5538_);
return v_res_5545_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(lean_object* v_decl_5546_, lean_object* v_a_5547_, lean_object* v_a_5548_, lean_object* v_a_5549_, lean_object* v_a_5550_){
_start:
{
lean_object* v_toSignature_5552_; lean_object* v_value_5553_; uint8_t v_recursive_5554_; lean_object* v_inlineAttr_x3f_5555_; lean_object* v___f_5556_; lean_object* v___x_5557_; 
v_toSignature_5552_ = lean_ctor_get(v_decl_5546_, 0);
lean_inc_ref(v_toSignature_5552_);
v_value_5553_ = lean_ctor_get(v_decl_5546_, 1);
lean_inc_ref(v_value_5553_);
v_recursive_5554_ = lean_ctor_get_uint8(v_decl_5546_, sizeof(void*)*3);
v_inlineAttr_x3f_5555_ = lean_ctor_get(v_decl_5546_, 2);
lean_inc(v_inlineAttr_x3f_5555_);
v___f_5556_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0___boxed), 7, 1);
lean_closure_set(v___f_5556_, 0, v_decl_5546_);
v___x_5557_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(v___f_5556_, v_value_5553_, v_a_5547_, v_a_5548_, v_a_5549_, v_a_5550_);
if (lean_obj_tag(v___x_5557_) == 0)
{
lean_object* v_a_5558_; lean_object* v___x_5560_; uint8_t v_isShared_5561_; uint8_t v_isSharedCheck_5566_; 
v_a_5558_ = lean_ctor_get(v___x_5557_, 0);
v_isSharedCheck_5566_ = !lean_is_exclusive(v___x_5557_);
if (v_isSharedCheck_5566_ == 0)
{
v___x_5560_ = v___x_5557_;
v_isShared_5561_ = v_isSharedCheck_5566_;
goto v_resetjp_5559_;
}
else
{
lean_inc(v_a_5558_);
lean_dec(v___x_5557_);
v___x_5560_ = lean_box(0);
v_isShared_5561_ = v_isSharedCheck_5566_;
goto v_resetjp_5559_;
}
v_resetjp_5559_:
{
lean_object* v___x_5562_; lean_object* v___x_5564_; 
v___x_5562_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_5562_, 0, v_toSignature_5552_);
lean_ctor_set(v___x_5562_, 1, v_a_5558_);
lean_ctor_set(v___x_5562_, 2, v_inlineAttr_x3f_5555_);
lean_ctor_set_uint8(v___x_5562_, sizeof(void*)*3, v_recursive_5554_);
if (v_isShared_5561_ == 0)
{
lean_ctor_set(v___x_5560_, 0, v___x_5562_);
v___x_5564_ = v___x_5560_;
goto v_reusejp_5563_;
}
else
{
lean_object* v_reuseFailAlloc_5565_; 
v_reuseFailAlloc_5565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5565_, 0, v___x_5562_);
v___x_5564_ = v_reuseFailAlloc_5565_;
goto v_reusejp_5563_;
}
v_reusejp_5563_:
{
return v___x_5564_;
}
}
}
else
{
lean_object* v_a_5567_; lean_object* v___x_5569_; uint8_t v_isShared_5570_; uint8_t v_isSharedCheck_5574_; 
lean_dec(v_inlineAttr_x3f_5555_);
lean_dec_ref(v_toSignature_5552_);
v_a_5567_ = lean_ctor_get(v___x_5557_, 0);
v_isSharedCheck_5574_ = !lean_is_exclusive(v___x_5557_);
if (v_isSharedCheck_5574_ == 0)
{
v___x_5569_ = v___x_5557_;
v_isShared_5570_ = v_isSharedCheck_5574_;
goto v_resetjp_5568_;
}
else
{
lean_inc(v_a_5567_);
lean_dec(v___x_5557_);
v___x_5569_ = lean_box(0);
v_isShared_5570_ = v_isSharedCheck_5574_;
goto v_resetjp_5568_;
}
v_resetjp_5568_:
{
lean_object* v___x_5572_; 
if (v_isShared_5570_ == 0)
{
v___x_5572_ = v___x_5569_;
goto v_reusejp_5571_;
}
else
{
lean_object* v_reuseFailAlloc_5573_; 
v_reuseFailAlloc_5573_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5573_, 0, v_a_5567_);
v___x_5572_ = v_reuseFailAlloc_5573_;
goto v_reusejp_5571_;
}
v_reusejp_5571_:
{
return v___x_5572_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___boxed(lean_object* v_decl_5575_, lean_object* v_a_5576_, lean_object* v_a_5577_, lean_object* v_a_5578_, lean_object* v_a_5579_, lean_object* v_a_5580_){
_start:
{
lean_object* v_res_5581_; 
v_res_5581_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(v_decl_5575_, v_a_5576_, v_a_5577_, v_a_5578_, v_a_5579_);
lean_dec(v_a_5579_);
lean_dec_ref(v_a_5578_);
lean_dec(v_a_5577_);
lean_dec_ref(v_a_5576_);
return v_res_5581_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(size_t v_sz_5582_, size_t v_i_5583_, lean_object* v_bs_5584_, lean_object* v___y_5585_, lean_object* v___y_5586_, lean_object* v___y_5587_, lean_object* v___y_5588_){
_start:
{
uint8_t v___x_5590_; 
v___x_5590_ = lean_usize_dec_lt(v_i_5583_, v_sz_5582_);
if (v___x_5590_ == 0)
{
lean_object* v___x_5591_; 
v___x_5591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5591_, 0, v_bs_5584_);
return v___x_5591_;
}
else
{
lean_object* v_v_5592_; lean_object* v___x_5593_; lean_object* v_bs_x27_5594_; lean_object* v___x_5595_; 
v_v_5592_ = lean_array_uget(v_bs_5584_, v_i_5583_);
v___x_5593_ = lean_unsigned_to_nat(0u);
v_bs_x27_5594_ = lean_array_uset(v_bs_5584_, v_i_5583_, v___x_5593_);
v___x_5595_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(v_v_5592_, v___y_5585_, v___y_5586_, v___y_5587_, v___y_5588_);
if (lean_obj_tag(v___x_5595_) == 0)
{
lean_object* v_a_5596_; size_t v___x_5597_; size_t v___x_5598_; lean_object* v___x_5599_; 
v_a_5596_ = lean_ctor_get(v___x_5595_, 0);
lean_inc(v_a_5596_);
lean_dec_ref_known(v___x_5595_, 1);
v___x_5597_ = ((size_t)1ULL);
v___x_5598_ = lean_usize_add(v_i_5583_, v___x_5597_);
v___x_5599_ = lean_array_uset(v_bs_x27_5594_, v_i_5583_, v_a_5596_);
v_i_5583_ = v___x_5598_;
v_bs_5584_ = v___x_5599_;
goto _start;
}
else
{
lean_object* v_a_5601_; lean_object* v___x_5603_; uint8_t v_isShared_5604_; uint8_t v_isSharedCheck_5608_; 
lean_dec_ref(v_bs_x27_5594_);
v_a_5601_ = lean_ctor_get(v___x_5595_, 0);
v_isSharedCheck_5608_ = !lean_is_exclusive(v___x_5595_);
if (v_isSharedCheck_5608_ == 0)
{
v___x_5603_ = v___x_5595_;
v_isShared_5604_ = v_isSharedCheck_5608_;
goto v_resetjp_5602_;
}
else
{
lean_inc(v_a_5601_);
lean_dec(v___x_5595_);
v___x_5603_ = lean_box(0);
v_isShared_5604_ = v_isSharedCheck_5608_;
goto v_resetjp_5602_;
}
v_resetjp_5602_:
{
lean_object* v___x_5606_; 
if (v_isShared_5604_ == 0)
{
v___x_5606_ = v___x_5603_;
goto v_reusejp_5605_;
}
else
{
lean_object* v_reuseFailAlloc_5607_; 
v_reuseFailAlloc_5607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5607_, 0, v_a_5601_);
v___x_5606_ = v_reuseFailAlloc_5607_;
goto v_reusejp_5605_;
}
v_reusejp_5605_:
{
return v___x_5606_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0___boxed(lean_object* v_sz_5609_, lean_object* v_i_5610_, lean_object* v_bs_5611_, lean_object* v___y_5612_, lean_object* v___y_5613_, lean_object* v___y_5614_, lean_object* v___y_5615_, lean_object* v___y_5616_){
_start:
{
size_t v_sz_boxed_5617_; size_t v_i_boxed_5618_; lean_object* v_res_5619_; 
v_sz_boxed_5617_ = lean_unbox_usize(v_sz_5609_);
lean_dec(v_sz_5609_);
v_i_boxed_5618_ = lean_unbox_usize(v_i_5610_);
lean_dec(v_i_5610_);
v_res_5619_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(v_sz_boxed_5617_, v_i_boxed_5618_, v_bs_5611_, v___y_5612_, v___y_5613_, v___y_5614_, v___y_5615_);
lean_dec(v___y_5615_);
lean_dec_ref(v___y_5614_);
lean_dec(v___y_5613_);
lean_dec_ref(v___y_5612_);
return v_res_5619_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runExplicitRc(lean_object* v_decls_5620_, lean_object* v_a_5621_, lean_object* v_a_5622_, lean_object* v_a_5623_, lean_object* v_a_5624_){
_start:
{
size_t v_sz_5626_; size_t v___x_5627_; lean_object* v___x_5628_; 
v_sz_5626_ = lean_array_size(v_decls_5620_);
v___x_5627_ = ((size_t)0ULL);
v___x_5628_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(v_sz_5626_, v___x_5627_, v_decls_5620_, v_a_5621_, v_a_5622_, v_a_5623_, v_a_5624_);
return v___x_5628_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runExplicitRc___boxed(lean_object* v_decls_5629_, lean_object* v_a_5630_, lean_object* v_a_5631_, lean_object* v_a_5632_, lean_object* v_a_5633_, lean_object* v_a_5634_){
_start:
{
lean_object* v_res_5635_; 
v_res_5635_ = l_Lean_Compiler_LCNF_runExplicitRc(v_decls_5629_, v_a_5630_, v_a_5631_, v_a_5632_, v_a_5633_);
lean_dec(v_a_5633_);
lean_dec_ref(v_a_5632_);
lean_dec(v_a_5631_);
lean_dec_ref(v_a_5630_);
return v_res_5635_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_explicitRc___closed__3(void){
_start:
{
lean_object* v___x_5640_; lean_object* v___x_5641_; uint8_t v___x_5642_; lean_object* v___x_5643_; lean_object* v___x_5644_; 
v___x_5640_ = lean_unsigned_to_nat(0u);
v___x_5641_ = ((lean_object*)(l_Lean_Compiler_LCNF_explicitRc___closed__2));
v___x_5642_ = 2;
v___x_5643_ = ((lean_object*)(l_Lean_Compiler_LCNF_explicitRc___closed__1));
v___x_5644_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_5643_, v___x_5642_, v___x_5641_, v___x_5640_);
return v___x_5644_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_explicitRc(void){
_start:
{
lean_object* v___x_5645_; 
v___x_5645_ = lean_obj_once(&l_Lean_Compiler_LCNF_explicitRc___closed__3, &l_Lean_Compiler_LCNF_explicitRc___closed__3_once, _init_l_Lean_Compiler_LCNF_explicitRc___closed__3);
return v___x_5645_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5701_; lean_object* v___x_5702_; lean_object* v___x_5703_; 
v___x_5701_ = lean_unsigned_to_nat(3791338971u);
v___x_5702_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5703_ = l_Lean_Name_num___override(v___x_5702_, v___x_5701_);
return v___x_5703_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5705_; lean_object* v___x_5706_; lean_object* v___x_5707_; 
v___x_5705_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5706_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5707_ = l_Lean_Name_str___override(v___x_5706_, v___x_5705_);
return v___x_5707_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5709_; lean_object* v___x_5710_; lean_object* v___x_5711_; 
v___x_5709_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5710_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5711_ = l_Lean_Name_str___override(v___x_5710_, v___x_5709_);
return v___x_5711_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5712_; lean_object* v___x_5713_; lean_object* v___x_5714_; 
v___x_5712_ = lean_unsigned_to_nat(2u);
v___x_5713_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5714_ = l_Lean_Name_num___override(v___x_5713_, v___x_5712_);
return v___x_5714_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5716_; uint8_t v___x_5717_; lean_object* v___x_5718_; lean_object* v___x_5719_; 
v___x_5716_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5717_ = 1;
v___x_5718_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5719_ = l_Lean_registerTraceClass(v___x_5716_, v___x_5717_, v___x_5718_);
return v___x_5719_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2____boxed(lean_object* v_a_5720_){
_start:
{
lean_object* v_res_5721_; 
v_res_5721_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_();
return v_res_5721_;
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
